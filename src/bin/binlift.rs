use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

#[derive(Clone, Debug)]
struct Insn {
    addr: u64,
    text: String,
    symbol: Option<String>,
    sym_addr: Option<u64>,
}

#[derive(Clone, Debug)]
struct Symbol {
    name: String,
    addr: u64,
    size: u64,
    kind: char,
}

#[derive(Clone, Debug)]
enum Op {
    Read { var: usize, reg: usize },
    WriteConst { var: usize, val: i64 },
    WriteRegAdd { var: usize, reg: usize, delta: i64 },
    Cas {
        var: usize,
        expected: i64,
        new_val: i64,
        success_reg: usize,
    },
    Lock { mutex: usize },
    Unlock { mutex: usize },
    JumpIfZero { reg: usize, target: usize },
    Fence,
}

#[derive(Clone, Debug)]
enum Abs {
    Unknown,
    Const(i64),
    CheckReg(usize),
    Add(usize, i64),
    GlobalAddr(String),
    MutexAddr(String),
}

#[derive(Clone, Debug)]
struct Flag {
    reg: usize,
    inverted: bool,
}

#[derive(Clone, Debug)]
enum OpOrJump {
    Op(Op),
    JumpZero { reg: usize, target_addr: u64 },
    JumpNotZero { reg: usize, target_addr: u64 },
    Jump { target_addr: u64 },
}

struct Lift {
    vars: BTreeMap<String, usize>,
    mutexes: BTreeMap<String, usize>,
    next_reg: usize,
    zero_reg: Option<usize>,
    locals: HashMap<i64, Abs>,
    rax: Abs,
    rcx: Abs,
    rsi: Abs,
    rdi: Abs,
    held_mutexes: Vec<String>,
    eax_imm: Option<i64>,
    flag: Option<Flag>,
    cur_addr: u64,
    skip_stack_jbe: bool,
    ops: Vec<(u64, OpOrJump)>,
}

struct Props {
    model: String,
    max_steps: String,
    requires: Vec<String>,
}

fn main() {
    let mut args = env::args().skip(1);
    let mut binary = None;
    let mut output = None;
    let mut check = false;
    let mut model = None;
    let mut max_steps = None;
    let mut requires = Vec::new();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--check" => check = true,
            "-o" => output = args.next(),
            "--model" => model = args.next(),
            "--max-steps" => max_steps = args.next(),
            "--require-mem" | "--require-reg" => {
                let Some(value) = args.next() else {
                    fail("флагу require нужно значение");
                };
                requires.push(format!("{arg} {value}"));
            }
            "--help" => {
                eprintln!(
                    "использование: binlift BINARY.class|ELF [-o FILE] [--check] [--model sc|tso] [--max-steps N] [--require-mem NAME=VAL]"
                );
                return;
            }
            other if other.starts_with('-') => fail(&format!("неизвестный флаг {other}")),
            other => binary = Some(other.to_string()),
        }
    }
    let Some(binary) = binary else {
        fail("нужен путь к бинарному файлу");
    };
    match lift_binary(
        Path::new(&binary),
        output.as_deref(),
        check,
        model,
        max_steps,
        requires,
    ) {
        Ok(path) => println!("wrote {}", path.display()),
        Err(err) => fail(&err),
    }
}

fn fail(msg: &str) -> ! {
    eprintln!("{msg}");
    process::exit(2);
}

fn lift_binary(
    binary: &Path,
    output: Option<&str>,
    check: bool,
    model: Option<String>,
    max_steps: Option<String>,
    extra_requires: Vec<String>,
) -> Result<PathBuf, String> {
    if !binary.exists() {
        return Err(format!("нет файла {}", binary.display()));
    }
    if is_java_class(binary)? {
        return lift_java(binary, output, check, model, max_steps, extra_requires);
    }
    require_debug(binary)?;
    let sections = run("readelf", &["-S", path_str(binary)?])?;
    let is_go = sections.contains(".gopclntab");
    let symbols = read_symbols(binary)?;
    let is_rust = symbols
        .iter()
        .any(|sym| sym.name.contains("thread9functions5spawn"));
    let functions = parse_objdump(&run(
        "objdump",
        &["-d", "--no-show-raw-insn", path_str(binary)?],
    )?)?;
    let threads = discover_threads(binary, &functions, &symbols, is_go, is_rust)?;
    let (vars, mutexes) = if is_rust {
        classify_rust_globals(&symbols, &functions, &threads)
    } else {
        classify_globals(&symbols, &functions, is_go)
    };
    if vars.is_empty() && mutexes.is_empty() {
        return Err("в бинарнике не найдены глобальные ячейки или мьютексы".into());
    }
    let mut lifted = Vec::new();
    let mut regs = 1usize;
    for thread in &threads {
        let body = functions
            .get(thread)
            .ok_or_else(|| format!("нет кода потока {thread}"))?;
        let (ops, used_regs) = lift_thread(body, &vars, &mutexes)?;
        regs = regs.max(used_regs);
        lifted.push(ops);
    }
    let props = load_props(binary, model, max_steps, extra_requires)?;
    let text = render_program(&props, vars.len(), regs, mutexes.len(), &lifted, &vars)?;
    let out = output
        .map(PathBuf::from)
        .unwrap_or_else(|| binary.with_extension("opdr"));
    fs::write(&out, &text).map_err(|e| format!("{}: {e}", out.display()))?;
    if check {
        run_checker(&out)?;
    }
    Ok(out)
}

fn require_debug(binary: &Path) -> Result<(), String> {
    let sections = run("readelf", &["-S", path_str(binary)?])?;
    if !sections.contains(".symtab") {
        return Err("бинарник без таблицы символов: нужна сборка с отладочной информацией".into());
    }
    if !sections.contains(".debug_info") && !sections.contains(".debug_line") {
        return Err("бинарник без DWARF: соберите программу с -g".into());
    }
    Ok(())
}

fn path_str(path: &Path) -> Result<&str, String> {
    path.to_str()
        .ok_or_else(|| format!("путь не является UTF-8: {}", path.display()))
}

fn run(cmd: &str, args: &[&str]) -> Result<String, String> {
    let out = Command::new(cmd)
        .args(args)
        .output()
        .map_err(|e| format!("{cmd}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{cmd} завершился с ошибкой: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn read_symbols(binary: &Path) -> Result<Vec<Symbol>, String> {
    let text = run("nm", &["-S", "-n", path_str(binary)?])?;
    let mut symbols = Vec::new();
    for line in text.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 4 {
            symbols.push(Symbol {
                addr: u64::from_str_radix(parts[0], 16).unwrap_or(0),
                size: u64::from_str_radix(parts[1], 16).unwrap_or(0),
                kind: parts[2].chars().next().unwrap_or('?'),
                name: parts[3].to_string(),
            });
        }
    }
    Ok(symbols)
}

fn parse_objdump(text: &str) -> Result<HashMap<String, Vec<Insn>>, String> {
    let mut functions: HashMap<String, Vec<Insn>> = HashMap::new();
    let mut current: Option<String> = None;
    for raw in text.lines() {
        let line = raw.trim_end();
        if let Some(name) = function_header(line) {
            current = Some(name.clone());
            functions.entry(name).or_default();
            continue;
        }
        let Some(name) = current.as_ref() else {
            continue;
        };
        if let Some(insn) = parse_insn(line) {
            functions.get_mut(name).unwrap().push(insn);
        }
    }
    if functions.is_empty() {
        return Err("objdump не нашёл функций".into());
    }
    Ok(functions)
}

fn function_header(line: &str) -> Option<String> {
    let line = line.trim();
    let start = line.find('<')?;
    let end = line.find('>')?;
    if end < start || !line.ends_with(':') {
        return None;
    }
    Some(line[start + 1..end].to_string())
}

fn parse_insn(line: &str) -> Option<Insn> {
    let line = line.trim();
    let colon = line.find(':')?;
    let addr = u64::from_str_radix(line[..colon].trim(), 16).ok()?;
    let rest = line[colon + 1..].trim();
    let parts: Vec<&str> = rest
        .split('\t')
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .collect();
    let text_part = if parts.len() >= 2 {
        parts[1]
    } else {
        parts.first().copied().unwrap_or("")
    };
    let comment = rest.split('#').nth(1).unwrap_or("");
    let inline = text_part;
    let symbol = comment
        .split('<')
        .nth(1)
        .or_else(|| inline.split('<').nth(1))
        .and_then(|name| name.split('>').next())
        .map(|name| name.trim().to_string());
    let sym_addr = comment
        .split_whitespace()
        .next()
        .and_then(|tok| u64::from_str_radix(tok, 16).ok())
        .or_else(|| {
            inline
                .split_whitespace()
                .nth(1)
                .and_then(|tok| u64::from_str_radix(tok, 16).ok())
        });
    let text = text_part.split('#').next().unwrap_or("").trim().to_string();
    if text.is_empty() {
        return None;
    }
    Some(Insn {
        addr,
        text,
        symbol,
        sym_addr,
    })
}

fn classify_globals(
    symbols: &[Symbol],
    functions: &HashMap<String, Vec<Insn>>,
    is_go: bool,
) -> (BTreeMap<String, usize>, BTreeMap<String, usize>) {
    let mut mutex_names = HashSet::new();
    for insns in functions.values() {
        for window in insns.windows(3) {
            if window[2].text.contains("pthread_mutex_lock")
                || window[2].text.contains("pthread_mutex_unlock")
            {
                if let Some(name) = window.iter().find_map(|insn| insn.symbol.clone()) {
                    mutex_names.insert(name);
                }
            }
        }
        for window in insns.windows(2) {
            if window[1].text.contains("sync.(*Mutex).Lock")
                || window[1].text.contains("sync.(*Mutex).Unlock")
            {
                if let Some(name) = window[0].symbol.clone() {
                    mutex_names.insert(name);
                }
            }
        }
    }
    let mut vars = BTreeMap::new();
    let mut mutexes = BTreeMap::new();
    for sym in symbols {
        if !matches!(sym.kind, 'B' | 'b' | 'D' | 'd' | 'C' | 'c') {
            continue;
        }
        if is_go && !sym.name.starts_with("main.") {
            continue;
        }
        if mutex_names.contains(&sym.name) || (!is_go && sym.size == 40) {
            let idx = mutexes.len();
            mutexes.insert(sym.name.clone(), idx);
        } else if sym.size == 8 || sym.size == 4 {
            let idx = vars.len();
            vars.insert(sym.name.clone(), idx);
        }
    }
    (vars, mutexes)
}

fn discover_threads(
    binary: &Path,
    functions: &HashMap<String, Vec<Insn>>,
    symbols: &[Symbol],
    is_go: bool,
    is_rust: bool,
) -> Result<Vec<String>, String> {
    if is_go {
        return discover_go_threads(binary, functions, symbols);
    }
    if is_rust {
        return discover_rust_threads(functions);
    }
    let mut threads = Vec::new();
    if let Some(main) = functions.get("main") {
        for insn in main {
            if insn.text.starts_with("lea") {
                if let Some(name) = &insn.symbol {
                    if functions.contains_key(name) && name != "main" && !threads.contains(name) {
                        threads.push(name.clone());
                    }
                }
            }
        }
    }
    if threads.is_empty() {
        let mut named: Vec<String> = functions
            .keys()
            .filter(|name| name.starts_with("thread"))
            .cloned()
            .collect();
        named.sort();
        threads = named;
    }
    if threads.is_empty() {
        return Err("не найдены потоки: нужны pthread_create или функции thread*".into());
    }
    Ok(threads)
}

fn discover_go_threads(
    binary: &Path,
    functions: &HashMap<String, Vec<Insn>>,
    symbols: &[Symbol],
) -> Result<Vec<String>, String> {
    let main = functions
        .get("main.main")
        .ok_or_else(|| "в Go-бинарнике нет main.main".to_string())?;
    let mut starts = HashMap::new();
    for (name, insns) in functions {
        if let Some(first) = insns.first() {
            starts.insert(first.addr, name.clone());
        }
    }
    for sym in symbols {
        if matches!(sym.kind, 'T' | 't') {
            starts.entry(sym.addr).or_insert(sym.name.clone());
        }
    }
    let mut threads = Vec::new();
    for insn in main {
        if !insn.text.starts_with("lea") {
            continue;
        }
        let Some(name) = go_lea_target(binary, insn, &starts)? else {
            continue;
        };
        let thread = unwrap_go_thread(&name, functions);
        if thread.starts_with("main.")
            && thread != "main.main"
            && functions.contains_key(&thread)
            && !threads.contains(&thread)
        {
            threads.push(thread);
        }
    }
    if threads.is_empty() {
        return Err("не найдены горутины: нужны go f() или runtime.newproc".into());
    }
    Ok(threads)
}

fn go_lea_target(
    binary: &Path,
    insn: &Insn,
    starts: &HashMap<u64, String>,
) -> Result<Option<String>, String> {
    if let Some(name) = &insn.symbol {
        if name.starts_with("main.") {
            return Ok(Some(name.clone()));
        }
        if name.starts_with("go:funcdesc") {
            let addr = insn
                .sym_addr
                .ok_or_else(|| "у go:funcdesc нет адреса".to_string())?;
            let target = read_u64_at(binary, addr)?;
            return Ok(starts.get(&target).cloned());
        }
    }
    Ok(None)
}

fn discover_rust_threads(functions: &HashMap<String, Vec<Insn>>) -> Result<Vec<String>, String> {
    let mut threads = Vec::new();
    let mut mains: Vec<_> = functions
        .iter()
        .filter(|(name, insns)| {
            name.ends_with("4main")
                && insns
                    .iter()
                    .any(|insn| insn.text.contains("thread9functions5spawn"))
        })
        .collect();
    mains.sort_by_key(|(name, _)| *name);
    for (_, insns) in mains {
        for insn in insns {
            if !insn.text.starts_with("call") {
                continue;
            }
            let Some(sym) = &insn.symbol else {
                continue;
            };
            if let Some(target) = rust_spawn_target(sym) {
                if functions.contains_key(&target) {
                    threads.push(target);
                }
            }
        }
    }
    if threads.is_empty() {
        return Err("не найдены потоки Rust: нужен thread::spawn".into());
    }
    Ok(threads)
}

fn rust_spawn_target(sym: &str) -> Option<String> {
    let start = sym.find("spawnNv")? + "spawnNv".len();
    let rest = &sym[start..];
    let end = rest.find("uE")?;
    Some(format!("_RNv{}", &rest[..end]))
}

fn classify_rust_globals(
    symbols: &[Symbol],
    functions: &HashMap<String, Vec<Insn>>,
    threads: &[String],
) -> (BTreeMap<String, usize>, BTreeMap<String, usize>) {
    let sizes: HashMap<_, _> = symbols
        .iter()
        .map(|sym| (sym.name.clone(), sym.size))
        .collect();
    let mut mutex_names = HashSet::new();
    let mut var_names = Vec::new();
    for thread in threads {
        let Some(insns) = functions.get(thread) else {
            continue;
        };
        for (idx, insn) in insns.iter().enumerate() {
            if insn.text.contains("5Mutex") && insn.text.contains("4lock") {
                for prev in insns[idx.saturating_sub(3)..idx].iter().rev() {
                    if let Some(name) = &prev.symbol {
                        mutex_names.insert(name.clone());
                        break;
                    }
                }
            }
        }
        for insn in insns {
            if let Some(name) = &insn.symbol {
                if sizes.get(name).copied() == Some(8) && !var_names.contains(name) {
                    var_names.push(name.clone());
                }
            }
        }
    }
    let mut vars = BTreeMap::new();
    let mut mutexes = BTreeMap::new();
    for name in mutex_names {
        let idx = mutexes.len();
        mutexes.insert(name, idx);
    }
    for name in var_names {
        if mutexes.contains_key(&name) {
            continue;
        }
        let idx = vars.len();
        vars.insert(name, idx);
    }
    (vars, mutexes)
}

fn unwrap_go_thread(name: &str, functions: &HashMap<String, Vec<Insn>>) -> String {
    if !name.starts_with("main.main.func") {
        return name.to_string();
    }
    let Some(insns) = functions.get(name) else {
        return name.to_string();
    };
    let mut called = Vec::new();
    for insn in insns {
        if insn.text.starts_with("call") {
            if let Some(target) = &insn.symbol {
                if target.starts_with("main.")
                    && !target.starts_with("main.main")
                    && !called.contains(target)
                {
                    called.push(target.clone());
                }
            }
        }
    }
    if called.len() == 1 {
        called.remove(0)
    } else {
        name.to_string()
    }
}

fn read_u64_at(binary: &Path, addr: u64) -> Result<u64, String> {
    let start = format!("0x{addr:x}");
    let stop = format!("0x{:x}", addr + 8);
    let text = run(
        "objdump",
        &[
            "-s",
            "--start-address",
            &start,
            "--stop-address",
            &stop,
            path_str(binary)?,
        ],
    )?;
    let mut bytes = Vec::new();
    for line in text.lines() {
        let mut parts = line.split_whitespace();
        let Some(addr_tok) = parts.next() else {
            continue;
        };
        if u64::from_str_radix(addr_tok, 16).is_err() {
            continue;
        }
        for chunk in parts {
            if chunk.len() == 8 && chunk.chars().all(|ch| ch.is_ascii_hexdigit()) {
                for i in 0..4 {
                    bytes.push(u8::from_str_radix(&chunk[i * 2..i * 2 + 2], 16).unwrap_or(0));
                }
            } else {
                break;
            }
        }
    }
    if bytes.len() < 8 {
        return Err(format!("не удалось прочитать указатель по адресу {addr:x}"));
    }
    let mut arr = [0u8; 8];
    arr.copy_from_slice(&bytes[..8]);
    Ok(u64::from_le_bytes(arr))
}

fn lift_thread(
    insns: &[Insn],
    vars: &BTreeMap<String, usize>,
    mutexes: &BTreeMap<String, usize>,
) -> Result<(Vec<Op>, usize), String> {
    let mut lift = Lift {
        vars: vars.clone(),
        mutexes: mutexes.clone(),
        next_reg: 0,
        zero_reg: None,
        locals: HashMap::new(),
        rax: Abs::Unknown,
        rcx: Abs::Unknown,
        rsi: Abs::Unknown,
        rdi: Abs::Unknown,
        held_mutexes: Vec::new(),
        eax_imm: None,
        flag: None,
        cur_addr: 0,
        skip_stack_jbe: false,
        ops: Vec::new(),
    };
    let mut i = 0usize;
    while i < insns.len() {
        i = lift.step(insns, i)?;
    }
    let ops = materialize(&lift.ops, lift.zero_reg)?;
    let used = lift
        .next_reg
        .max(lift.zero_reg.map(|reg| reg + 1).unwrap_or(0))
        .max(1);
    Ok((ops, used))
}

impl Lift {
    fn alloc_reg(&mut self) -> usize {
        let reg = self.next_reg;
        self.next_reg += 1;
        reg
    }

    fn zero(&mut self) -> usize {
        if let Some(reg) = self.zero_reg {
            return reg;
        }
        let reg = self.alloc_reg();
        self.zero_reg = Some(reg);
        reg
    }

    fn emit(&mut self, item: OpOrJump) {
        self.ops.push((self.cur_addr, item));
    }

    fn step(&mut self, insns: &[Insn], i: usize) -> Result<usize, String> {
        let insn = &insns[i];
        self.cur_addr = insn.addr;
        let text = insn.text.as_str();
        if text.contains("%r14") {
            self.skip_stack_jbe = true;
            return Ok(i + 1);
        }
        if self.skip_stack_jbe && text.starts_with("jbe") {
            self.skip_stack_jbe = false;
            return Ok(i + 1);
        }
        self.skip_stack_jbe = false;
        if text.starts_with("ret") {
            return Ok(insns.len());
        }
        if skip_insn(text) || text == "lock" {
            return Ok(i + 1);
        }
        if text.starts_with("seto") {
            return Ok(i + 1);
        }
        if text.starts_with("jo") {
            return Ok(i + 1);
        }
        if let Some(next) = self.try_rust_atomic(insns, i)? {
            return Ok(next);
        }
        if let Some(next) = self.try_rust_mutex(insns, i)? {
            return Ok(next);
        }
        if let Some(next) = self.try_cas(insns, i)? {
            return Ok(next);
        }
        if let Some(next) = self.try_cas_go(insns, i)? {
            return Ok(next);
        }
        if let Some(next) = self.try_mutex(insns, i)? {
            return Ok(next);
        }
        if text.starts_with("mov") {
            self.lift_mov(insn)?;
            return Ok(i + 1);
        }
        if text.starts_with("add") {
            self.lift_add(text)?;
            return Ok(i + 1);
        }
        if text.starts_with("inc") {
            self.lift_inc(text)?;
            return Ok(i + 1);
        }
        if text.starts_with("lea") {
            if let Some(name) = &insn.symbol {
                let value = if self.mutexes.contains_key(name) {
                    Abs::MutexAddr(name.clone())
                } else if self.vars.contains_key(name) {
                    Abs::GlobalAddr(name.clone())
                } else {
                    Abs::Unknown
                };
                if text.contains("%rdi") {
                    self.rdi = value.clone();
                }
                if text.contains("%rcx") {
                    self.rcx = value.clone();
                }
                if text.contains("%rax") {
                    self.rax = value;
                }
            }
            return Ok(i + 1);
        }
        if text.starts_with("xchg") {
            self.lift_xchg(insn)?;
            return Ok(i + 1);
        }
        if text.starts_with("cmp") || text.starts_with("test") {
            self.lift_cmp(insn)?;
            return Ok(i + 1);
        }
        if text.starts_with("sete") {
            return Ok(i + 1);
        }
        if text.starts_with("xor") && (text.contains("%al") || text.contains("%eax")) {
            if text.contains("%eax,%eax") || text.contains("%eax, %eax") {
                self.rax = Abs::Const(0);
                self.eax_imm = Some(0);
            } else if (text.contains("$0x1") || text.contains("$1,")) && self.flag.is_some() {
                if let Some(flag) = &mut self.flag {
                    flag.inverted = !flag.inverted;
                }
            }
            return Ok(i + 1);
        }
        if text.starts_with("je") || text.starts_with("jz") {
            let target = branch_target(text)?;
            let flag = self
                .flag
                .clone()
                .ok_or_else(|| format!("условный переход без сравнения на {:x}", insn.addr))?;
            if flag.inverted {
                let _ = self.zero();
                self.emit(OpOrJump::JumpNotZero {
                    reg: flag.reg,
                    target_addr: target,
                });
            } else {
                self.emit(OpOrJump::JumpZero {
                    reg: flag.reg,
                    target_addr: target,
                });
            }
            return Ok(i + 1);
        }
        if text.starts_with("jne") || text.starts_with("jnz") {
            let target = branch_target(text)?;
            let flag = self
                .flag
                .clone()
                .ok_or_else(|| format!("условный переход без сравнения на {:x}", insn.addr))?;
            if flag.inverted {
                self.emit(OpOrJump::JumpZero {
                    reg: flag.reg,
                    target_addr: target,
                });
            } else {
                let _ = self.zero();
                self.emit(OpOrJump::JumpNotZero {
                    reg: flag.reg,
                    target_addr: target,
                });
            }
            return Ok(i + 1);
        }
        if text.starts_with("jmp") {
            let target = branch_target(text)?;
            let _ = self.zero();
            self.emit(OpOrJump::Jump {
                target_addr: target,
            });
            if target > insn.addr && rust_landing_pad(insns, i + 1, target) {
                let mut j = i + 1;
                while j < insns.len() && insns[j].addr < target {
                    j += 1;
                }
                return Ok(j);
            }
            return Ok(i + 1);
        }
        if text.starts_with("mfence") {
            self.emit(OpOrJump::Op(Op::Fence));
            return Ok(i + 1);
        }
        if text.starts_with("call") {
            if text.contains("morestack") {
                return Ok(insns.len());
            }
            return Err(format!(
                "неподдержанный вызов в потоке: {} на {:x}",
                text, insn.addr
            ));
        }
        Err(format!(
            "неподдержанная инструкция `{}` на {:x}",
            insn.text, insn.addr
        ))
    }

    fn lift_mov(&mut self, insn: &Insn) -> Result<(), String> {
        let (src, dst) = two_ops(&insn.text)?;
        if dst == "%rax" || dst == "%eax" {
            self.rax = self.read_src(&src, insn)?;
            if let Abs::Const(value) = self.rax {
                self.eax_imm = Some(value);
            }
            return Ok(());
        }
        if dst == "%rcx" || dst == "%ecx" || dst == "%cl" {
            self.rcx = self.read_src(&src, insn)?;
            return Ok(());
        }
        if dst == "%rsi" || dst == "%esi" || dst == "%sil" {
            self.rsi = self.read_src(&src, insn)?;
            return Ok(());
        }
        if dst == "%rdx" || dst == "%edx" {
            return Ok(());
        }
        if dst == "%rdi" {
            self.rdi = if src == "%rax" {
                self.rax.clone()
            } else {
                self.read_src(&src, insn)?
            };
            return Ok(());
        }
        if let Some(off) = stack_offset(&dst) {
            let value = if src == "%rax" || src == "%eax" {
                self.rax.clone()
            } else if src == "%rcx" || src == "%ecx" || src == "%cl" {
                self.rcx.clone()
            } else {
                self.read_src(&src, insn)?
            };
            self.locals.insert(off, value);
            return Ok(());
        }
        if let Some(name) = insn.symbol.clone().or_else(|| self.addr_name(&dst)) {
            if let Some(&var) = self.vars.get(&name) {
                let value = if src.starts_with('$') {
                    Abs::Const(parse_imm(&src)?)
                } else if src == "%rax" || src == "%eax" {
                    self.rax.clone()
                } else if src == "%rcx" || src == "%ecx" {
                    self.rcx.clone()
                } else {
                    self.read_src(&src, insn)?
                };
                self.store_global(var, value)?;
            }
        }
        Ok(())
    }

    fn read_src(&mut self, src: &str, insn: &Insn) -> Result<Abs, String> {
        if src.starts_with('$') {
            return Ok(Abs::Const(parse_imm(src)?));
        }
        if src == "%rax" || src == "%eax" || src == "%al" {
            return Ok(self.rax.clone());
        }
        if src == "%rcx" || src == "%ecx" || src == "%cl" {
            return Ok(self.rcx.clone());
        }
        if src == "%rsi" || src == "%esi" || src == "%sil" {
            return Ok(self.rsi.clone());
        }
        if let Some(off) = stack_offset(src) {
            return Ok(self.locals.get(&off).cloned().unwrap_or(Abs::Unknown));
        }
        if let Some(name) = &insn.symbol {
            if let Some(&var) = self.vars.get(name) {
                let reg = self.alloc_reg();
                self.emit(OpOrJump::Op(Op::Read { var, reg }));
                return Ok(Abs::CheckReg(reg));
            }
        }
        Ok(Abs::Unknown)
    }

    fn store_global(&mut self, var: usize, value: Abs) -> Result<(), String> {
        match value {
            Abs::Const(val) => self.emit(OpOrJump::Op(Op::WriteConst { var, val })),
            Abs::CheckReg(reg) => self.emit(OpOrJump::Op(Op::WriteRegAdd {
                var,
                reg,
                delta: 0,
            })),
            Abs::Add(reg, delta) => self.emit(OpOrJump::Op(Op::WriteRegAdd { var, reg, delta })),
            other => {
                return Err(format!(
                    "запись в глобальную ячейку из неподдержанного значения {other:?}"
                ))
            }
        }
        Ok(())
    }

    fn lift_add(&mut self, text: &str) -> Result<(), String> {
        let (src, dst) = two_ops(text)?;
        let delta = parse_imm(&src)?;
        if dst == "%rax" || dst == "%eax" {
            self.rax = add_abs(self.rax.clone(), delta, text)?;
            return Ok(());
        }
        if dst == "%rcx" || dst == "%ecx" {
            self.rcx = add_abs(self.rcx.clone(), delta, text)?;
            return Ok(());
        }
        Err(format!("неподдержанное сложение `{text}`"))
    }

    fn lift_inc(&mut self, text: &str) -> Result<(), String> {
        if text.contains("%rax") || text.contains("%eax") {
            self.rax = add_abs(self.rax.clone(), 1, text)?;
            return Ok(());
        }
        if text.contains("%rcx") || text.contains("%ecx") {
            self.rcx = add_abs(self.rcx.clone(), 1, text)?;
            return Ok(());
        }
        Err(format!("неподдержанный inc `{text}`"))
    }

    fn lift_xchg(&mut self, insn: &Insn) -> Result<(), String> {
        let (src, dst) = two_ops(&insn.text)?;
        let name = insn
            .symbol
            .clone()
            .or_else(|| self.addr_name(&dst))
            .ok_or_else(|| format!("xchg без имени ячейки `{}`", insn.text))?;
        let var = *self
            .vars
            .get(&name)
            .ok_or_else(|| format!("xchg по неизвестной ячейке {name}"))?;
        let value = if src == "%rax" || src == "%eax" {
            self.rax.clone()
        } else {
            self.read_src(&src, insn)?
        };
        self.store_global(var, value)
    }

    fn addr_name(&self, op: &str) -> Option<String> {
        if op.contains("%rcx") {
            match &self.rcx {
                Abs::GlobalAddr(name) | Abs::MutexAddr(name) => Some(name.clone()),
                _ => None,
            }
        } else if op.contains("%rax") {
            match &self.rax {
                Abs::GlobalAddr(name) | Abs::MutexAddr(name) => Some(name.clone()),
                _ => None,
            }
        } else {
            None
        }
    }

    fn lift_cmp(&mut self, insn: &Insn) -> Result<(), String> {
        if insn.text.starts_with("test") {
            let value = if insn.text.contains("%cl") || insn.text.contains("%rcx") {
                self.rcx.clone()
            } else {
                self.rax.clone()
            };
            if let (Some(flag), Abs::CheckReg(reg)) = (&self.flag, &value) {
                if flag.reg == *reg {
                    return Ok(());
                }
            }
            let reg = self.flag_reg(value)?;
            self.flag = Some(Flag {
                reg,
                inverted: false,
            });
            return Ok(());
        }
        let (src, dst) = two_ops(&insn.text)?;
        if parse_imm(&src).unwrap_or(1) != 0 {
            return Err(format!("сравнение только с нулём, получено `{}`", insn.text));
        }
        let value = if let Some(off) = stack_offset(&dst) {
            self.locals.get(&off).cloned().unwrap_or(Abs::Unknown)
        } else if dst == "%rax" || dst == "%eax" {
            self.rax.clone()
        } else if dst == "%rcx" || dst == "%ecx" {
            self.rcx.clone()
        } else {
            Abs::Unknown
        };
        let reg = self.flag_reg(value)?;
        self.flag = Some(Flag {
            reg,
            inverted: false,
        });
        Ok(())
    }

    fn flag_reg(&mut self, value: Abs) -> Result<usize, String> {
        match value {
            Abs::CheckReg(reg) => Ok(reg),
            Abs::Const(0) => Ok(self.zero()),
            other => Err(format!("сравнение неподдержанного значения {other:?}")),
        }
    }

    fn try_mutex(&mut self, insns: &[Insn], i: usize) -> Result<Option<usize>, String> {
        if i + 1 < insns.len() {
            let call = &insns[i + 1].text;
            let lock = call.contains("sync.(*Mutex).Lock");
            let unlock = call.contains("sync.(*Mutex).Unlock");
            if lock || unlock {
                let name = insns[i]
                    .symbol
                    .clone()
                    .or_else(|| match &self.rax {
                        Abs::MutexAddr(name) => Some(name.clone()),
                        _ => None,
                    })
                    .ok_or_else(|| "вызов мьютекса без имени объекта".to_string())?;
                let mutex = *self
                    .mutexes
                    .get(&name)
                    .ok_or_else(|| format!("неизвестный мьютекс {name}"))?;
                self.cur_addr = insns[i].addr;
                if lock {
                    self.emit(OpOrJump::Op(Op::Lock { mutex }));
                } else {
                    self.emit(OpOrJump::Op(Op::Unlock { mutex }));
                }
                return Ok(Some(i + 2));
            }
        }
        if i + 2 >= insns.len() {
            return Ok(None);
        }
        let call = &insns[i + 2].text;
        let lock = call.contains("pthread_mutex_lock");
        let unlock = call.contains("pthread_mutex_unlock");
        if !lock && !unlock {
            return Ok(None);
        }
        let name = insns[i]
            .symbol
            .clone()
            .or_else(|| match &self.rdi {
                Abs::MutexAddr(name) => Some(name.clone()),
                _ => None,
            })
            .ok_or_else(|| "вызов мьютекса без имени объекта".to_string())?;
        let mutex = *self
            .mutexes
            .get(&name)
            .ok_or_else(|| format!("неизвестный мьютекс {name}"))?;
        self.cur_addr = insns[i].addr;
        if lock {
            self.emit(OpOrJump::Op(Op::Lock { mutex }));
        } else {
            self.emit(OpOrJump::Op(Op::Unlock { mutex }));
        }
        Ok(Some(i + 3))
    }

    fn try_cas(&mut self, insns: &[Insn], i: usize) -> Result<Option<usize>, String> {
        let mut j = i;
        if j >= insns.len() || !insns[j].text.starts_with("mov") || !insns[j].text.contains("%eax") {
            return Ok(None);
        }
        let (src, _) = two_ops(&insns[j].text)?;
        if !src.starts_with('$') {
            return Ok(None);
        }
        let expected = parse_imm(&src)?;
        j += 1;
        if j >= insns.len() || !insns[j].text.starts_with("mov") || !insns[j].text.contains("%edx") {
            return Ok(None);
        }
        let (src, _) = two_ops(&insns[j].text)?;
        if !src.starts_with('$') {
            return Ok(None);
        }
        let new_val = parse_imm(&src)?;
        j += 1;
        if j < insns.len() && insns[j].text == "lock" {
            j += 1;
        }
        if j >= insns.len()
            || !(insns[j].text.starts_with("cmpxchg") || insns[j].text.starts_with("lock cmpxchg"))
        {
            return Ok(None);
        }
        let name = insns[j]
            .symbol
            .clone()
            .ok_or_else(|| "cmpxchg без имени глобальной ячейки".to_string())?;
        let var = *self
            .vars
            .get(&name)
            .ok_or_else(|| format!("CAS по неизвестной ячейке {name}"))?;
        self.cur_addr = insns[i].addr;
        j += 1;
        if j < insns.len() && insns[j].text.starts_with("sete") {
            j += 1;
        }
        let success_reg = self.alloc_reg();
        self.emit(OpOrJump::Op(Op::Cas {
            var,
            expected,
            new_val,
            success_reg,
        }));
        self.flag = Some(Flag {
            reg: success_reg,
            inverted: false,
        });
        self.rax = Abs::CheckReg(success_reg);
        Ok(Some(j))
    }

    fn try_cas_go(&mut self, insns: &[Insn], i: usize) -> Result<Option<usize>, String> {
        let mut j = i;
        let expected = if insns[j].text.starts_with("xor") && insns[j].text.contains("%eax") {
            j += 1;
            0
        } else if insns[j].text.starts_with("mov") && insns[j].text.contains("%eax") {
            let (src, _) = two_ops(&insns[j].text)?;
            if !src.starts_with('$') {
                return Ok(None);
            }
            j += 1;
            parse_imm(&src)?
        } else {
            return Ok(None);
        };
        let mut name = None;
        if j < insns.len() && insns[j].text.starts_with("lea") {
            name = insns[j].symbol.clone();
            j += 1;
        }
        if j >= insns.len() || !insns[j].text.starts_with("mov") || !insns[j].text.contains("%edx") {
            return Ok(None);
        }
        let (src, _) = two_ops(&insns[j].text)?;
        if !src.starts_with('$') {
            return Ok(None);
        }
        let new_val = parse_imm(&src)?;
        j += 1;
        if j < insns.len() && insns[j].text == "lock" {
            j += 1;
        }
        if j >= insns.len()
            || !(insns[j].text.starts_with("cmpxchg") || insns[j].text.starts_with("lock cmpxchg"))
        {
            return Ok(None);
        }
        let name = name
            .or_else(|| insns[j].symbol.clone())
            .or_else(|| match &self.rcx {
                Abs::GlobalAddr(name) => Some(name.clone()),
                _ => None,
            })
            .ok_or_else(|| "cmpxchg без имени глобальной ячейки".to_string())?;
        let var = *self
            .vars
            .get(&name)
            .ok_or_else(|| format!("CAS по неизвестной ячейке {name}"))?;
        self.cur_addr = insns[i].addr;
        j += 1;
        if j < insns.len() && insns[j].text.starts_with("sete") {
            j += 1;
        }
        let success_reg = self.alloc_reg();
        self.emit(OpOrJump::Op(Op::Cas {
            var,
            expected,
            new_val,
            success_reg,
        }));
        self.flag = Some(Flag {
            reg: success_reg,
            inverted: false,
        });
        self.rax = Abs::CheckReg(success_reg);
        self.rcx = Abs::CheckReg(success_reg);
        Ok(Some(j))
    }

    fn try_rust_atomic(&mut self, insns: &[Insn], i: usize) -> Result<Option<usize>, String> {
        if !insns[i].text.starts_with("lea") {
            return Ok(None);
        }
        let Some(name) = insns[i].symbol.clone() else {
            return Ok(None);
        };
        if let Some(next) = self.try_rust_load(insns, i, &name)? {
            return Ok(Some(next));
        }
        if let Some(next) = self.try_rust_store(insns, i, &name)? {
            return Ok(Some(next));
        }
        if let Some(next) = self.try_rust_cas(insns, i, &name)? {
            return Ok(Some(next));
        }
        Ok(None)
    }

    fn try_rust_load(
        &mut self,
        insns: &[Insn],
        i: usize,
        name: &str,
    ) -> Result<Option<usize>, String> {
        let mut j = i + 1;
        if j < insns.len() && insns[j].text.starts_with("mov") && insns[j].text.contains("%esi") {
            j += 1;
        }
        if j >= insns.len() || !insns[j].text.contains("Atomic") || !insns[j].text.contains("4load") {
            return Ok(None);
        }
        let var = *self
            .vars
            .get(name)
            .ok_or_else(|| format!("load по неизвестной ячейке {name}"))?;
        let reg = self.alloc_reg();
        self.cur_addr = insns[i].addr;
        self.emit(OpOrJump::Op(Op::Read { var, reg }));
        self.rax = Abs::CheckReg(reg);
        Ok(Some(j + 1))
    }

    fn try_rust_store(
        &mut self,
        insns: &[Insn],
        i: usize,
        name: &str,
    ) -> Result<Option<usize>, String> {
        let mut j = i + 1;
        let mut value = self.rsi.clone();
        if j < insns.len() && insns[j].text.starts_with("xor") && insns[j].text.contains("%eax") {
            self.rax = Abs::Const(0);
            j += 1;
        }
        if j < insns.len() && insns[j].text.starts_with("mov") && insns[j].text.contains("%esi") {
            let (src, _) = two_ops(&insns[j].text)?;
            value = if src.starts_with('$') {
                Abs::Const(parse_imm(&src)?)
            } else {
                self.read_src(&src, &insns[j])?
            };
            j += 1;
        }
        if j < insns.len() && insns[j].text.starts_with("mov") && insns[j].text.contains("%edx") {
            j += 1;
        }
        if j >= insns.len() || !insns[j].text.contains("Atomic") || !insns[j].text.contains("5store")
        {
            return Ok(None);
        }
        let var = *self
            .vars
            .get(name)
            .ok_or_else(|| format!("store по неизвестной ячейке {name}"))?;
        self.cur_addr = insns[i].addr;
        self.store_global(var, value)?;
        Ok(Some(j + 1))
    }

    fn try_rust_cas(
        &mut self,
        insns: &[Insn],
        i: usize,
        name: &str,
    ) -> Result<Option<usize>, String> {
        let mut j = i + 1;
        if j < insns.len() && insns[j].text.starts_with("xor") && insns[j].text.contains("%eax") {
            self.rax = Abs::Const(0);
            j += 1;
        }
        if j < insns.len() && insns[j].text.starts_with("mov") && insns[j].text.contains("%esi") {
            self.rsi = self.read_src(&two_ops(&insns[j].text)?.0, &insns[j])?;
            j += 1;
        }
        let expected = match self.rsi.clone() {
            Abs::Const(value) => value,
            _ => return Ok(None),
        };
        if j >= insns.len() || !insns[j].text.starts_with("mov") || !insns[j].text.contains("%edx") {
            return Ok(None);
        }
        let (src, _) = two_ops(&insns[j].text)?;
        if !src.starts_with('$') {
            return Ok(None);
        }
        let new_val = parse_imm(&src)?;
        j += 1;
        while j < insns.len() && insns[j].text.starts_with("mov") {
            j += 1;
        }
        if j >= insns.len() || !insns[j].text.contains("compare_exchange") {
            return Ok(None);
        }
        j += 1;
        while j < insns.len() && !insns[j].text.contains("6is_err") {
            j += 1;
        }
        if j >= insns.len() {
            return Ok(None);
        }
        j += 1;
        if j < insns.len() && insns[j].text.starts_with("test") {
            j += 1;
        }
        if j >= insns.len() || !(insns[j].text.starts_with("jne") || insns[j].text.starts_with("jnz"))
        {
            return Ok(None);
        }
        let retry = branch_target(&insns[j].text)?;
        let var = *self
            .vars
            .get(name)
            .ok_or_else(|| format!("CAS по неизвестной ячейке {name}"))?;
        let success_reg = self.alloc_reg();
        self.cur_addr = insns[i].addr;
        self.emit(OpOrJump::Op(Op::Cas {
            var,
            expected,
            new_val,
            success_reg,
        }));
        self.emit(OpOrJump::JumpZero {
            reg: success_reg,
            target_addr: retry,
        });
        Ok(Some(j + 1))
    }

    fn try_rust_mutex(&mut self, insns: &[Insn], i: usize) -> Result<Option<usize>, String> {
        if insns[i].text.starts_with("lea")
            && i + 2 < insns.len()
            && insns[i + 2].text.contains("5Mutex")
            && insns[i + 2].text.contains("4lock")
        {
            let name = insns[i]
                .symbol
                .clone()
                .or_else(|| insns[i + 1].symbol.clone())
                .ok_or_else(|| "lock без имени мьютекса".to_string())?;
            let mutex = *self
                .mutexes
                .get(&name)
                .ok_or_else(|| format!("неизвестный мьютекс {name}"))?;
            self.cur_addr = insns[i].addr;
            self.emit(OpOrJump::Op(Op::Lock { mutex }));
            self.held_mutexes.push(name);
            let mut j = i + 3;
            if j < insns.len() && insns[j].text.starts_with("jmp") {
                let target = branch_target(&insns[j].text)?;
                j += 1;
                while j < insns.len() && insns[j].addr < target {
                    j += 1;
                }
            }
            if j < insns.len() && insns[j].text.starts_with("test") {
                j += 1;
            }
            if j < insns.len() && (insns[j].text.starts_with("je") || insns[j].text.starts_with("jz"))
            {
                let target = branch_target(&insns[j].text)?;
                j += 1;
                while j < insns.len() && insns[j].addr < target {
                    j += 1;
                }
            }
            return Ok(Some(j));
        }
        if insns[i].text.starts_with("call") && insns[i].text.contains("MutexGuard") {
            let name = self
                .held_mutexes
                .pop()
                .ok_or_else(|| "unlock без удерживаемого мьютекса".to_string())?;
            let mutex = *self
                .mutexes
                .get(&name)
                .ok_or_else(|| format!("неизвестный мьютекс {name}"))?;
            self.emit(OpOrJump::Op(Op::Unlock { mutex }));
            return Ok(Some(i + 1));
        }
        Ok(None)
    }
}

fn rust_landing_pad(insns: &[Insn], start: usize, target: u64) -> bool {
    insns[start..]
        .iter()
        .take_while(|insn| insn.addr < target)
        .any(|insn| {
            insn.text.contains("drop_glue")
                || insn.text.contains("unwrap_failed")
                || insn.text.contains("Unwind_Resume")
                || insn.text.starts_with("ud2")
                || insn.text.starts_with("call   *")
                || insn.text.contains("core9panicking")
        })
}

fn add_abs(value: Abs, delta: i64, text: &str) -> Result<Abs, String> {
    match value {
        Abs::CheckReg(reg) => Ok(Abs::Add(reg, delta)),
        Abs::Add(reg, prev) => Ok(Abs::Add(reg, prev + delta)),
        Abs::Const(value) => Ok(Abs::Const(value + delta)),
        other => Err(format!(
            "сложение с неподдержанным значением {other:?} в `{text}`"
        )),
    }
}

fn skip_insn(text: &str) -> bool {
    text.starts_with("endbr")
        || text.starts_with("push")
        || text.starts_with("pop")
        || text == "leave"
        || text.starts_with("ret")
        || text.starts_with("nop")
        || (text.starts_with("sub") && text.contains("%rsp"))
        || text.contains("%fs:")
        || text.contains("%rsp,%rbp")
        || text.contains("%rbp,%rsp")
        || (text.starts_with("mov") && text.contains("%rdi,-"))
        || text.starts_with("cltq")
        || text.starts_with("int3")
        || text.starts_with("ud2")
        || (text.starts_with("and") && text.contains("$0x1"))
        || (text.starts_with("add") && text.contains("%rsp"))
}

fn two_ops(text: &str) -> Result<(String, String), String> {
    let rest = text.split_whitespace().skip(1).collect::<Vec<_>>().join(" ");
    let mut parts = rest.split(',');
    let src = parts
        .next()
        .ok_or_else(|| format!("нет операндов в `{text}`"))?
        .trim()
        .to_string();
    let dst = parts
        .next()
        .ok_or_else(|| format!("нет второго операнда в `{text}`"))?
        .trim()
        .to_string();
    Ok((src, dst))
}

fn stack_offset(op: &str) -> Option<i64> {
    let op = op.trim();
    if !op.ends_with("(%rbp)") && !op.ends_with("(%rsp)") {
        return None;
    }
    let raw = op.trim_end_matches("(%rbp)").trim_end_matches("(%rsp)");
    if raw.is_empty() {
        return Some(0);
    }
    parse_imm(raw).ok()
}

fn parse_imm(text: &str) -> Result<i64, String> {
    let text = text.trim().trim_start_matches('$');
    if let Some(hex) = text.strip_prefix("-0x") {
        let value = i64::from_str_radix(hex, 16).map_err(|_| format!("плохое число {text}"))?;
        return Ok(-value);
    }
    if let Some(hex) = text.strip_prefix("0x") {
        return i64::from_str_radix(hex, 16).map_err(|_| format!("плохое число {text}"));
    }
    text.parse::<i64>()
        .map_err(|_| format!("плохое число {text}"))
}

fn branch_target(text: &str) -> Result<u64, String> {
    let tok = text
        .split_whitespace()
        .nth(1)
        .ok_or_else(|| format!("нет цели перехода в `{text}`"))?;
    u64::from_str_radix(tok, 16).map_err(|_| format!("плохая цель перехода {tok}"))
}

fn materialize(items: &[(u64, OpOrJump)], zero_reg: Option<usize>) -> Result<Vec<Op>, String> {
    let mut pc_of_item = Vec::new();
    let mut pc = 0usize;
    for (_, item) in items {
        pc_of_item.push(pc);
        pc += match item {
            OpOrJump::JumpNotZero { .. } => 2,
            _ => 1,
        };
    }
    let end_pc = pc;
    let target_pc = |addr: u64| -> usize {
        items
            .iter()
            .enumerate()
            .find(|(_, (item_addr, _))| *item_addr >= addr)
            .map(|(idx, _)| pc_of_item[idx])
            .unwrap_or(end_pc)
    };
    let mut out = Vec::new();
    for (idx, (_, item)) in items.iter().enumerate() {
        match item {
            OpOrJump::Op(op) => out.push(op.clone()),
            OpOrJump::JumpZero { reg, target_addr } => out.push(Op::JumpIfZero {
                reg: *reg,
                target: target_pc(*target_addr),
            }),
            OpOrJump::Jump { target_addr } => {
                let reg = zero_reg.ok_or_else(|| "безусловный переход без нулевого регистра".to_string())?;
                out.push(Op::JumpIfZero {
                    reg,
                    target: target_pc(*target_addr),
                });
            }
            OpOrJump::JumpNotZero { reg, target_addr } => {
                let zero = zero_reg.ok_or_else(|| "переход по ненулю без нулевого регистра".to_string())?;
                let fallthrough = pc_of_item[idx] + 2;
                out.push(Op::JumpIfZero {
                    reg: *reg,
                    target: fallthrough,
                });
                out.push(Op::JumpIfZero {
                    reg: zero,
                    target: target_pc(*target_addr),
                });
            }
        }
    }
    Ok(out)
}

fn load_props(
    binary: &Path,
    model: Option<String>,
    max_steps: Option<String>,
    extra_requires: Vec<String>,
) -> Result<Props, String> {
    let mut props = Props {
        model: "sc".into(),
        max_steps: "32".into(),
        requires: Vec::new(),
    };
    let sidecar = binary.with_extension("props");
    if sidecar.exists() {
        let text = fs::read_to_string(&sidecar).map_err(|e| format!("{}: {e}", sidecar.display()))?;
        for raw in text.lines() {
            let line = raw.split('#').next().unwrap_or("").trim();
            if line.is_empty() {
                continue;
            }
            if let Some(value) = line.strip_prefix("model ") {
                props.model = value.trim().to_string();
            } else if let Some(value) = line.strip_prefix("max_steps ") {
                props.max_steps = value.trim().to_string();
            } else if line.starts_with("require ") {
                props.requires.push(line.to_string());
            }
        }
    }
    if let Some(model) = model {
        props.model = model;
    }
    if let Some(max_steps) = max_steps {
        props.max_steps = max_steps;
    }
    props.requires.extend(extra_requires);
    if props.model != "sc" && props.model != "tso" {
        return Err("model должен быть sc или tso".into());
    }
    Ok(props)
}

fn render_program(
    props: &Props,
    n_vars: usize,
    n_regs: usize,
    n_mutexes: usize,
    threads: &[Vec<Op>],
    vars: &BTreeMap<String, usize>,
) -> Result<String, String> {
    let mut out = String::new();
    out.push_str(&format!("model {}\n", props.model));
    out.push_str(&format!("vars {n_vars}\n"));
    out.push_str(&format!("regs {n_regs}\n"));
    out.push_str(&format!("mutexes {n_mutexes}\n"));
    out.push_str(&format!("max_steps {}\n", props.max_steps));
    for thread in threads {
        out.push_str("thread\n");
        for op in thread {
            out.push_str(&render_op(op));
            out.push('\n');
        }
        out.push_str("end\n");
    }
    for req in &props.requires {
        out.push_str(&render_require(req, vars)?);
        out.push('\n');
    }
    Ok(out)
}

fn render_op(op: &Op) -> String {
    match op {
        Op::Read { var, reg } => format!("read {var} {reg}"),
        Op::WriteConst { var, val } => format!("wc {var} {val}"),
        Op::WriteRegAdd { var, reg, delta } => format!("wra {var} {reg} {delta}"),
        Op::Cas {
            var,
            expected,
            new_val,
            success_reg,
        } => format!("cas {var} {expected} {new_val} {success_reg}"),
        Op::Lock { mutex } => format!("lock {mutex}"),
        Op::Unlock { mutex } => format!("unlock {mutex}"),
        Op::JumpIfZero { reg, target } => format!("jz {reg} {target}"),
        Op::Fence => "fence".into(),
    }
}

fn render_require(req: &str, vars: &BTreeMap<String, usize>) -> Result<String, String> {
    let parts: Vec<&str> = req.split_whitespace().collect();
    match parts.as_slice() {
        ["--require-mem", pair] => {
            let (name, value) = pair
                .split_once('=')
                .ok_or_else(|| format!("ожидалось NAME=VAL, получено {pair}"))?;
            mem_require(name, value, vars)
        }
        ["require", "mem", name, value] => mem_require(name, value, vars),
        ["require", "reg", process, reg, value] => {
            Ok(format!("require reg {process} {reg} {value}"))
        }
        ["--require-reg", spec] => {
            let (left, value) = spec
                .split_once('=')
                .ok_or_else(|| format!("ожидалось PROC,REG=VAL, получено {spec}"))?;
            let (process, reg) = left
                .split_once(',')
                .ok_or_else(|| format!("ожидалось PROC,REG=VAL, получено {spec}"))?;
            Ok(format!("require reg {process} {reg} {value}"))
        }
        _ => Err(format!("непонятное свойство `{req}`")),
    }
}

fn mem_require(name: &str, value: &str, vars: &BTreeMap<String, usize>) -> Result<String, String> {
    if let Ok(var) = name.parse::<usize>() {
        return Ok(format!("require mem {var} {value}"));
    }
    if let Some(&var) = vars.get(name) {
        return Ok(format!("require mem {var} {value}"));
    }
    for (key, &var) in vars {
        if rust_short_name(key).as_deref() == Some(name) {
            return Ok(format!("require mem {var} {value}"));
        }
    }
    Err(format!("нет глобальной ячейки {name}"))
}

fn rust_short_name(name: &str) -> Option<String> {
    let bytes = name.as_bytes();
    let mut i = bytes.len();
    while i > 0 && (bytes[i - 1].is_ascii_alphabetic() || bytes[i - 1] == b'_') {
        i -= 1;
    }
    let ident = &name[i..];
    if ident.is_empty() {
        return None;
    }
    let mut j = i;
    while j > 0 && bytes[j - 1].is_ascii_digit() {
        j -= 1;
    }
    if j == i {
        return None;
    }
    let digits = &name[j..i];
    for k in 1..=digits.len() {
        let piece = &digits[digits.len() - k..];
        if piece.starts_with('0') && piece.len() > 1 {
            continue;
        }
        if piece.parse::<usize>().ok() == Some(ident.len()) {
            return Some(ident.to_string());
        }
    }
    None
}

fn is_java_class(path: &Path) -> Result<bool, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(bytes.starts_with(&[0xCA, 0xFE, 0xBA, 0xBE]))
}

#[derive(Clone, Debug)]
struct JavaInsn {
    pc: u64,
    op: String,
    arg: String,
    comment: String,
}

#[derive(Clone, Debug)]
enum JVal {
    Const(i64),
    Reg(usize),
    Add(usize, i64),
    Ref(String),
}

fn lift_java(
    binary: &Path,
    output: Option<&str>,
    check: bool,
    model: Option<String>,
    max_steps: Option<String>,
    extra_requires: Vec<String>,
) -> Result<PathBuf, String> {
    let class_name = binary
        .file_stem()
        .and_then(|name| name.to_str())
        .ok_or_else(|| format!("плохое имя класса {}", binary.display()))?;
    let dir = binary
        .parent()
        .filter(|path| !path.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let dump = run(
        "javap",
        &[
            "-c",
            "-p",
            "-verbose",
            "-classpath",
            path_str(dir)?,
            class_name,
        ],
    )?;
    let methods = parse_javap_methods(&dump)?;
    let threads = discover_java_threads(&dump, &methods)?;
    let (vars, mutexes) = classify_java_fields(&methods, &threads)?;
    if vars.is_empty() && mutexes.is_empty() {
        return Err("в классе не найдены volatile-поля, AtomicLong или мониторы".into());
    }
    let mut lifted = Vec::new();
    let mut regs = 1usize;
    for thread in &threads {
        let body = methods
            .get(thread)
            .ok_or_else(|| format!("нет кода потока {thread}"))?;
        let (ops, used_regs) = lift_java_thread(body, &vars, &mutexes)?;
        regs = regs.max(used_regs);
        lifted.push(ops);
    }
    let props = load_props(binary, model, max_steps, extra_requires)?;
    let text = render_program(&props, vars.len(), regs, mutexes.len(), &lifted, &vars)?;
    let out = output
        .map(PathBuf::from)
        .unwrap_or_else(|| binary.with_extension("opdr"));
    fs::write(&out, &text).map_err(|e| format!("{}: {e}", out.display()))?;
    if check {
        run_checker(&out)?;
    }
    Ok(out)
}

fn parse_javap_methods(text: &str) -> Result<HashMap<String, Vec<JavaInsn>>, String> {
    let mut methods = HashMap::new();
    let mut current: Option<String> = None;
    let mut in_code = false;
    for raw in text.lines() {
        if let Some(name) = java_method_header(raw) {
            current = Some(name.clone());
            methods.entry(name).or_insert_with(Vec::new);
            in_code = false;
            continue;
        }
        if raw.trim() == "Code:" {
            in_code = true;
            continue;
        }
        if in_code {
            if let Some(insn) = parse_java_insn(raw) {
                if let Some(name) = current.as_ref() {
                    methods.get_mut(name).unwrap().push(insn);
                }
                continue;
            }
            let trimmed = raw.trim();
            if trimmed.starts_with("LineNumberTable:")
                || trimmed.starts_with("LocalVariableTable:")
                || trimmed.starts_with("Exception table:")
                || trimmed.starts_with("StackMapTable:")
                || trimmed.starts_with("Exceptions:")
            {
                in_code = false;
            }
        }
    }
    if methods.is_empty() {
        return Err("javap не нашёл методов".into());
    }
    Ok(methods)
}

fn java_method_header(line: &str) -> Option<String> {
    if !line.starts_with("  ") || line.starts_with("    ") {
        return None;
    }
    let line = line.trim();
    if !line.ends_with(';') || !line.contains('(') {
        return None;
    }
    let before = line.split('(').next()?;
    let name = before.split_whitespace().last()?;
    if name == "static" {
        return None;
    }
    Some(name.to_string())
}

fn parse_java_insn(line: &str) -> Option<JavaInsn> {
    let line = line.trim();
    let colon = line.find(':')?;
    let pc = line[..colon].trim().parse().ok()?;
    let rest = line[colon + 1..].trim();
    if rest.is_empty() {
        return None;
    }
    let (body, comment) = match rest.split_once("//") {
        Some((body, comment)) => (body.trim(), comment.trim().to_string()),
        None => (rest, String::new()),
    };
    let mut parts = body.split_whitespace();
    let op = parts.next()?.to_string();
    let arg = parts.collect::<Vec<_>>().join(" ");
    Some(JavaInsn {
        pc,
        op,
        arg,
        comment,
    })
}

fn discover_java_threads(
    dump: &str,
    methods: &HashMap<String, Vec<JavaInsn>>,
) -> Result<Vec<String>, String> {
    let mut threads = Vec::new();
    for line in dump.lines() {
        let line = line.trim();
        let Some(rest) = line.split("REF_invokeStatic ").nth(1) else {
            continue;
        };
        let Some(sig) = rest.split(':').next() else {
            continue;
        };
        let Some(name) = sig.rsplit('.').next() else {
            continue;
        };
        if name == "metafactory" || name == "main" {
            continue;
        }
        if methods.contains_key(name) && !threads.iter().any(|item| item == name) {
            threads.push(name.to_string());
        }
    }
    if threads.is_empty() {
        return Err("не найдены потоки Java: нужен Thread с ссылкой на метод".into());
    }
    Ok(threads)
}

fn classify_java_fields(
    methods: &HashMap<String, Vec<JavaInsn>>,
    threads: &[String],
) -> Result<(BTreeMap<String, usize>, BTreeMap<String, usize>), String> {
    let mut vars = BTreeMap::new();
    let mut mutexes = BTreeMap::new();
    for thread in threads {
        let Some(insns) = methods.get(thread) else {
            continue;
        };
        for insn in insns {
            let Some((name, desc)) = java_field(&insn.comment) else {
                continue;
            };
            if desc == "J" || desc.contains("AtomicLong") {
                if !mutexes.contains_key(&name) && !vars.contains_key(&name) {
                    let idx = vars.len();
                    vars.insert(name, idx);
                }
            } else if desc == "Ljava/lang/Object;" && !mutexes.contains_key(&name) {
                let idx = mutexes.len();
                mutexes.insert(name, idx);
            }
        }
    }
    Ok((vars, mutexes))
}

fn java_field(comment: &str) -> Option<(String, String)> {
    let rest = comment.strip_prefix("Field ")?;
    let (name, desc) = rest.split_once(':')?;
    Some((name.to_string(), desc.to_string()))
}

fn lift_java_thread(
    insns: &[JavaInsn],
    vars: &BTreeMap<String, usize>,
    mutexes: &BTreeMap<String, usize>,
) -> Result<(Vec<Op>, usize), String> {
    let mut stack: Vec<JVal> = Vec::new();
    let mut locals: HashMap<u64, JVal> = HashMap::new();
    let mut items: Vec<(u64, OpOrJump)> = Vec::new();
    let mut next_reg = 0usize;
    let mut zero_reg = None;
    let mut i = 0usize;
    while i < insns.len() {
        let insn = &insns[i];
        match insn.op.as_str() {
            "getstatic" => {
                let (name, desc) = java_field(&insn.comment)
                    .ok_or_else(|| format!("нет поля в `{}`", insn.comment))?;
                if desc == "J" {
                    let var = *vars
                        .get(&name)
                        .ok_or_else(|| format!("нет ячейки {name}"))?;
                    let reg = next_reg;
                    next_reg += 1;
                    items.push((insn.pc, OpOrJump::Op(Op::Read { var, reg })));
                    stack.push(JVal::Reg(reg));
                } else {
                    stack.push(JVal::Ref(name));
                }
            }
            "putstatic" => {
                let (name, desc) = java_field(&insn.comment)
                    .ok_or_else(|| format!("нет поля в `{}`", insn.comment))?;
                if desc != "J" {
                    return Err(format!("неподдержанная запись поля {name}"));
                }
                let var = *vars
                    .get(&name)
                    .ok_or_else(|| format!("нет ячейки {name}"))?;
                match java_pop(&mut stack)? {
                    JVal::Const(val) => {
                        items.push((insn.pc, OpOrJump::Op(Op::WriteConst { var, val })));
                    }
                    JVal::Reg(reg) => {
                        items.push((
                            insn.pc,
                            OpOrJump::Op(Op::WriteRegAdd {
                                var,
                                reg,
                                delta: 0,
                            }),
                        ));
                    }
                    JVal::Add(reg, delta) => {
                        items.push((
                            insn.pc,
                            OpOrJump::Op(Op::WriteRegAdd { var, reg, delta }),
                        ));
                    }
                    other => {
                        return Err(format!("запись неподдержанного значения {other:?}"));
                    }
                }
            }
            "lconst_0" => stack.push(JVal::Const(0)),
            "lconst_1" => stack.push(JVal::Const(1)),
            "ldc2_w" => {
                let value = insn
                    .comment
                    .strip_prefix("long ")
                    .and_then(|text| text.strip_suffix('l'))
                    .ok_or_else(|| format!("нет константы в `{}`", insn.comment))?
                    .parse::<i64>()
                    .map_err(|_| format!("плохая константа `{}`", insn.comment))?;
                stack.push(JVal::Const(value));
            }
            "lstore_0" | "lstore_1" | "lstore_2" | "lstore_3" => {
                let slot = java_slot(&insn.op)?;
                locals.insert(slot, java_pop(&mut stack)?);
            }
            "lstore" | "astore" | "astore_0" | "astore_1" | "astore_2" | "astore_3" => {
                let slot = if insn.arg.is_empty() {
                    java_slot(&insn.op)?
                } else {
                    insn.arg.parse().map_err(|_| format!("плохой слот `{}`", insn.arg))?
                };
                locals.insert(slot, java_pop(&mut stack)?);
            }
            "lload_0" | "lload_1" | "lload_2" | "lload_3" | "aload_0" | "aload_1" | "aload_2"
            | "aload_3" => {
                let slot = java_slot(&insn.op)?;
                let value = locals
                    .get(&slot)
                    .cloned()
                    .ok_or_else(|| format!("пустой локальный слот {slot}"))?;
                stack.push(value);
            }
            "lload" | "aload" => {
                let slot: u64 = insn
                    .arg
                    .parse()
                    .map_err(|_| format!("плохой слот `{}`", insn.arg))?;
                let value = locals
                    .get(&slot)
                    .cloned()
                    .ok_or_else(|| format!("пустой локальный слот {slot}"))?;
                stack.push(value);
            }
            "ladd" => {
                let right = java_pop(&mut stack)?;
                let left = java_pop(&mut stack)?;
                stack.push(java_add(left, right)?);
            }
            "lcmp" => {
                let right = java_pop(&mut stack)?;
                let left = java_pop(&mut stack)?;
                match (left, right) {
                    (JVal::Reg(reg), JVal::Const(0)) => stack.push(JVal::Reg(reg)),
                    (left, right) => {
                        return Err(format!("сравнение неподдержанных значений {left:?} и {right:?}"));
                    }
                }
            }
            "dup" => {
                let value = stack
                    .last()
                    .cloned()
                    .ok_or_else(|| "dup пустого стека".to_string())?;
                stack.push(value);
            }
            "monitorenter" => {
                let mutex = java_mutex(&java_pop(&mut stack)?, mutexes)?;
                items.push((insn.pc, OpOrJump::Op(Op::Lock { mutex })));
            }
            "monitorexit" => {
                let mutex = java_mutex(&java_pop(&mut stack)?, mutexes)?;
                items.push((insn.pc, OpOrJump::Op(Op::Unlock { mutex })));
            }
            "invokevirtual" => {
                if insn.comment.contains("AtomicLong.compareAndSet:(JJ)Z") {
                    let new_val = java_const(&java_pop(&mut stack)?)?;
                    let expected = java_const(&java_pop(&mut stack)?)?;
                    let name = java_ref(&java_pop(&mut stack)?)?;
                    let var = *vars
                        .get(&name)
                        .ok_or_else(|| format!("нет ячейки {name}"))?;
                    let success_reg = next_reg;
                    next_reg += 1;
                    items.push((
                        insn.pc,
                        OpOrJump::Op(Op::Cas {
                            var,
                            expected,
                            new_val,
                            success_reg,
                        }),
                    ));
                    stack.push(JVal::Reg(success_reg));
                } else if insn.comment.contains("AtomicLong.set:(J)V") {
                    let val = java_const(&java_pop(&mut stack)?)?;
                    let name = java_ref(&java_pop(&mut stack)?)?;
                    let var = *vars
                        .get(&name)
                        .ok_or_else(|| format!("нет ячейки {name}"))?;
                    items.push((insn.pc, OpOrJump::Op(Op::WriteConst { var, val })));
                } else {
                    return Err(format!("неподдержанный вызов `{}`", insn.comment));
                }
            }
            "ifeq" | "ifne" => {
                let reg = match java_pop(&mut stack)? {
                    JVal::Reg(reg) => reg,
                    other => {
                        return Err(format!("ветвление по неподдержанному значению {other:?}"));
                    }
                };
                let target = java_target(&insn.arg)?;
                if insn.op == "ifeq" {
                    items.push((insn.pc, OpOrJump::JumpZero { reg, target_addr: target }));
                } else {
                    items.push((
                        insn.pc,
                        OpOrJump::JumpNotZero {
                            reg,
                            target_addr: target,
                        },
                    ));
                }
            }
            "goto" => {
                let target = java_target(&insn.arg)?;
                if java_skips_handler(insns, i + 1, target) {
                    while i + 1 < insns.len() && insns[i + 1].pc < target {
                        i += 1;
                    }
                } else {
                    if zero_reg.is_none() {
                        zero_reg = Some(next_reg);
                        next_reg += 1;
                    }
                    items.push((insn.pc, OpOrJump::Jump { target_addr: target }));
                }
            }
            "return" => break,
            "athrow" | "pop" => {}
            other => {
                return Err(format!(
                    "неподдержанная инструкция `{other}` на {}",
                    insn.pc
                ));
            }
        }
        i += 1;
    }
    let used = next_reg.max(zero_reg.map(|reg| reg + 1).unwrap_or(0)).max(1);
    Ok((materialize(&items, zero_reg)?, used))
}

fn java_pop(stack: &mut Vec<JVal>) -> Result<JVal, String> {
    stack.pop().ok_or_else(|| "пустой стек Java".to_string())
}

fn java_slot(op: &str) -> Result<u64, String> {
    op.chars()
        .last()
        .and_then(|ch| ch.to_digit(10))
        .map(u64::from)
        .ok_or_else(|| format!("нет слота в `{op}`"))
}

fn java_add(left: JVal, right: JVal) -> Result<JVal, String> {
    match (left, right) {
        (JVal::Reg(reg), JVal::Const(delta)) | (JVal::Const(delta), JVal::Reg(reg)) => {
            Ok(JVal::Add(reg, delta))
        }
        (JVal::Add(reg, delta), JVal::Const(extra))
        | (JVal::Const(extra), JVal::Add(reg, delta)) => Ok(JVal::Add(reg, delta + extra)),
        (left, right) => Err(format!("сложение неподдержанных значений {left:?} и {right:?}")),
    }
}

fn java_const(value: &JVal) -> Result<i64, String> {
    match value {
        JVal::Const(value) => Ok(*value),
        other => Err(format!("ожидалась константа, получено {other:?}")),
    }
}

fn java_ref(value: &JVal) -> Result<String, String> {
    match value {
        JVal::Ref(name) => Ok(name.clone()),
        other => Err(format!("ожидалась ссылка на поле, получено {other:?}")),
    }
}

fn java_mutex(value: &JVal, mutexes: &BTreeMap<String, usize>) -> Result<usize, String> {
    let name = java_ref(value)?;
    mutexes
        .get(&name)
        .copied()
        .ok_or_else(|| format!("нет мьютекса {name}"))
}

fn java_target(arg: &str) -> Result<u64, String> {
    arg.split_whitespace()
        .next()
        .ok_or_else(|| format!("нет цели перехода в `{arg}`"))?
        .parse()
        .map_err(|_| format!("плохая цель перехода {arg}"))
}

fn java_skips_handler(insns: &[JavaInsn], start: usize, target: u64) -> bool {
    insns[start..]
        .iter()
        .take_while(|insn| insn.pc < target)
        .any(|insn| insn.op == "athrow")
}

fn run_checker(program: &Path) -> Result<(), String> {
    let checker = [
        PathBuf::from("target/release/opdr"),
        PathBuf::from("target/debug/opdr"),
    ]
    .into_iter()
    .find(|path| path.exists())
    .ok_or_else(|| "сначала соберите opdr: cargo build --release --bin opdr".to_string())?;
    let status = Command::new(checker)
        .arg("check")
        .arg(program)
        .status()
        .map_err(|e| format!("opdr: {e}"))?;
    if status.code() == Some(2) {
        return Err("проверщик отверг поднятую программу".into());
    }
    Ok(())
}
