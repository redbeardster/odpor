use std::collections::HashMap;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use num_bigint::BigInt;

#[derive(Debug, Clone)]
pub struct ZError(pub String);

impl fmt::Display for ZError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ZError {}

type Result<T> = std::result::Result<T, ZError>;

fn err<T>(msg: impl Into<String>) -> Result<T> {
    Err(ZError(msg.into()))
}

#[derive(Clone, Debug)]
pub(crate) enum Expr {
    Int(BigInt),
    Bool(bool),
    None,
    Unit,
    Wild,
    Name(String),
    Ctor(String, Vec<Expr>),
    Seq(Vec<Expr>),
    Tuple(Vec<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    Apply(Box<Expr>, Box<Expr>),
    Lambda(Vec<String>, Box<Expr>),
    Let(Pat, Box<Expr>, Box<Expr>),
    Case(Box<Expr>, Vec<(Pat, Expr)>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Len(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Cmp(CmpOp, Box<Expr>, Box<Expr>),
    Add(AddOp, Box<Expr>, Box<Expr>),
    Concat(Box<Expr>, Box<Expr>),
    Override(Box<Expr>, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum CmpOp {
    Eq,
    Lt,
    Le,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum AddOp {
    Add,
    Sub,
}

#[derive(Clone, Debug)]
pub(crate) enum Pat {
    Wild,
    Var(String),
    Int(BigInt),
    Bool(bool),
    None,
    Ctor(String, Vec<Pat>),
    Seq(Vec<Pat>),
    Tuple(Vec<Pat>),
    Concat(Box<Pat>, Box<Pat>),
}

#[derive(Clone)]
pub(crate) enum Value {
    Int(BigInt),
    Bool(bool),
    None,
    Unit,
    Ctor {
        name: String,
        args: Rc<Vec<Value>>,
    },
    Seq(Rc<Vec<Value>>),
    Tuple(Rc<Vec<Value>>),
    Fun(String),
    Partial {
        name: String,
        args: Rc<Vec<Value>>,
    },
    Closure {
        binders: Rc<Vec<String>>,
        body: Rc<Expr>,
        env: Rc<Env>,
    },
    Native(Rc<Native>),
}

impl Value {
    pub(crate) fn seq(items: Vec<Value>) -> Self {
        Value::Seq(Rc::new(items))
    }

    pub(crate) fn tuple(items: Vec<Value>) -> Self {
        Value::Tuple(Rc::new(items))
    }

    pub(crate) fn ctor(name: impl Into<String>, args: Vec<Value>) -> Self {
        Value::Ctor {
            name: name.into(),
            args: Rc::new(args),
        }
    }
}

#[derive(Clone)]
pub(crate) enum Native {
    ProgramCode(Arc<Vec<Vec<Value>>>),
    Override {
        fun: Box<Value>,
        key: Box<Value>,
        value: Box<Value>,
    },
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::None, Value::None) | (Value::Unit, Value::Unit) => true,
            (Value::Ctor { name: n1, args: a1 }, Value::Ctor { name: n2, args: a2 }) => {
                n1 == n2 && a1 == a2
            }
            (Value::Seq(a), Value::Seq(b)) => a == b,
            (Value::Tuple(a), Value::Tuple(b)) => a == b,
            (Value::Fun(a), Value::Fun(b)) => a == b,
            (Value::Partial { name: n1, args: a1 }, Value::Partial { name: n2, args: a2 }) => {
                n1 == n2 && a1 == a2
            }
            _ => false,
        }
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(n) => write!(f, "{n}"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::None => write!(f, "none"),
            Value::Unit => write!(f, "()"),
            Value::Ctor { name, args } => {
                write!(f, "{name}")?;
                if !args.is_empty() {
                    write!(f, "⟨")?;
                    for (i, arg) in args.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{arg:?}")?;
                    }
                    write!(f, "⟩")?;
                }
                Ok(())
            }
            Value::Seq(items) => {
                write!(f, "⟨")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{item:?}")?;
                }
                write!(f, "⟩")
            }
            Value::Tuple(items) => {
                write!(f, "(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{item:?}")?;
                }
                write!(f, ")")
            }
            Value::Fun(name) => write!(f, "<fun {name}>"),
            Value::Partial { name, args } => write!(f, "<partial {name}/{args:?}>"),
            Value::Closure { .. } => write!(f, "<closure>"),
            Value::Native(_) => write!(f, "<native>"),
        }
    }
}

type Env = HashMap<String, Value>;

#[derive(Clone)]
struct Tok {
    value: String,
}

struct Parser {
    tokens: Vec<Tok>,
    i: usize,
}

impl Parser {
    fn peek(&self) -> &str {
        self.tokens
            .get(self.i)
            .map(|t| t.value.as_str())
            .unwrap_or("EOF")
    }

    fn eat(&mut self, expected: Option<&str>) -> Result<String> {
        let tok = self.peek().to_string();
        if tok == "EOF" && expected.is_some() {
            return err(format!("expected {expected:?}, got EOF"));
        }
        if let Some(expected) = expected {
            if tok != expected {
                return err(format!("expected {expected:?}, got {tok:?}"));
            }
        }
        self.i += 1;
        Ok(tok)
    }

    fn accept(&mut self, value: &str) -> bool {
        if self.peek() == value {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn parse_expr(&mut self) -> Result<Expr> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<Expr> {
        let mut node = self.parse_and()?;
        while self.accept("∨") {
            node = Expr::Or(Box::new(node), Box::new(self.parse_and()?));
        }
        Ok(node)
    }

    fn parse_and(&mut self) -> Result<Expr> {
        let mut node = self.parse_cmp()?;
        while self.accept("∧") {
            node = Expr::And(Box::new(node), Box::new(self.parse_cmp()?));
        }
        Ok(node)
    }

    fn parse_cmp(&mut self) -> Result<Expr> {
        let mut node = self.parse_concat()?;
        while matches!(self.peek(), "=" | "<" | "≤") {
            let op = match self.eat(None)?.as_str() {
                "=" => CmpOp::Eq,
                "<" => CmpOp::Lt,
                _ => CmpOp::Le,
            };
            node = Expr::Cmp(op, Box::new(node), Box::new(self.parse_concat()?));
        }
        Ok(node)
    }

    fn parse_concat(&mut self) -> Result<Expr> {
        let mut node = self.parse_add()?;
        while self.accept("⌢") {
            node = Expr::Concat(Box::new(node), Box::new(self.parse_add()?));
        }
        Ok(node)
    }

    fn parse_add(&mut self) -> Result<Expr> {
        let mut node = self.parse_override()?;
        while matches!(self.peek(), "+" | "−") {
            let op = if self.eat(None)? == "+" {
                AddOp::Add
            } else {
                AddOp::Sub
            };
            node = Expr::Add(op, Box::new(node), Box::new(self.parse_override()?));
        }
        Ok(node)
    }

    fn parse_override(&mut self) -> Result<Expr> {
        let mut node = self.parse_apply()?;
        while self.accept("⊕") {
            self.eat(Some("{"))?;
            let key = self.parse_expr()?;
            self.eat(Some("↦"))?;
            let value = self.parse_expr()?;
            self.eat(Some("}"))?;
            node = Expr::Override(Box::new(node), Box::new(key), Box::new(value));
        }
        Ok(node)
    }

    fn parse_apply(&mut self) -> Result<Expr> {
        let mut node = self.parse_unary()?;
        loop {
            if self.peek() == "EOF" {
                break;
            }
            if self.peek() == "(" {
                self.eat(None)?;
                let args = self.parse_args(")")?;
                node = Expr::Call(Box::new(node), args);
            } else if self.peek() == "⟨" {
                if let Expr::Name(name) = node {
                    self.eat(None)?;
                    let args = self.parse_args("⟩")?;
                    node = Expr::Ctor(name, args);
                } else {
                    break;
                }
            } else if self.is_atom_start()
                && matches!(node, Expr::Name(_) | Expr::Call(_, _) | Expr::Apply(_, _))
            {
                node = Expr::Apply(Box::new(node), Box::new(self.parse_unary()?));
            } else {
                break;
            }
        }
        Ok(node)
    }

    fn is_atom_start(&self) -> bool {
        let tok = self.peek();
        if tok == "EOF" || matches!(tok, "of" | "then" | "else" | "let" | "case" | "if" | "λ") {
            return false;
        }
        matches!(tok, "(" | "⟨" | "true" | "false" | "none" | "¬" | "#")
            || tok.starts_with(|c: char| c.is_ascii_digit())
            || tok.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            || (tok.starts_with('-')
                && tok[1..].chars().all(|c| c.is_ascii_digit())
                && tok.len() > 1)
    }

    fn parse_unary(&mut self) -> Result<Expr> {
        if self.accept("¬") {
            return Ok(Expr::Not(Box::new(self.parse_apply()?)));
        }
        if self.accept("−") {
            return Ok(Expr::Neg(Box::new(self.parse_apply()?)));
        }
        if self.accept("#") {
            return Ok(Expr::Len(Box::new(self.parse_apply()?)));
        }
        self.parse_atom()
    }

    fn parse_atom(&mut self) -> Result<Expr> {
        let tok = self.peek().to_string();
        if tok == "(" {
            self.eat(None)?;
            if self.accept(")") {
                return Ok(Expr::Unit);
            }
            if self.accept("λ") {
                let binders = self.parse_binders()?;
                self.eat(Some("•"))?;
                let body = self.parse_expr()?;
                self.eat(Some(")"))?;
                return Ok(Expr::Lambda(binders, Box::new(body)));
            }
            if self.accept("let") {
                let pat = self.parse_pattern()?;
                self.eat(Some("=="))?;
                let rhs = self.parse_expr()?;
                self.eat(Some("•"))?;
                let body = self.parse_expr()?;
                self.eat(Some(")"))?;
                return Ok(Expr::Let(pat, Box::new(rhs), Box::new(body)));
            }
            if self.accept("case") {
                return self.parse_case(")");
            }
            if self.accept("if") {
                let cond = self.parse_expr()?;
                self.eat(Some("then"))?;
                let then = self.parse_expr()?;
                self.eat(Some("else"))?;
                let otherwise = self.parse_expr()?;
                self.eat(Some(")"))?;
                return Ok(Expr::If(
                    Box::new(cond),
                    Box::new(then),
                    Box::new(otherwise),
                ));
            }
            let node = self.parse_expr()?;
            if self.accept(",") {
                let mut items = vec![node, self.parse_expr()?];
                while self.accept(",") {
                    items.push(self.parse_expr()?);
                }
                self.eat(Some(")"))?;
                return Ok(Expr::Tuple(items));
            }
            self.eat(Some(")"))?;
            return Ok(node);
        }
        if tok == "⟨" {
            self.eat(None)?;
            if self.accept("⟩") {
                return Ok(Expr::Seq(Vec::new()));
            }
            let mut items = vec![self.parse_expr()?];
            while self.accept(",") {
                items.push(self.parse_expr()?);
            }
            self.eat(Some("⟩"))?;
            return Ok(Expr::Seq(items));
        }
        if tok == "true" || tok == "false" {
            self.eat(None)?;
            return Ok(Expr::Bool(tok == "true"));
        }
        if tok == "none" {
            self.eat(None)?;
            return Ok(Expr::None);
        }
        if is_int_token(&tok) {
            self.eat(None)?;
            return Ok(Expr::Int(
                tok.parse().map_err(|_| ZError(format!("bad int {tok}")))?,
            ));
        }
        if tok == "_" {
            self.eat(None)?;
            return Ok(Expr::Wild);
        }
        if is_ident(&tok) {
            let name = self.eat(None)?;
            if self.accept("⟨") {
                let args = self.parse_args("⟩")?;
                return Ok(Expr::Ctor(name, args));
            }
            if name.chars().next().is_some_and(|c| c.is_uppercase()) && self.peek() != "(" {
                return Ok(Expr::Ctor(name, Vec::new()));
            }
            return Ok(Expr::Name(name));
        }
        err(format!("unexpected token {tok:?}"))
    }

    fn parse_case(&mut self, close: &str) -> Result<Expr> {
        let scrut = self.parse_expr()?;
        self.eat(Some("of"))?;
        let mut clauses = Vec::new();
        loop {
            self.accept("|");
            let pat = self.parse_pattern()?;
            self.eat(Some("⇒"))?;
            let body = self.parse_expr()?;
            clauses.push((pat, body));
            if self.peek() == close {
                break;
            }
            if self.peek() != "|" {
                return err(format!("expected case clause, got {:?}", self.peek()));
            }
        }
        self.eat(Some(close))?;
        Ok(Expr::Case(Box::new(scrut), clauses))
    }

    fn parse_binders(&mut self) -> Result<Vec<String>> {
        let mut binders = Vec::new();
        loop {
            let name = self.eat(None)?;
            if self.accept(":") {
                self.parse_type()?;
            }
            binders.push(name);
            if !self.accept(",") {
                break;
            }
        }
        Ok(binders)
    }

    fn parse_type(&mut self) -> Result<()> {
        self.parse_type_atom()?;
        while self.accept("×") {
            self.parse_type_atom()?;
        }
        if self.accept("→") {
            self.parse_type()?;
        }
        Ok(())
    }

    fn parse_type_atom(&mut self) -> Result<()> {
        let tok = self.peek().to_string();
        if tok == "(" {
            self.eat(None)?;
            self.parse_type()?;
            if self.accept("×") {
                self.parse_type()?;
                while self.accept("×") {
                    self.parse_type()?;
                }
                self.eat(Some(")"))?;
                return Ok(());
            }
            self.eat(Some(")"))?;
            return Ok(());
        }
        if matches!(tok.as_str(), "ℕ" | "ℤ" | "𝔹") {
            self.eat(None)?;
            return Ok(());
        }
        if tok == "seq" {
            self.eat(None)?;
            self.parse_type_atom()?;
            return Ok(());
        }
        if is_ident(&tok) {
            self.eat(None)?;
            if self.accept("[") {
                self.parse_type()?;
                self.eat(Some("]"))?;
            }
            return Ok(());
        }
        err(format!("unexpected type token {tok:?}"))
    }

    fn parse_args(&mut self, close: &str) -> Result<Vec<Expr>> {
        if self.accept(close) {
            return Ok(Vec::new());
        }
        let mut args = vec![self.parse_expr()?];
        while self.accept(",") {
            args.push(self.parse_expr()?);
        }
        self.eat(Some(close))?;
        Ok(args)
    }

    fn parse_pattern(&mut self) -> Result<Pat> {
        let mut node = self.parse_pat_atom()?;
        while self.accept("⌢") {
            node = Pat::Concat(Box::new(node), Box::new(self.parse_pat_atom()?));
        }
        Ok(node)
    }

    fn parse_pat_atom(&mut self) -> Result<Pat> {
        let tok = self.peek().to_string();
        if tok == "_" {
            self.eat(None)?;
            return Ok(Pat::Wild);
        }
        if tok == "⟨" {
            self.eat(None)?;
            if self.accept("⟩") {
                return Ok(Pat::Seq(Vec::new()));
            }
            let mut items = vec![self.parse_pattern()?];
            while self.accept(",") {
                items.push(self.parse_pattern()?);
            }
            self.eat(Some("⟩"))?;
            return Ok(Pat::Seq(items));
        }
        if tok == "(" {
            self.eat(None)?;
            let first = self.parse_pattern()?;
            if self.accept(",") {
                let mut items = vec![first, self.parse_pattern()?];
                while self.accept(",") {
                    items.push(self.parse_pattern()?);
                }
                self.eat(Some(")"))?;
                return Ok(Pat::Tuple(items));
            }
            self.eat(Some(")"))?;
            return Ok(first);
        }
        if tok == "true" || tok == "false" {
            self.eat(None)?;
            return Ok(Pat::Bool(tok == "true"));
        }
        if tok == "none" {
            self.eat(None)?;
            return Ok(Pat::None);
        }
        if is_int_token(&tok) {
            self.eat(None)?;
            return Ok(Pat::Int(
                tok.parse().map_err(|_| ZError(format!("bad int {tok}")))?,
            ));
        }
        if is_ident(&tok) {
            let name = self.eat(None)?;
            if self.accept("⟨") {
                let mut args = Vec::new();
                if !self.accept("⟩") {
                    args.push(self.parse_pattern()?);
                    while self.accept(",") {
                        args.push(self.parse_pattern()?);
                    }
                    self.eat(Some("⟩"))?;
                }
                return Ok(Pat::Ctor(name, args));
            }
            return Ok(Pat::Var(name));
        }
        err(format!("unexpected pattern token {tok:?}"))
    }
}

fn is_ident(tok: &str) -> bool {
    if tok == "EOF" {
        return false;
    }
    let mut chars = tok.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {
            chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        }
        _ => false,
    }
}

fn is_int_token(tok: &str) -> bool {
    let digits = tok.strip_prefix('-').unwrap_or(tok);
    !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit())
}

fn tokenize(text: &str) -> Result<Vec<Tok>> {
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0;
    let mut tokens = Vec::new();
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '(' && i + 1 < chars.len() && chars[i + 1] == '*' {
            i += 2;
            let mut closed = false;
            while i + 1 < chars.len() {
                if chars[i] == '*' && chars[i + 1] == ')' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return err("unclosed comment");
            }
            continue;
        }
        if c == '=' && i + 1 < chars.len() && chars[i + 1] == '=' {
            tokens.push(Tok { value: "==".into() });
            i += 2;
            continue;
        }
        if "∀•λ⟨⟩∧∨¬≤⊕↦⌢−→×ℕℤ𝔹⇒=<|>+(),_|:{}[]#".contains(c) {
            tokens.push(Tok {
                value: c.to_string(),
            });
            i += 1;
            continue;
        }
        if c == '-' || c.is_ascii_digit() {
            let start = i;
            if c == '-' {
                i += 1;
                if i >= chars.len() || !chars[i].is_ascii_digit() {
                    return err(format!(
                        "cannot tokenize at {:?}",
                        &text[char_index(text, start)..]
                    ));
                }
            }
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            tokens.push(Tok {
                value: chars[start..i].iter().collect(),
            });
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            tokens.push(Tok {
                value: chars[start..i].iter().collect(),
            });
            continue;
        }
        return err(format!("cannot tokenize at {c:?}"));
    }
    tokens.push(Tok {
        value: "EOF".into(),
    });
    Ok(tokens)
}

fn char_index(text: &str, n: usize) -> usize {
    text.char_indices()
        .nth(n)
        .map(|(i, _)| i)
        .unwrap_or(text.len())
}

struct Fun {
    equations: Vec<(Vec<Pat>, Expr)>,
}

pub(crate) struct ZMachine {
    funs: HashMap<String, Fun>,
    globals: Env,
}

impl ZMachine {
    pub fn load(path: &Path) -> Result<Self> {
        let text =
            fs::read_to_string(path).map_err(|e| ZError(format!("{}: {e}", path.display())))?;
        let mut machine = Self {
            funs: HashMap::new(),
            globals: HashMap::new(),
        };
        machine.load_text(&text)?;
        Ok(machine)
    }

    fn load_text(&mut self, text: &str) -> Result<()> {
        let mut rest = text;
        let mut found = false;
        while let Some(start) = rest.find('┌') {
            rest = &rest[start + '┌'.len_utf8()..];
            let Some(end) = rest.find('└') else {
                return err("unclosed operation box");
            };
            let block = &rest[..end];
            rest = &rest[end + '└'.len_utf8()..];
            found = true;
            let lines: Vec<&str> = block
                .lines()
                .map(str::trim_end)
                .filter(|line| !line.trim().is_empty())
                .collect();
            if lines.is_empty() {
                continue;
            }
            let name = lines[0].split(':').next().unwrap_or("").trim().to_string();
            let body = lines[1..].join("\n");
            let mut parsed = Vec::new();
            for eq in split_equations(&body) {
                parsed.push(self.parse_equation(&name, &eq)?);
            }
            self.funs.insert(name.clone(), Fun { equations: parsed });
            self.globals.insert(name.clone(), Value::Fun(name));
        }
        if !found {
            return err("no operation boxes found");
        }
        self.globals
            .insert("less_eq".into(), Value::Fun("less_eq".into()));
        Ok(())
    }

    fn parse_equation(&self, name: &str, text: &str) -> Result<(Vec<Pat>, Expr)> {
        let mut parser = Parser {
            tokens: tokenize(text)?,
            i: 0,
        };
        if parser.accept("∀") {
            while parser.peek() != "•" && parser.peek() != "EOF" {
                parser.eat(None)?;
            }
            parser.eat(Some("•"))?;
        }
        let left = parser.parse_apply()?;
        parser.eat(Some("="))?;
        let right = parser.parse_expr()?;
        if parser.peek() != "EOF" {
            return err(format!("trailing input in {name}: {}", parser.peek()));
        }
        let pats = lhs_patterns(name, &left)?;
        Ok((pats, right))
    }

    pub fn call(&mut self, name: &str, args: &[Value]) -> Result<Value> {
        let mut value = self
            .globals
            .get(name)
            .cloned()
            .ok_or_else(|| ZError(format!("unknown function {name}")))?;
        if args.is_empty() {
            if let Value::Fun(fun) = &value {
                return self.apply_defined(fun, &[]);
            }
        }
        for arg in args {
            value = self.apply(value, arg.clone())?;
        }
        Ok(value)
    }

    fn apply(&mut self, fun: Value, arg: Value) -> Result<Value> {
        match fun {
            Value::Fun(name) => self.apply_defined(&name, &[arg]),
            Value::Partial { name, args } => {
                let mut args = (*args).clone();
                args.push(arg);
                self.apply_defined(&name, &args)
            }
            Value::Closure { binders, body, env } => {
                let mut env = (*env).clone();
                env.insert(binders[0].clone(), arg);
                if binders.len() == 1 {
                    self.eval(&body, &env)
                } else {
                    Ok(Value::Closure {
                        binders: Rc::new(binders[1..].to_vec()),
                        body,
                        env: Rc::new(env),
                    })
                }
            }
            Value::Ctor { name, args } => apply_ctor(&name, &args, arg),
            Value::Native(native) => match native.as_ref() {
                Native::ProgramCode(code) => {
                    let Value::Int(pid) = arg else {
                        return err(format!("program code expects a process id, got {arg:?}"));
                    };
                    let idx: usize = pid
                        .clone()
                        .try_into()
                        .map_err(|_| ZError(format!("bad process id {pid}")))?;
                    code.get(idx)
                        .cloned()
                        .map(Value::seq)
                        .ok_or_else(|| ZError(format!("no thread {idx}")))
                }
                Native::Override { fun, key, value } => {
                    if arg == **key {
                        Ok((**value).clone())
                    } else {
                        self.apply((**fun).clone(), arg)
                    }
                }
            },
            other => err(format!("cannot apply {other:?} to {arg:?}")),
        }
    }

    fn apply_defined(&mut self, name: &str, args: &[Value]) -> Result<Value> {
        if name == "less_eq" {
            if args.len() < 2 {
                return Ok(Value::Partial {
                    name: name.to_string(),
                    args: Rc::new(args.to_vec()),
                });
            }
            if args.len() > 2 {
                return err("less_eq expects two arguments");
            }
            return Ok(Value::Bool(as_int(&args[0])? <= as_int(&args[1])?));
        }
        let arity = self
            .funs
            .get(name)
            .map(|fun| {
                fun.equations
                    .iter()
                    .map(|(pats, _)| pats.len())
                    .max()
                    .unwrap_or(0)
            })
            .ok_or_else(|| ZError(format!("unknown function {name}")))?;
        if args.len() < arity {
            return Ok(Value::Partial {
                name: name.to_string(),
                args: Rc::new(args.to_vec()),
            });
        }
        if args.len() > arity {
            let mut value = self.apply_defined(name, &args[..arity])?;
            for extra in &args[arity..] {
                value = self.apply(value, extra.clone())?;
            }
            return Ok(value);
        }
        let equations = self.funs[name].equations.clone();
        for (pats, body) in equations {
            let mut local = HashMap::new();
            if match_all(&pats, args, &mut local)? {
                let mut env = self.globals.clone();
                env.extend(local);
                return self.eval(&body, &env);
            }
        }
        err(format!("no equation for {name}{args:?}"))
    }

    fn eval(&mut self, expr: &Expr, env: &Env) -> Result<Value> {
        match expr {
            Expr::Int(n) => Ok(Value::Int(n.clone())),
            Expr::Bool(b) => Ok(Value::Bool(*b)),
            Expr::None => Ok(Value::None),
            Expr::Unit => Ok(Value::Unit),
            Expr::Wild => err("wildcard in expression"),
            Expr::Name(name) => {
                let value = env
                    .get(name)
                    .cloned()
                    .ok_or_else(|| ZError(format!("unbound name {name}")))?;
                if let Value::Fun(fun) = &value {
                    let arity = if fun == "less_eq" {
                        2
                    } else {
                        self.funs
                            .get(fun)
                            .map(|found| {
                                found
                                    .equations
                                    .iter()
                                    .map(|(pats, _)| pats.len())
                                    .max()
                                    .unwrap_or(0)
                            })
                            .unwrap_or(0)
                    };
                    if arity == 0 {
                        return self.apply_defined(fun, &[]);
                    }
                }
                Ok(value)
            }
            Expr::Ctor(name, args) => {
                let mut values = Vec::new();
                for arg in args {
                    values.push(self.eval(arg, env)?);
                }
                Ok(Value::ctor(name.clone(), values))
            }
            Expr::Seq(items) => {
                let mut values = Vec::new();
                for item in items {
                    values.push(self.eval(item, env)?);
                }
                Ok(Value::seq(values))
            }
            Expr::Tuple(items) => {
                let mut values = Vec::new();
                for item in items {
                    values.push(self.eval(item, env)?);
                }
                Ok(Value::tuple(values))
            }
            Expr::Call(fun, args) => {
                let mut value = self.eval(fun, env)?;
                if args.is_empty() {
                    return Ok(value);
                }
                for arg in args {
                    let arg = self.eval(arg, env)?;
                    value = self.apply(value, arg)?;
                }
                Ok(value)
            }
            Expr::Apply(fun, arg) => {
                let fun = self.eval(fun, env)?;
                let arg = self.eval(arg, env)?;
                self.apply(fun, arg)
            }
            Expr::Lambda(binders, body) => Ok(Value::Closure {
                binders: Rc::new(binders.clone()),
                body: Rc::new((**body).clone()),
                env: Rc::new(env.clone()),
            }),
            Expr::Let(pat, rhs, body) => {
                let mut bound = HashMap::new();
                if !match_pat(pat, &self.eval(rhs, env)?, &mut bound)? {
                    return err("let pattern mismatch");
                }
                let mut local = env.clone();
                local.extend(bound);
                self.eval(body, &local)
            }
            Expr::Case(scrut, clauses) => {
                let value = self.eval(scrut, env)?;
                for (pat, body) in clauses {
                    let mut bound = HashMap::new();
                    if match_pat(pat, &value, &mut bound)? {
                        let mut local = env.clone();
                        local.extend(bound);
                        return self.eval(body, &local);
                    }
                }
                err(format!("case mismatch for {value:?}"))
            }
            Expr::If(cond, then, otherwise) => {
                if as_bool(&self.eval(cond, env)?)? {
                    self.eval(then, env)
                } else {
                    self.eval(otherwise, env)
                }
            }
            Expr::Not(inner) => Ok(Value::Bool(!as_bool(&self.eval(inner, env)?)?)),
            Expr::Neg(inner) => Ok(Value::Int(-as_int(&self.eval(inner, env)?)?)),
            Expr::Len(inner) => match self.eval(inner, env)? {
                Value::Seq(items) => Ok(Value::Int(BigInt::from(items.len()))),
                other => err(format!("# expects a sequence, got {other:?}")),
            },
            Expr::And(left, right) => Ok(Value::Bool(
                as_bool(&self.eval(left, env)?)? && as_bool(&self.eval(right, env)?)?,
            )),
            Expr::Or(left, right) => Ok(Value::Bool(
                as_bool(&self.eval(left, env)?)? || as_bool(&self.eval(right, env)?)?,
            )),
            Expr::Cmp(op, left, right) => {
                let left = self.eval(left, env)?;
                let right = self.eval(right, env)?;
                Ok(Value::Bool(match op {
                    CmpOp::Eq => left == right,
                    CmpOp::Lt => as_int(&left)? < as_int(&right)?,
                    CmpOp::Le => as_int(&left)? <= as_int(&right)?,
                }))
            }
            Expr::Add(op, left, right) => {
                let left = as_int(&self.eval(left, env)?)?;
                let right = as_int(&self.eval(right, env)?)?;
                Ok(Value::Int(match op {
                    AddOp::Add => left + right,
                    AddOp::Sub => left - right,
                }))
            }
            Expr::Concat(left, right) => {
                let Value::Seq(left) = self.eval(left, env)? else {
                    return err("concat expects sequences");
                };
                let Value::Seq(right) = self.eval(right, env)? else {
                    return err("concat expects sequences");
                };
                let mut items = (*left).clone();
                items.extend(right.iter().cloned());
                Ok(Value::seq(items))
            }
            Expr::Override(fun, key, value) => Ok(Value::Native(Rc::new(Native::Override {
                fun: Box::new(self.eval(fun, env)?),
                key: Box::new(self.eval(key, env)?),
                value: Box::new(self.eval(value, env)?),
            }))),
        }
    }
}

fn split_equations(body: &str) -> Vec<String> {
    let mut equations = Vec::new();
    let mut current: Vec<String> = Vec::new();
    for line in body.lines() {
        let stripped = line.trim();
        if stripped.is_empty() {
            continue;
        }
        let starts = stripped.starts_with('∀') || equation_starts_with_name(stripped);
        if starts && !current.is_empty() {
            equations.push(current.join("\n"));
            current = vec![stripped.to_string()];
        } else {
            current.push(stripped.to_string());
        }
    }
    if !current.is_empty() {
        equations.push(current.join("\n"));
    }
    equations
}

fn equation_starts_with_name(stripped: &str) -> bool {
    let mut chars = stripped.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    let rest: String = chars.collect();
    let ident_len = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .count();
    let after = rest[ident_len..].trim_start();
    after.starts_with('(') || after.starts_with('=')
}

fn lhs_patterns(name: &str, left: &Expr) -> Result<Vec<Pat>> {
    match left {
        Expr::Name(found) if found == name => Ok(Vec::new()),
        Expr::Call(fun, args) => match fun.as_ref() {
            Expr::Name(found) if found == name => args.iter().map(expr_to_pat).collect(),
            _ => err(format!("unsupported left side for {name}: {left:?}")),
        },
        _ => err(format!("unsupported left side for {name}: {left:?}")),
    }
}

fn expr_to_pat(expr: &Expr) -> Result<Pat> {
    Ok(match expr {
        Expr::Name(name) if name == "_" => Pat::Wild,
        Expr::Name(name) if name.chars().next().is_some_and(|c| c.is_uppercase()) => {
            Pat::Ctor(name.clone(), Vec::new())
        }
        Expr::Name(name) => Pat::Var(name.clone()),
        Expr::Wild => Pat::Wild,
        Expr::Int(n) => Pat::Int(n.clone()),
        Expr::Bool(b) => Pat::Bool(*b),
        Expr::None => Pat::None,
        Expr::Ctor(name, args) => Pat::Ctor(
            name.clone(),
            args.iter().map(expr_to_pat).collect::<Result<Vec<_>>>()?,
        ),
        Expr::Seq(items) => Pat::Seq(items.iter().map(expr_to_pat).collect::<Result<Vec<_>>>()?),
        Expr::Tuple(items) => {
            Pat::Tuple(items.iter().map(expr_to_pat).collect::<Result<Vec<_>>>()?)
        }
        Expr::Concat(left, right) => {
            Pat::Concat(Box::new(expr_to_pat(left)?), Box::new(expr_to_pat(right)?))
        }
        other => return err(format!("cannot turn expression into pattern: {other:?}")),
    })
}

fn apply_ctor(name: &str, args: &[Value], arg: Value) -> Result<Value> {
    if name == "Cons" && args.len() == 1 {
        let Value::Seq(rest) = arg else {
            return err(format!("Cons expects a sequence, got {arg:?}"));
        };
        let mut items = Vec::with_capacity(rest.len() + 1);
        items.push(args[0].clone());
        items.extend(rest.iter().cloned());
        return Ok(Value::seq(items));
    }
    if name == "Suc" && args.is_empty() {
        let n = as_int(&arg)?;
        return Ok(Value::Int(n + 1));
    }
    let mut next = args.to_vec();
    next.push(arg);
    Ok(Value::ctor(name, next))
}

fn match_all(pats: &[Pat], values: &[Value], env: &mut Env) -> Result<bool> {
    if pats.len() != values.len() {
        return Ok(false);
    }
    for (pat, value) in pats.iter().zip(values) {
        if !match_pat(pat, value, env)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn match_pat(pat: &Pat, value: &Value, env: &mut Env) -> Result<bool> {
    match pat {
        Pat::Wild => Ok(true),
        Pat::Var(name) => {
            if let Some(bound) = env.get(name) {
                Ok(bound == value)
            } else {
                env.insert(name.clone(), value.clone());
                Ok(true)
            }
        }
        Pat::Int(n) => Ok(value == &Value::Int(n.clone())),
        Pat::Bool(b) => Ok(value == &Value::Bool(*b)),
        Pat::None => Ok(value == &Value::None),
        Pat::Ctor(name, args) => {
            if name == "Suc" {
                if let Value::Int(n) = value {
                    if n > &BigInt::from(0) && args.len() == 1 {
                        return match_pat(&args[0], &Value::Int(n - 1), env);
                    }
                }
            }
            match value {
                Value::Ctor {
                    name: found,
                    args: values,
                } if found == name => match_all(args, values, env),
                _ => Ok(false),
            }
        }
        Pat::Seq(pats) => match value {
            Value::Seq(values) => match_all(pats, values, env),
            _ => Ok(false),
        },
        Pat::Tuple(pats) => match value {
            Value::Tuple(values) => match_all(pats, values, env),
            _ => Ok(false),
        },
        Pat::Concat(head, tail) => match value {
            Value::Seq(values) if !values.is_empty() => {
                Ok(match_pat(head, &Value::seq(vec![values[0].clone()]), env)?
                    && match_pat(tail, &Value::seq(values[1..].to_vec()), env)?)
            }
            _ => Ok(false),
        },
    }
}

fn as_bool(value: &Value) -> Result<bool> {
    match value {
        Value::Bool(b) => Ok(*b),
        other => err(format!("expected bool, got {other:?}")),
    }
}

fn as_int(value: &Value) -> Result<BigInt> {
    match value {
        Value::Int(n) => Ok(n.clone()),
        other => err(format!("expected integer, got {other:?}")),
    }
}

pub fn nat(n: usize) -> Value {
    Value::Int(BigInt::from(n))
}

pub fn int_value(n: i64) -> Value {
    Value::Int(BigInt::from(n))
}

pub fn as_usize(value: &Value) -> Result<usize> {
    match value {
        Value::Int(n) if n >= &BigInt::from(0) => n
            .try_into()
            .map_err(|_| ZError(format!("integer {n} does not fit in usize"))),
        other => err(format!("expected nat, got {other:?}")),
    }
}

pub fn default_zed_path() -> PathBuf {
    if let Ok(path) = std::env::var("OPDR_Z") {
        return PathBuf::from(path);
    }
    for candidate in ["docs/z/opdr.zed", "../docs/z/opdr.zed"] {
        let path = PathBuf::from(candidate);
        if path.exists() {
            return path;
        }
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("docs/z/opdr.zed")
}

pub fn load_machine() -> Result<ZMachine> {
    ZMachine::load(&default_zed_path())
}

#[allow(dead_code)]
pub struct SpecFun {
    pub name: String,
    pub equations: Vec<(Vec<Pat>, Expr)>,
}

#[allow(dead_code)]
pub fn parse_spec(text: &str) -> Result<Vec<SpecFun>> {
    let mut funs = Vec::new();
    let mut rest = text;
    let mut found = false;
    let machine = ZMachine {
        funs: HashMap::new(),
        globals: HashMap::new(),
    };
    while let Some(start) = rest.find('┌') {
        rest = &rest[start + '┌'.len_utf8()..];
        let Some(end) = rest.find('└') else {
            return err("unclosed operation box");
        };
        let block = &rest[..end];
        rest = &rest[end + '└'.len_utf8()..];
        found = true;
        let lines: Vec<&str> = block
            .lines()
            .map(str::trim_end)
            .filter(|line| !line.trim().is_empty())
            .collect();
        if lines.is_empty() {
            continue;
        }
        let name = lines[0].split(':').next().unwrap_or("").trim().to_string();
        let body = lines[1..].join("\n");
        let mut parsed = Vec::new();
        for eq in split_equations(&body) {
            parsed.push(machine.parse_equation(&name, &eq)?);
        }
        funs.push(SpecFun {
            name,
            equations: parsed,
        });
    }
    if !found {
        return err("no operation boxes found");
    }
    Ok(funs)
}
