use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;

use num_bigint::BigInt;

pub type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug)]
pub enum Pat {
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
pub enum Val {
    Int(BigInt),
    Bool(bool),
    None,
    Unit,
    Ctor { name: String, args: Rc<Vec<Val>> },
    Seq(Rc<Vec<Val>>),
    Tuple(Rc<Vec<Val>>),
    Fun(String),
    Partial { name: String, args: Rc<Vec<Val>> },
    Closure {
        binders: Rc<Vec<String>>,
        body: Rc<dyn Fn(&mut Rt, &Env) -> Result<Val>>,
        env: Rc<Env>,
    },
    Native(Rc<Native>),
}

impl Val {
    pub fn seq(items: Vec<Val>) -> Self {
        Val::Seq(Rc::new(items))
    }

    pub fn tuple(items: Vec<Val>) -> Self {
        Val::Tuple(Rc::new(items))
    }

    pub fn ctor(name: impl Into<String>, args: Vec<Val>) -> Self {
        Val::Ctor {
            name: name.into(),
            args: Rc::new(args),
        }
    }
}

impl PartialEq for Val {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Val::Int(a), Val::Int(b)) => a == b,
            (Val::Bool(a), Val::Bool(b)) => a == b,
            (Val::None, Val::None) | (Val::Unit, Val::Unit) => true,
            (Val::Ctor { name: n1, args: a1 }, Val::Ctor { name: n2, args: a2 }) => {
                n1 == n2 && a1 == a2
            }
            (Val::Seq(a), Val::Seq(b)) => a == b,
            (Val::Tuple(a), Val::Tuple(b)) => a == b,
            (Val::Fun(a), Val::Fun(b)) => a == b,
            (Val::Partial { name: n1, args: a1 }, Val::Partial { name: n2, args: a2 }) => {
                n1 == n2 && a1 == a2
            }
            _ => false,
        }
    }
}

impl fmt::Debug for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Val::Int(n) => write!(f, "{n}"),
            Val::Bool(b) => write!(f, "{b}"),
            Val::None => write!(f, "none"),
            Val::Unit => write!(f, "()"),
            Val::Ctor { name, args } => {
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
            Val::Seq(items) => {
                write!(f, "⟨")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{item:?}")?;
                }
                write!(f, "⟩")
            }
            Val::Tuple(items) => {
                write!(f, "(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{item:?}")?;
                }
                write!(f, ")")
            }
            Val::Fun(name) => write!(f, "<fun {name}>"),
            Val::Partial { name, args } => write!(f, "<partial {name}/{args:?}>"),
            Val::Closure { .. } => write!(f, "<closure>"),
            Val::Native(_) => write!(f, "<native>"),
        }
    }
}

#[derive(Clone)]
pub enum Native {
    ProgramCode(Arc<Vec<Vec<Val>>>),
    Override {
        fun: Box<Val>,
        key: Box<Val>,
        value: Box<Val>,
    },
}

pub type Env = HashMap<String, Val>;

pub struct Rt {
    pub funs: HashMap<String, fn(&mut Rt, &[Val]) -> Result<Val>>,
    pub arities: HashMap<String, usize>,
    pub globals: Env,
}

impl Rt {
    pub fn new(
        funs: HashMap<String, fn(&mut Rt, &[Val]) -> Result<Val>>,
        arities: HashMap<String, usize>,
    ) -> Self {
        let mut globals = Env::new();
        for name in funs.keys() {
            globals.insert(name.clone(), Val::Fun(name.clone()));
        }
        globals.insert("less_eq".into(), Val::Fun("less_eq".into()));
        Self {
            funs,
            arities,
            globals,
        }
    }

    pub fn call(&mut self, name: &str, args: &[Val]) -> Result<Val> {
        let mut value = self
            .globals
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unknown function {name}"))?;
        if args.is_empty() {
            if let Val::Fun(fun) = &value {
                return self.apply_defined(fun, &[]);
            }
        }
        for arg in args {
            value = self.apply(value, arg.clone())?;
        }
        Ok(value)
    }

    pub fn apply(&mut self, fun: Val, arg: Val) -> Result<Val> {
        match fun {
            Val::Fun(name) => self.apply_defined(&name, &[arg]),
            Val::Partial { name, args } => {
                let mut args = (*args).clone();
                args.push(arg);
                self.apply_defined(&name, &args)
            }
            Val::Closure { binders, body, env } => {
                let mut env = (*env).clone();
                env.insert(binders[0].clone(), arg);
                if binders.len() == 1 {
                    body(self, &env)
                } else {
                    Ok(Val::Closure {
                        binders: Rc::new(binders[1..].to_vec()),
                        body,
                        env: Rc::new(env),
                    })
                }
            }
            Val::Ctor { name, args } => apply_ctor(&name, &args, arg),
            Val::Native(native) => match native.as_ref() {
                Native::ProgramCode(code) => {
                    let Val::Int(pid) = arg else {
                        return Err(format!("program code expects a process id, got {arg:?}"));
                    };
                    let idx: usize = pid
                        .clone()
                        .try_into()
                        .map_err(|_| format!("bad process id {pid}"))?;
                    code.get(idx)
                        .cloned()
                        .map(Val::seq)
                        .ok_or_else(|| format!("no thread {idx}"))
                }
                Native::Override { fun, key, value } => {
                    if arg == **key {
                        Ok((**value).clone())
                    } else {
                        self.apply((**fun).clone(), arg)
                    }
                }
            },
            other => Err(format!("cannot apply {other:?} to {arg:?}")),
        }
    }

    fn apply_defined(&mut self, name: &str, args: &[Val]) -> Result<Val> {
        if name == "less_eq" {
            if args.len() < 2 {
                return Ok(Val::Partial {
                    name: name.to_string(),
                    args: Rc::new(args.to_vec()),
                });
            }
            if args.len() > 2 {
                return Err("less_eq expects two arguments".into());
            }
            return Ok(Val::Bool(as_int(&args[0])? <= as_int(&args[1])?));
        }
        let fun = *self
            .funs
            .get(name)
            .ok_or_else(|| format!("unknown function {name}"))?;
        fun(self, args)
    }

    pub fn lookup(&mut self, env: &Env, name: &str) -> Result<Val> {
        let value = env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound name {name}"))?;
        if let Val::Fun(fun) = &value {
            if fun == "less_eq" {
                return Ok(value);
            }
            if self.arities.get(fun).copied().unwrap_or(1) == 0 {
                return self.apply_defined(fun, &[]);
            }
        }
        Ok(value)
    }
}

pub fn apply_ctor(name: &str, args: &[Val], arg: Val) -> Result<Val> {
    if name == "Cons" && args.len() == 1 {
        let Val::Seq(rest) = arg else {
            return Err(format!("Cons expects a sequence, got {arg:?}"));
        };
        let mut items = Vec::with_capacity(rest.len() + 1);
        items.push(args[0].clone());
        items.extend(rest.iter().cloned());
        return Ok(Val::seq(items));
    }
    if name == "Suc" && args.is_empty() {
        return Ok(Val::Int(as_int(&arg)? + 1));
    }
    let mut next = args.to_vec();
    next.push(arg);
    Ok(Val::ctor(name, next))
}

pub fn match_all(pats: &[Pat], values: &[Val], env: &mut Env) -> Result<bool> {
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

pub fn match_pat(pat: &Pat, value: &Val, env: &mut Env) -> Result<bool> {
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
        Pat::Int(n) => Ok(value == &Val::Int(n.clone())),
        Pat::Bool(b) => Ok(value == &Val::Bool(*b)),
        Pat::None => Ok(value == &Val::None),
        Pat::Ctor(name, args) => {
            if name == "Suc" {
                if let Val::Int(n) = value {
                    if n > &BigInt::from(0) && args.len() == 1 {
                        return match_pat(&args[0], &Val::Int(n - 1), env);
                    }
                }
            }
            match value {
                Val::Ctor {
                    name: found,
                    args: values,
                } if found == name => match_all(args, values, env),
                _ => Ok(false),
            }
        }
        Pat::Seq(pats) => match value {
            Val::Seq(values) => match_all(pats, values, env),
            _ => Ok(false),
        },
        Pat::Tuple(pats) => match value {
            Val::Tuple(values) => match_all(pats, values, env),
            _ => Ok(false),
        },
        Pat::Concat(head, tail) => match value {
            Val::Seq(values) if !values.is_empty() => Ok(
                match_pat(head, &Val::seq(vec![values[0].clone()]), env)?
                    && match_pat(tail, &Val::seq(values[1..].to_vec()), env)?,
            ),
            _ => Ok(false),
        },
    }
}

pub fn as_bool(value: &Val) -> Result<bool> {
    match value {
        Val::Bool(b) => Ok(*b),
        other => Err(format!("expected bool, got {other:?}")),
    }
}

pub fn as_int(value: &Val) -> Result<BigInt> {
    match value {
        Val::Int(n) => Ok(n.clone()),
        other => Err(format!("expected integer, got {other:?}")),
    }
}

pub fn as_usize(value: &Val) -> Result<usize> {
    match value {
        Val::Int(n) if n >= &BigInt::from(0) => n
            .try_into()
            .map_err(|_| format!("integer {n} does not fit in usize")),
        other => Err(format!("expected nat, got {other:?}")),
    }
}

pub fn nat(n: usize) -> Val {
    Val::Int(BigInt::from(n))
}

pub fn int_value(n: i64) -> Val {
    Val::Int(BigInt::from(n))
}

pub fn try_eq(rt: &mut Rt, pats: &[Pat], args: &[Val]) -> Result<Option<Env>> {
    let mut local = Env::new();
    if match_all(pats, args, &mut local)? {
        let mut env = rt.globals.clone();
        env.extend(local);
        Ok(Some(env))
    } else {
        Ok(None)
    }
}

pub fn bind_let(env: &Env, pat: &Pat, value: &Val) -> Result<Env> {
    let mut bound = Env::new();
    if !match_pat(pat, value, &mut bound)? {
        return Err("let pattern mismatch".into());
    }
    let mut local = env.clone();
    local.extend(bound);
    Ok(local)
}

pub fn bind_case(env: &Env, pat: &Pat, value: &Val) -> Result<Option<Env>> {
    let mut bound = Env::new();
    if match_pat(pat, value, &mut bound)? {
        let mut local = env.clone();
        local.extend(bound);
        Ok(Some(local))
    } else {
        Ok(None)
    }
}
