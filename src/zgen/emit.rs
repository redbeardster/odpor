use crate::eval::{AddOp, CmpOp, Expr, Pat, SpecFun};
use num_bigint::BigInt;

pub fn emit(funs: &[SpecFun]) -> String {
    let mut out = String::new();
    out.push_str("// Generated from docs/z/opdr.zed. Do not edit by hand.\n");
    out.push_str("#![allow(unused_variables, unused_mut, unused_parens, non_snake_case, clippy::all)]\n");
    out.push_str("use super::runtime::*;\n");
    out.push_str("use num_bigint::BigInt;\n");
    out.push_str("use std::collections::HashMap;\n\n");
    out.push_str("type GResult = std::result::Result<Val, String>;\n\n");
    out.push_str("pub fn generated_funs() -> HashMap<String, fn(&mut Rt, &[Val]) -> GResult> {\n");
    out.push_str("    let mut funs = HashMap::new();\n");
    for fun in funs {
        let ident = rust_fn(&fun.name);
        out.push_str(&format!(
            "    funs.insert({:?}.into(), {} as fn(&mut Rt, &[Val]) -> GResult);\n",
            fun.name, ident
        ));
    }
    out.push_str("    funs\n}\n\n");
    out.push_str("pub fn generated_arities() -> HashMap<String, usize> {\n");
    out.push_str("    let mut arities = HashMap::new();\n");
    for fun in funs {
        let arity = fun
            .equations
            .iter()
            .map(|(pats, _)| pats.len())
            .max()
            .unwrap_or(0);
        out.push_str(&format!(
            "    arities.insert({:?}.into(), {arity});\n",
            fun.name
        ));
    }
    out.push_str("    arities\n}\n\n");
    for fun in funs {
        emit_fun(&mut out, fun);
    }
    out
}

fn emit_fun(out: &mut String, fun: &SpecFun) {
    let ident = rust_fn(&fun.name);
    let arity = fun
        .equations
        .iter()
        .map(|(pats, _)| pats.len())
        .max()
        .unwrap_or(0);
    out.push_str(&format!(
        "fn {ident}(rt: &mut Rt, args: &[Val]) -> GResult {{\n"
    ));
    out.push_str(&format!("    let arity = {arity};\n"));
    out.push_str("    if args.len() < arity {\n");
    out.push_str("        return GResult::Ok(Val::Partial { name: ");
    out.push_str(&format!("{:?}", fun.name));
    out.push_str(".into(), args: std::rc::Rc::new(args.to_vec()) });\n");
    out.push_str("    }\n");
    out.push_str("    if args.len() > arity {\n");
    out.push_str("        let mut value = ");
    out.push_str(&ident);
    out.push_str("(rt, &args[..arity])?;\n");
    out.push_str("        for extra in &args[arity..] {\n");
    out.push_str("            value = rt.apply(value, extra.clone())?;\n");
    out.push_str("        }\n");
    out.push_str("        return GResult::Ok(value);\n");
    out.push_str("    }\n");
    for (pats, body) in &fun.equations {
        out.push_str("    {\n");
        out.push_str("        let pats = ");
        out.push_str(&emit_pats(pats));
        out.push_str(";\n");
        out.push_str("        if let Some(env) = try_eq(rt, &pats, args)? {\n");
        out.push_str("            return ");
        out.push_str(&emit_expr(body));
        out.push_str(";\n");
        out.push_str("        }\n");
        out.push_str("    }\n");
    }
    out.push_str(&format!(
        "    Err(format!(\"no equation for {}{{:?}}\", args))\n",
        fun.name
    ));
    out.push_str("}\n\n");
}

fn emit_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => format!("GResult::Ok(Val::Int({}))", emit_bigint(n)),
        Expr::Bool(b) => format!("GResult::Ok(Val::Bool({b}))"),
        Expr::None => "GResult::Ok(Val::None)".into(),
        Expr::Unit => "GResult::Ok(Val::Unit)".into(),
        Expr::Wild => "Err(\"wildcard in expression\".into())".into(),
        Expr::Name(name) => format!("rt.lookup(&env, {name:?})"),
        Expr::Ctor(name, args) => {
            let mut s = String::from("{\n            let mut values = Vec::new();\n");
            for arg in args {
                s.push_str("            values.push(");
                s.push_str(&emit_expr(arg));
                s.push_str("?);\n");
            }
            s.push_str(&format!(
                "            GResult::Ok(Val::ctor({name:?}, values))\n        }}"
            ));
            s
        }
        Expr::Seq(items) => {
            let mut s = String::from("{\n            let mut values = Vec::new();\n");
            for item in items {
                s.push_str("            values.push(");
                s.push_str(&emit_expr(item));
                s.push_str("?);\n");
            }
            s.push_str("            GResult::Ok(Val::seq(values))\n        }");
            s
        }
        Expr::Tuple(items) => {
            let mut s = String::from("{\n            let mut values = Vec::new();\n");
            for item in items {
                s.push_str("            values.push(");
                s.push_str(&emit_expr(item));
                s.push_str("?);\n");
            }
            s.push_str("            GResult::Ok(Val::tuple(values))\n        }");
            s
        }
        Expr::Call(fun, args) => {
            let mut s = String::from("{\n            let mut value = ");
            s.push_str(&emit_expr(fun));
            s.push_str("?;\n");
            s.push_str("            if ");
            s.push_str(&args.is_empty().to_string());
            s.push_str(" {\n                GResult::Ok(value)\n            } else {\n");
            for arg in args {
                s.push_str("                let arg = ");
                s.push_str(&emit_expr(arg));
                s.push_str("?;\n");
                s.push_str("                value = rt.apply(value, arg)?;\n");
            }
            s.push_str("                GResult::Ok(value)\n            }\n        }");
            s
        }
        Expr::Apply(fun, arg) => format!(
            "{{\n            let fun = {}?;\n            let arg = {}?;\n            rt.apply(fun, arg)\n        }}",
            emit_expr(fun),
            emit_expr(arg)
        ),
        Expr::Lambda(binders, body) => {
            let binders_src = binders
                .iter()
                .map(|b| format!("{b:?}.to_string()"))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "GResult::Ok(Val::Closure {{\n            binders: std::rc::Rc::new(vec![{binders_src}]),\n            body: std::rc::Rc::new(|rt: &mut Rt, env: &Env| -> GResult {{\n                {}\n            }}),\n            env: std::rc::Rc::new(env.clone()),\n        }})",
                emit_expr(body)
            )
        }
        Expr::Let(pat, rhs, body) => format!(
            "{{\n            let rhs = {}?;\n            let env = bind_let(&env, &{}, &rhs)?;\n            {}\n        }}",
            emit_expr(rhs),
            emit_pat(pat),
            emit_expr(body)
        ),
        Expr::Case(scrut, clauses) => {
            let mut s = String::from("{\n            let value = ");
            s.push_str(&emit_expr(scrut));
            s.push_str("?;\n");
            for (i, (pat, body)) in clauses.iter().enumerate() {
                if i == 0 {
                    s.push_str("            if let Some(env) = bind_case(&env, &");
                } else {
                    s.push_str("            } else if let Some(env) = bind_case(&env, &");
                }
                s.push_str(&emit_pat(pat));
                s.push_str(", &value)? {\n                ");
                s.push_str(&emit_expr(body));
                s.push('\n');
            }
            if !clauses.is_empty() {
                s.push_str("            } else {\n");
                s.push_str("                Err(format!(\"case mismatch for {:?}\", value))\n");
                s.push_str("            }\n        }");
                return s;
            }
            s.push_str("            Err(format!(\"case mismatch for {:?}\", value))\n        }");
            s
        }
        Expr::If(cond, then, otherwise) => format!(
            "if as_bool(&{}?)? {{ {} }} else {{ {} }}",
            emit_expr(cond),
            emit_expr(then),
            emit_expr(otherwise)
        ),
        Expr::Not(inner) => format!("GResult::Ok(Val::Bool(!as_bool(&{}?)?))", emit_expr(inner)),
        Expr::Neg(inner) => format!("GResult::Ok(Val::Int(-as_int(&{}?)?))", emit_expr(inner)),
        Expr::Len(inner) => format!(
            "match {}? {{\n            Val::Seq(items) => GResult::Ok(Val::Int(BigInt::from(items.len()))),\n            other => Err(format!(\"# expects a sequence, got {{other:?}}\")),\n        }}",
            emit_expr(inner)
        ),
        Expr::And(left, right) => format!(
            "GResult::Ok(Val::Bool(as_bool(&{}?)? && as_bool(&{}?)?))",
            emit_expr(left),
            emit_expr(right)
        ),
        Expr::Or(left, right) => format!(
            "GResult::Ok(Val::Bool(as_bool(&{}?)? || as_bool(&{}?)?))",
            emit_expr(left),
            emit_expr(right)
        ),
        Expr::Cmp(op, left, right) => {
            let op_src = match op {
                CmpOp::Eq => "left == right",
                CmpOp::Lt => "as_int(&left)? < as_int(&right)?",
                CmpOp::Le => "as_int(&left)? <= as_int(&right)?",
            };
            format!(
                "{{\n            let left = {}?;\n            let right = {}?;\n            GResult::Ok(Val::Bool({op_src}))\n        }}",
                emit_expr(left),
                emit_expr(right)
            )
        }
        Expr::Add(op, left, right) => {
            let op_src = match op {
                AddOp::Add => "left + right",
                AddOp::Sub => "left - right",
            };
            format!(
                "{{\n            let left = as_int(&{}?)?;\n            let right = as_int(&{}?)?;\n            GResult::Ok(Val::Int({op_src}))\n        }}",
                emit_expr(left),
                emit_expr(right)
            )
        }
        Expr::Concat(left, right) => format!(
            "{{\n            let Val::Seq(left) = {}? else {{ return Err(\"concat expects sequences\".into()); }};\n            let Val::Seq(right) = {}? else {{ return Err(\"concat expects sequences\".into()); }};\n            let mut items = (*left).clone();\n            items.extend(right.iter().cloned());\n            GResult::Ok(Val::seq(items))\n        }}",
            emit_expr(left),
            emit_expr(right)
        ),
        Expr::Override(fun, key, value) => format!(
            "GResult::Ok(Val::Native(std::rc::Rc::new(Native::Override {{\n            fun: Box::new({}?),\n            key: Box::new({}?),\n            value: Box::new({}?),\n        }})))",
            emit_expr(fun),
            emit_expr(key),
            emit_expr(value)
        ),
    }
}

fn emit_pats(pats: &[Pat]) -> String {
    let inner = pats.iter().map(emit_pat).collect::<Vec<_>>().join(", ");
    format!("vec![{inner}]")
}

fn emit_pat(pat: &Pat) -> String {
    match pat {
        Pat::Wild => "Pat::Wild".into(),
        Pat::Var(name) => format!("Pat::Var({name:?}.into())"),
        Pat::Int(n) => format!("Pat::Int({})", emit_bigint(n)),
        Pat::Bool(b) => format!("Pat::Bool({b})"),
        Pat::None => "Pat::None".into(),
        Pat::Ctor(name, args) => {
            let inner = args.iter().map(emit_pat).collect::<Vec<_>>().join(", ");
            format!("Pat::Ctor({name:?}.into(), vec![{inner}])")
        }
        Pat::Seq(items) => {
            let inner = items.iter().map(emit_pat).collect::<Vec<_>>().join(", ");
            format!("Pat::Seq(vec![{inner}])")
        }
        Pat::Tuple(items) => {
            let inner = items.iter().map(emit_pat).collect::<Vec<_>>().join(", ");
            format!("Pat::Tuple(vec![{inner}])")
        }
        Pat::Concat(left, right) => format!(
            "Pat::Concat(Box::new({}), Box::new({}))",
            emit_pat(left),
            emit_pat(right)
        ),
    }
}

fn emit_bigint(n: &BigInt) -> String {
    format!("BigInt::from({n})")
}

fn rust_fn(name: &str) -> String {
    format!("z_{name}")
}
