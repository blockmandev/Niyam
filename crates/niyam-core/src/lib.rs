//! Static validation of the parsed subset, including contract types.
use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Op, Program, Span, Type};
use std::collections::{BTreeMap, BTreeSet};

/// Invariant: the program has passed static type/name checks and acyclic call checks.
/// This is NOT a mathematical safety certificate.
pub struct CheckedProgram(Program);
impl CheckedProgram {
    pub fn functions(&self) -> &[Function] {
        &self.0.functions
    }
}

type Env = BTreeMap<String, Type>;
type Signatures<'a> = BTreeMap<&'a str, &'a Function>;

fn error(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, span, message)
}
fn require(actual: Type, expected: Type, span: Span) -> Result<(), Diagnostic> {
    if actual == expected {
        Ok(())
    } else {
        Err(error(
            "E_TYPE",
            span,
            format!("expected {expected:?}, found {actual:?}"),
        ))
    }
}
fn infer(
    expr: &Expr,
    env: &Env,
    used: &mut BTreeSet<String>,
    signatures: &Signatures<'_>,
    calls: &mut BTreeSet<String>,
) -> Result<Type, Diagnostic> {
    match &expr.kind {
        ExprKind::Number(_) => Ok(Type::U64),
        ExprKind::Bool(_) => Ok(Type::Bool),
        ExprKind::Name(name) => env
            .get(name)
            .copied()
            .ok_or_else(|| error("E_NAME", expr.span, format!("unknown binding {name}"))),
        ExprKind::Not(inner) => {
            require(
                infer(inner, env, used, signatures, calls)?,
                Type::Bool,
                inner.span,
            )?;
            Ok(Type::Bool)
        }
        ExprKind::Binary(op, left, right) => {
            let a = infer(left, env, used, signatures, calls)?;
            let b = infer(right, env, used, signatures, calls)?;
            match op {
                Op::Eq | Op::Ne => {
                    require(b, a, right.span)?;
                    Ok(Type::Bool)
                }
                Op::And | Op::Or => {
                    require(a, Type::Bool, left.span)?;
                    require(b, Type::Bool, right.span)?;
                    Ok(Type::Bool)
                }
                Op::Lt | Op::Le | Op::Gt | Op::Ge => {
                    require(a, Type::U64, left.span)?;
                    require(b, Type::U64, right.span)?;
                    Ok(Type::Bool)
                }
                _ => {
                    require(a, Type::U64, left.span)?;
                    require(b, Type::U64, right.span)?;
                    Ok(Type::U64)
                }
            }
        }
        ExprKind::If(condition, yes, no) => {
            require(
                infer(condition, env, used, signatures, calls)?,
                Type::Bool,
                condition.span,
            )?;
            let a = block(yes, env, used, signatures, calls)?;
            let b = block(no, env, used, signatures, calls)?;
            require(b, a, no.result.span)?;
            Ok(a)
        }
        ExprKind::Call(name, args) => {
            let f = signatures
                .get(name.as_str())
                .ok_or_else(|| error("E_NAME", expr.span, format!("unknown function {name}")))?;
            if args.len() != f.params.len() {
                return Err(error("E_ARITY", expr.span, "wrong number of arguments"));
            }
            for (arg, (_, _, ty)) in args.iter().zip(&f.params) {
                require(infer(arg, env, used, signatures, calls)?, *ty, arg.span)?;
            }
            calls.insert(name.clone());
            Ok(f.result)
        }
    }
}
fn block(
    block: &Block,
    parent: &Env,
    used: &mut BTreeSet<String>,
    signatures: &Signatures<'_>,
    calls: &mut BTreeSet<String>,
) -> Result<Type, Diagnostic> {
    let mut env = parent.clone();
    for (name, span, expression) in &block.bindings {
        if !used.insert(name.clone()) {
            return Err(error(
                "E_DUPLICATE",
                *span,
                format!("duplicate binding {name}"),
            ));
        }
        let ty = infer(expression, &env, used, signatures, calls)?;
        env.insert(name.clone(), ty);
    }
    infer(&block.result, &env, used, signatures, calls)
}

// Contract syntax is deliberately effect-free and excludes user calls or local bindings.
fn contract(expr: &Expr, env: &Env) -> Result<(), Diagnostic> {
    fn allowed(e: &Expr) -> Result<(), Diagnostic> {
        match &e.kind {
            ExprKind::Call(_, _) => Err(error(
                "E_UNSUPPORTED",
                e.span,
                "calls in contracts are unsupported",
            )),
            ExprKind::Not(x) => allowed(x),
            ExprKind::Binary(_, a, b) => {
                allowed(a)?;
                allowed(b)
            }
            ExprKind::If(c, a, b) => {
                if !a.bindings.is_empty() || !b.bindings.is_empty() {
                    return Err(error(
                        "E_UNSUPPORTED",
                        e.span,
                        "contract-local bindings are unsupported",
                    ));
                }
                allowed(c)?;
                allowed(&a.result)?;
                allowed(&b.result)
            }
            _ => Ok(()),
        }
    }
    allowed(expr)?;
    require(
        infer(
            expr,
            env,
            &mut BTreeSet::new(),
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )?,
        Type::Bool,
        expr.span,
    )
}

fn visit(
    name: &str,
    edges: &BTreeMap<String, BTreeSet<String>>,
    signatures: &Signatures<'_>,
    active: &mut BTreeSet<String>,
    done: &mut BTreeSet<String>,
) -> Result<(), Diagnostic> {
    if done.contains(name) {
        return Ok(());
    }
    if !active.insert(name.to_owned()) {
        return Err(error(
            "E_RECURSION",
            signatures[name].span,
            format!("call cycle involving {name}"),
        ));
    }
    for callee in &edges[name] {
        visit(callee, edges, signatures, active, done)?;
    }
    active.remove(name);
    done.insert(name.to_owned());
    Ok(())
}

pub fn check(program: Program, executable: bool) -> Result<CheckedProgram, Diagnostic> {
    // Parsed programs are bounded by the lexer. Public callers must obtain ASTs from the parser.
    let mut signatures = BTreeMap::new();
    for f in &program.functions {
        if signatures.insert(f.name.as_str(), f).is_some() {
            return Err(error(
                "E_DUPLICATE",
                f.span,
                format!("duplicate function {}", f.name),
            ));
        }
    }
    if executable {
        let main = signatures
            .get("main")
            .ok_or_else(|| error("E_MAIN", Span { start: 0, end: 0 }, "missing main function"))?;
        if !main.params.is_empty() {
            return Err(error("E_MAIN", main.span, "main must take zero arguments"));
        }
    }
    let mut edges = BTreeMap::new();
    for f in &program.functions {
        let mut env = Env::new();
        let mut used = BTreeSet::new();
        let mut calls = BTreeSet::new();
        for (name, span, ty) in &f.params {
            if !used.insert(name.clone()) {
                return Err(error(
                    "E_DUPLICATE",
                    *span,
                    format!("duplicate parameter {name}"),
                ));
            }
            env.insert(name.clone(), *ty);
        }
        if let Some(pre) = &f.requires {
            contract(pre, &env)?;
        }
        if let Some(post) = &f.ensures {
            let mut post_env = env.clone();
            post_env.insert("result".into(), f.result);
            contract(post, &post_env)?;
        }
        require(
            block(&f.body, &env, &mut used, &signatures, &mut calls)?,
            f.result,
            f.body.result.span,
        )?;
        edges.insert(f.name.clone(), calls);
    }
    let mut active = BTreeSet::new();
    let mut done = BTreeSet::new();
    for f in &program.functions {
        visit(&f.name, &edges, &signatures, &mut active, &mut done)?;
    }
    Ok(CheckedProgram(program))
}
