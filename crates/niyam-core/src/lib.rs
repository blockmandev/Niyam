//! Static validation, canonical typed IR lowering, independent IR validation,
//! and deterministic artifact hashing for Niyam v0.1.
pub mod ir;
pub mod sha256;

pub use ir::{
    CORE_MODEL_VERSION, FuncId, IR_FORMAT_VERSION, IrExpr, IrExprKind, IrFunction, IrProgram,
    IrSpecExpr, IrSpecExprKind, binary_result_type, check_contract_expr, is_canonical_nat,
    validate_ir,
};
pub use sha256::{Sha256, sha256_hex};

use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Program, Span, Type};
use std::collections::{BTreeMap, BTreeSet};

/// Statically validated program paired with its canonical topologically ordered typed IR.
///
/// Invariant: the program has passed static name/type checks, acyclic call checks,
/// and independent canonical typed IR validation (`validate_ir`). This is NOT a
/// mathematical safety certificate.
///
/// Topic: static validation and typed IR
#[derive(Debug)]
pub struct CheckedProgram {
    program: Program,
    ir: IrProgram,
}
impl CheckedProgram {
    /// Return the parsed source functions retained for AST consumers.
    ///
    /// Topic: static validation and typed IR
    pub fn functions(&self) -> &[Function] {
        &self.program.functions
    }

    /// Return the independently validated canonical typed IR for this program.
    ///
    /// Topic: canonical typed IR
    pub fn ir(&self) -> &IrProgram {
        &self.ir
    }
}

/// Lexical variable-name-to-type map used during static type checking.
///
/// Topic: static validation and typed IR
type Env = BTreeMap<String, Type>;
/// Top-level function signature lookup table keyed by function name.
///
/// Topic: static validation and typed IR
type Signatures<'a> = BTreeMap<&'a str, &'a Function>;

/// Construct a span-annotated diagnostic; called by static validation helpers.
///
/// Topic: static validation and typed IR
fn error(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, span, message)
}

/// Verify that `actual` equals `expected` or emit `E_TYPE` at `span`.
///
/// Topic: static validation and typed IR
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

/// Shared mutable typing state threaded through expression and block type-checking;
/// constructed by `infer` for its helper functions.
///
/// Topic: static validation and typed IR
struct InferCtx<'a, 'b> {
    env: &'a Env,
    used: &'a mut BTreeSet<String>,
    signatures: &'a Signatures<'b>,
    calls: &'a mut BTreeSet<String>,
    in_contract: bool,
}

/// Validate a contract-only decimal natural literal and return `Type::U64`; called by `infer`.
///
/// Topic: static validation and typed IR
fn infer_big_number(digits: &str, span: Span, in_contract: bool) -> Result<Type, Diagnostic> {
    if !in_contract {
        return Err(error("E_LITERAL", span, "integer literal exceeds U64"));
    }
    if !is_canonical_nat(digits) {
        return Err(error("E_LITERAL", span, "invalid contract natural literal"));
    }
    Ok(Type::U64)
}

/// Infer the result type of a binary operation; called by `infer`.
///
/// Topic: static validation and typed IR
fn infer_binary(
    op: niyam_syntax::Op,
    left: &Expr,
    right: &Expr,
    ctx: &mut InferCtx<'_, '_>,
) -> Result<Type, Diagnostic> {
    let a = infer(
        left,
        ctx.env,
        ctx.used,
        ctx.signatures,
        ctx.calls,
        ctx.in_contract,
    )?;
    let b = infer(
        right,
        ctx.env,
        ctx.used,
        ctx.signatures,
        ctx.calls,
        ctx.in_contract,
    )?;
    binary_result_type(op, a, b).ok_or_else(|| {
        error(
            "E_TYPE",
            right.span,
            format!("invalid operand types ({a:?}, {b:?}) for operator {op:?}"),
        )
    })
}

/// Type-check an `if`/`else` expression and ensure both branches agree; called by `infer`.
///
/// Topic: static validation and typed IR
fn infer_if(
    condition: &Expr,
    yes: &Block,
    no: &Block,
    ctx: &mut InferCtx<'_, '_>,
) -> Result<Type, Diagnostic> {
    require(
        infer(
            condition,
            ctx.env,
            ctx.used,
            ctx.signatures,
            ctx.calls,
            ctx.in_contract,
        )?,
        Type::Bool,
        condition.span,
    )?;
    let a = block(
        yes,
        ctx.env,
        ctx.used,
        ctx.signatures,
        ctx.calls,
        ctx.in_contract,
    )?;
    let b = block(
        no,
        ctx.env,
        ctx.used,
        ctx.signatures,
        ctx.calls,
        ctx.in_contract,
    )?;
    require(b, a, no.result.span)?;
    Ok(a)
}

/// Type-check a function call expression and record its call-graph edge; called by `infer`.
///
/// Topic: static validation and typed IR
fn infer_call(
    name: &str,
    args: &[Expr],
    span: Span,
    ctx: &mut InferCtx<'_, '_>,
) -> Result<Type, Diagnostic> {
    if ctx.in_contract {
        return Err(error(
            "E_UNSUPPORTED",
            span,
            "calls in contracts are unsupported",
        ));
    }
    let f = ctx
        .signatures
        .get(name)
        .ok_or_else(|| error("E_NAME", span, format!("unknown function {name}")))?;
    if args.len() != f.params.len() {
        return Err(error("E_ARITY", span, "wrong number of arguments"));
    }
    for (arg, (_, _, ty)) in args.iter().zip(&f.params) {
        require(
            infer(arg, ctx.env, ctx.used, ctx.signatures, ctx.calls, false)?,
            *ty,
            arg.span,
        )?;
    }
    ctx.calls.insert(name.to_owned());
    Ok(f.result)
}

/// Infer the type of an expression in either executable mode (`in_contract == false`)
/// or mathematical contract mode (`in_contract == true`); called by `block` and `contract`.
///
/// Topic: static validation and typed IR
fn infer(
    expr: &Expr,
    env: &Env,
    used: &mut BTreeSet<String>,
    signatures: &Signatures<'_>,
    calls: &mut BTreeSet<String>,
    in_contract: bool,
) -> Result<Type, Diagnostic> {
    let mut ctx = InferCtx {
        env,
        used,
        signatures,
        calls,
        in_contract,
    };
    match &expr.kind {
        ExprKind::Number(_) => Ok(Type::U64),
        ExprKind::BigNumber(digits) => infer_big_number(digits, expr.span, ctx.in_contract),
        ExprKind::Bool(_) => Ok(Type::Bool),
        ExprKind::Name(name) => ctx
            .env
            .get(name)
            .copied()
            .ok_or_else(|| error("E_NAME", expr.span, format!("unknown binding {name}"))),
        ExprKind::Not(inner) => {
            require(
                infer(
                    inner,
                    ctx.env,
                    ctx.used,
                    ctx.signatures,
                    ctx.calls,
                    ctx.in_contract,
                )?,
                Type::Bool,
                inner.span,
            )?;
            Ok(Type::Bool)
        }
        ExprKind::Binary(op, left, right) => infer_binary(*op, left, right, &mut ctx),
        ExprKind::If(condition, yes, no) => infer_if(condition, yes, no, &mut ctx),
        ExprKind::Call(name, args) => infer_call(name, args, expr.span, &mut ctx),
    }
}

/// Type-check a block's immutable bindings (forbidding shadowing/duplicates)
/// and infer the block's result type; called by `infer` and `check`.
///
/// Topic: static validation and typed IR
fn block(
    block: &Block,
    parent: &Env,
    used: &mut BTreeSet<String>,
    signatures: &Signatures<'_>,
    calls: &mut BTreeSet<String>,
    in_contract: bool,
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
        let ty = infer(expression, &env, used, signatures, calls, in_contract)?;
        env.insert(name.clone(), ty);
    }
    infer(&block.result, &env, used, signatures, calls, in_contract)
}

/// Validate that a contract expression is pure, excludes calls and local bindings,
/// allows unbounded natural literals, and has Boolean type; called by `check`.
///
/// Topic: static validation and typed IR
fn contract(expr: &Expr, env: &Env) -> Result<(), Diagnostic> {
    /// Reject calls and local `let` bindings inside contract expressions; called by `contract`.
    ///
    /// Topic: static validation and typed IR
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
            true,
        )?,
        Type::Bool,
        expr.span,
    )
}

/// Depth-first call-graph traversal rejecting direct or mutual recursion with `E_RECURSION`;
/// called by `check`.
///
/// Topic: static validation and typed IR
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

/// Statically validate a parsed Niyam v0.1 program and lower it into a validated
/// canonical typed IR module (`CheckedProgram`).
///
/// Topic: static validation and typed IR
pub fn check(program: Program, executable: bool) -> Result<CheckedProgram, Diagnostic> {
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
            block(&f.body, &env, &mut used, &signatures, &mut calls, false)?,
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
    let ir = ir::lower_program_to_ir(&program, &edges, executable)?;
    Ok(CheckedProgram { program, ir })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify contract validation rejects user calls, local bindings, `result` in `requires`,
    /// and non-Boolean contracts while admitting unbounded contract literals.
    ///
    /// Topic: tests
    #[test]
    fn static_contract_admission_and_rejection() {
        let ok = "fn f(x: U64) -> U64 requires x < 18446744073709551616 ensures result == x + 1 { x + 1 }";
        let checked = check(niyam_syntax::parse(ok).unwrap(), false).unwrap();
        assert_eq!(checked.ir().functions.len(), 1);
        assert!(checked.ir().main.is_none());

        for (src, code) in [
            ("fn f(x: U64) -> U64 requires result == x { x }", "E_NAME"),
            (
                "fn g(x: U64) -> U64 { x } fn f(x: U64) -> U64 requires g(x) == x { x }",
                "E_UNSUPPORTED",
            ),
            (
                "fn f(x: U64) -> U64 requires if true { let y = 1; y == 1 } else { true } { x }",
                "E_UNSUPPORTED",
            ),
            ("fn f(x: U64) -> U64 requires x + 1 { x }", "E_TYPE"),
            ("fn f(x: U64) -> U64 ensures x + 1 { x }", "E_TYPE"),
        ] {
            let err = check(niyam_syntax::parse(src).unwrap(), false).unwrap_err();
            assert_eq!(err.code, code, "source: {src}");
        }
        let main_err = check(
            niyam_syntax::parse("fn main(x: U64) -> U64 { x }").unwrap(),
            true,
        )
        .unwrap_err();
        assert_eq!(main_err.code, "E_MAIN");
    }
}
