//! Checked reference evaluation. A successful concrete execution is not a proof.
use niyam_core::CheckedProgram;
use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Op, Span};
use std::{collections::BTreeMap, fmt};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    U64(u64),
    Bool(bool),
}
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::U64(n) => write!(f, "{n}"),
            Self::Bool(b) => write!(f, "{b}"),
        }
    }
}
type Env = BTreeMap<String, Value>;

struct Eval<'a> {
    functions: &'a [Function],
    remaining: u64,
}
const MAX_STEPS: u64 = 100_000;
const MAX_DEPTH: usize = 128;
impl Eval<'_> {
    fn tick(&mut self, span: Span, depth: usize) -> Result<(), Diagnostic> {
        if self.remaining == 0 || depth > MAX_DEPTH {
            return Err(Diagnostic::new("E_LIMIT", span, "evaluator resource limit"));
        }
        self.remaining -= 1;
        Ok(())
    }
    fn call(
        &mut self,
        name: &str,
        args: Vec<Value>,
        span: Span,
        depth: usize,
    ) -> Result<Value, Diagnostic> {
        self.tick(span, depth)?;
        let f = self
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| Diagnostic::new("E_NAME", span, "unknown function"))?;
        if args.len() != f.params.len() {
            return Err(Diagnostic::new(
                "E_ARITY",
                span,
                "wrong number of arguments",
            ));
        }
        let env = f
            .params
            .iter()
            .map(|(p, _, _)| p.clone())
            .zip(args)
            .collect();
        self.block(&f.body, &env, depth + 1)
    }
    fn block(&mut self, block: &Block, parent: &Env, depth: usize) -> Result<Value, Diagnostic> {
        self.tick(block.result.span, depth)?;
        let mut env = parent.clone();
        for (name, _, expr) in &block.bindings {
            let value = self.expr(expr, &env, depth + 1)?;
            env.insert(name.clone(), value);
        }
        self.expr(&block.result, &env, depth + 1)
    }
    fn expr(&mut self, expr: &Expr, env: &Env, depth: usize) -> Result<Value, Diagnostic> {
        self.tick(expr.span, depth)?;
        let d = depth + 1;
        match &expr.kind {
            ExprKind::Number(n) => Ok(Value::U64(*n)),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Name(name) => env
                .get(name)
                .copied()
                .ok_or_else(|| Diagnostic::new("E_NAME", expr.span, "unknown binding")),
            ExprKind::Not(inner) => match self.expr(inner, env, d)? {
                Value::Bool(b) => Ok(Value::Bool(!b)),
                _ => Err(Diagnostic::new("E_TYPE", expr.span, "not requires Bool")),
            },
            ExprKind::If(cond, yes, no) => match self.expr(cond, env, d)? {
                Value::Bool(true) => self.block(yes, env, d),
                Value::Bool(false) => self.block(no, env, d),
                _ => Err(Diagnostic::new("E_TYPE", expr.span, "if requires Bool")),
            },
            ExprKind::Call(name, args) => {
                let mut values = Vec::with_capacity(args.len());
                for arg in args {
                    values.push(self.expr(arg, env, d)?);
                }
                self.call(name, values, expr.span, d)
            }
            ExprKind::Binary(op, left, right) => {
                let a = self.expr(left, env, d)?;
                if (*op == Op::And && a == Value::Bool(false))
                    || (*op == Op::Or && a == Value::Bool(true))
                {
                    return Ok(a);
                }
                let b = self.expr(right, env, d)?;
                binary(*op, a, b, expr.span)
            }
        }
    }
}
fn binary(op: Op, a: Value, b: Value, span: Span) -> Result<Value, Diagnostic> {
    use Value::{Bool, U64};
    let arithmetic_error = || Diagnostic::new("E_ARITH", span, "arithmetic overflow or underflow");
    let zero_error = || Diagnostic::new("E_DIV_ZERO", span, "division or remainder by zero");
    match (op, a, b) {
        (Op::Add, U64(a), U64(b)) => a.checked_add(b).map(U64).ok_or_else(arithmetic_error),
        (Op::Sub, U64(a), U64(b)) => a.checked_sub(b).map(U64).ok_or_else(arithmetic_error),
        (Op::Mul, U64(a), U64(b)) => a.checked_mul(b).map(U64).ok_or_else(arithmetic_error),
        (Op::Div, U64(a), U64(b)) => a.checked_div(b).map(U64).ok_or_else(zero_error),
        (Op::Rem, U64(a), U64(b)) => a.checked_rem(b).map(U64).ok_or_else(zero_error),
        (Op::Lt, U64(a), U64(b)) => Ok(Bool(a < b)),
        (Op::Le, U64(a), U64(b)) => Ok(Bool(a <= b)),
        (Op::Gt, U64(a), U64(b)) => Ok(Bool(a > b)),
        (Op::Ge, U64(a), U64(b)) => Ok(Bool(a >= b)),
        (Op::And, Bool(a), Bool(b)) => Ok(Bool(a && b)),
        (Op::Or, Bool(a), Bool(b)) => Ok(Bool(a || b)),
        (Op::Eq, U64(a), U64(b)) => Ok(Bool(a == b)),
        (Op::Ne, U64(a), U64(b)) => Ok(Bool(a != b)),
        (Op::Eq, Bool(a), Bool(b)) => Ok(Bool(a == b)),
        (Op::Ne, Bool(a), Bool(b)) => Ok(Bool(a != b)),
        _ => Err(Diagnostic::new(
            "E_TYPE",
            span,
            "invalid binary operand types",
        )),
    }
}

pub fn evaluate_main(program: &CheckedProgram) -> Result<Value, Diagnostic> {
    if let Some(f) = program
        .functions()
        .iter()
        .find(|f| f.requires.is_some() || f.ensures.is_some())
    {
        return Err(Diagnostic::new(
            "E_UNSUPPORTED",
            f.span,
            "exploratory evaluation does not check contracts; use strict check",
        ));
    }
    evaluate_main_body(program)
}

/// Exploratory reference evaluation for a checked, contract-free main with
/// explicit scalar parameters. No mathematical certificate is implied.
pub fn evaluate_main_with_args(
    program: &CheckedProgram,
    args: &[Value],
) -> Result<Value, Diagnostic> {
    if program
        .functions()
        .iter()
        .any(|f| f.requires.is_some() || f.ensures.is_some())
    {
        return Err(Diagnostic::new(
            "E_UNSUPPORTED",
            Span { start: 0, end: 0 },
            "contract-bearing main or helper",
        ));
    }
    let main = program
        .functions()
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| Diagnostic::new("E_MAIN", Span { start: 0, end: 0 }, "missing main"))?;
    if main.params.len() != args.len()
        || main.params.iter().zip(args).any(|((_, _, ty), value)| {
            !matches!(
                (ty, value),
                (niyam_syntax::Type::U64, Value::U64(_))
                    | (niyam_syntax::Type::Bool, Value::Bool(_))
            )
        })
    {
        return Err(Diagnostic::new(
            "E_TYPE",
            main.span,
            "argument type or count mismatch",
        ));
    }
    Eval {
        functions: program.functions(),
        remaining: MAX_STEPS,
    }
    .call("main", args.to_vec(), main.span, 0)
}

/// Untrusted witness search, not validation of contracts or a proof.
pub fn evaluate_main_body(program: &CheckedProgram) -> Result<Value, Diagnostic> {
    Eval {
        functions: program.functions(),
        remaining: MAX_STEPS,
    }
    .call("main", vec![], Span { start: 0, end: 0 }, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn eval(s: &str) -> Result<Value, Diagnostic> {
        evaluate_main(&niyam_core::check(niyam_syntax::parse(s)?, true)?)
    }
    #[test]
    fn arithmetic_precedence_and_calls() {
        assert_eq!(
            eval("fn main() -> U64 { square(2 + 3) } fn square(x: U64) -> U64 { x * x }"),
            Ok(Value::U64(25))
        );
        assert_eq!(
            eval("fn main() -> U64 { let x = 10; x - 3 - 2 }"),
            Ok(Value::U64(5))
        );
    }
    #[test]
    fn conditional_and_short_circuit() {
        assert_eq!(
            eval("fn main() -> U64 { if true { 42 } else { 1 / 0 } }"),
            Ok(Value::U64(42))
        );
        assert_eq!(
            eval("fn main() -> Bool { false && (1 / 0 == 7) }"),
            Ok(Value::Bool(false))
        );
        assert_eq!(
            eval("fn main() -> Bool { true || (1 / 0 == 7) }"),
            Ok(Value::Bool(true))
        );
        assert_eq!(
            eval("fn main() -> Bool { !false && (1 < 2) }"),
            Ok(Value::Bool(true))
        );
    }
    #[test]
    fn arithmetic_faults() {
        for (expression, code) in [
            ("18446744073709551615 + 1", "E_ARITH"),
            ("0 - 1", "E_ARITH"),
            ("18446744073709551615 * 2", "E_ARITH"),
            ("1 / 0", "E_DIV_ZERO"),
            ("1 % 0", "E_DIV_ZERO"),
            ("18446744073709551616", "E_LITERAL"),
        ] {
            assert_eq!(
                eval(&format!("fn main() -> U64 {{ {expression} }}"))
                    .unwrap_err()
                    .code,
                code
            );
        }
        assert_eq!(
            eval("fn main() -> U64 { 11 / 3 + 11 % 3 }"),
            Ok(Value::U64(5))
        );
    }
    #[test]
    fn static_rejections() {
        for (source, code) in [
            ("fn main() -> U64 { true }", "E_TYPE"),
            ("fn main() -> U64 { nope }", "E_NAME"),
            ("fn main() -> U64 { f() }", "E_NAME"),
            ("fn main() -> U64 { main() }", "E_RECURSION"),
            (
                "fn main() -> U64 { f() } fn f() -> U64 { main() }",
                "E_RECURSION",
            ),
            (
                "fn main() -> U64 { let a = 1; let a = 2; a }",
                "E_DUPLICATE",
            ),
            (
                "fn main() -> U64 { if true { 3 } else { false } }",
                "E_TYPE",
            ),
            ("fn main() -> Bool { 1 < 2 < 3 }", "E_PARSE"),
            (
                "fn main() -> U64 ensures result == 1 { 1 }",
                "E_UNSUPPORTED",
            ),
            ("fn main(x: U64) -> U64 { x }", "E_MAIN"),
        ] {
            assert_eq!(eval(source).unwrap_err().code, code, "{source}");
        }
    }
    #[test]
    fn malformed_and_repeatable() {
        assert_eq!(eval("fn main() -> U64 {").unwrap_err().code, "E_PARSE");
        let s = "fn main() -> U64 { if 1 == 1 { 42 } else { 0 } }";
        assert_eq!(eval(s), eval(s));
    }
}
