//! Checked reference evaluation over both surface AST and canonical typed IR,
//! including exact mathematical natural-number contract evaluation.
//! A successful concrete execution is not a universal proof.
pub mod bignat;

pub use bignat::BigNat;

use niyam_core::{
    CheckedProgram, FuncId, IrExpr, IrExprKind, IrFunction, IrProgram, IrSpecExpr, IrSpecExprKind,
};
use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Op, Span, Type};
use std::{collections::BTreeMap, fmt};

/// Runtime value in Niyam v0.1 (`U64` or `Bool`).
///
/// Topic: reference evaluation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    U64(u64),
    Bool(bool),
}
impl fmt::Display for Value {
    /// Format a runtime `U64` or `Bool` value for deterministic CLI output.
    ///
    /// Topic: reference evaluation
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::U64(n) => write!(f, "{n}"),
            Self::Bool(b) => write!(f, "{b}"),
        }
    }
}

/// Mathematical contract value using exact unbounded `BigNat` arithmetic.
///
/// Topic: mathematical contract arithmetic
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecValue {
    Nat(BigNat),
    Bool(bool),
}
impl SpecValue {
    /// Lift an executable `Value` into a mathematical contract `SpecValue`,
    /// matching `proofs/Core.lean`'s `toSpec`.
    ///
    /// Topic: mathematical contract arithmetic
    pub fn from_value(value: Value) -> Self {
        match value {
            Value::U64(n) => Self::Nat(BigNat::from_u64(n)),
            Value::Bool(b) => Self::Bool(b),
        }
    }
}

/// Named lexical environment for surface AST evaluation.
///
/// Topic: reference evaluation
type Env = BTreeMap<String, Value>;

/// Bounded step and depth state for surface AST evaluation.
///
/// Topic: reference evaluation
struct Eval<'a> {
    functions: &'a [Function],
    remaining: u64,
}
/// Maximum evaluation steps permitted per reference evaluation invocation.
///
/// Topic: reference evaluation
const MAX_STEPS: u64 = 100_000;
/// Maximum call/expression recursion depth permitted per evaluation invocation.
///
/// Topic: reference evaluation
const MAX_DEPTH: usize = 128;

impl Eval<'_> {
    /// Consume one evaluation step and check recursion depth bounds.
    ///
    /// Topic: reference evaluation
    fn tick(&mut self, span: Span, depth: usize) -> Result<(), Diagnostic> {
        if self.remaining == 0 || depth > MAX_DEPTH {
            return Err(Diagnostic::new("E_LIMIT", span, "evaluator resource limit"));
        }
        self.remaining -= 1;
        Ok(())
    }

    /// Evaluate a named function call on AST nodes.
    ///
    /// Topic: reference evaluation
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

    /// Evaluate an AST block's immutable bindings and tail expression.
    ///
    /// Topic: reference evaluation
    fn block(&mut self, block: &Block, parent: &Env, depth: usize) -> Result<Value, Diagnostic> {
        self.tick(block.result.span, depth)?;
        let mut env = parent.clone();
        for (name, _, expr) in &block.bindings {
            let value = self.expr(expr, &env, depth + 1)?;
            env.insert(name.clone(), value);
        }
        self.expr(&block.result, &env, depth + 1)
    }

    /// Evaluate an AST `if`/`else` expression; called by `Eval::expr`.
    ///
    /// Topic: reference evaluation
    fn eval_ast_if(
        &mut self,
        cond: &Expr,
        yes: &Block,
        no: &Block,
        env: &Env,
        span: Span,
        d: usize,
    ) -> Result<Value, Diagnostic> {
        match self.expr(cond, env, d)? {
            Value::Bool(true) => self.block(yes, env, d),
            Value::Bool(false) => self.block(no, env, d),
            _ => Err(Diagnostic::new("E_TYPE", span, "if requires Bool")),
        }
    }

    /// Evaluate AST call arguments left-to-right and invoke the target function;
    /// called by `Eval::expr`.
    ///
    /// Topic: reference evaluation
    fn eval_ast_call(
        &mut self,
        name: &str,
        args: &[Expr],
        env: &Env,
        span: Span,
        d: usize,
    ) -> Result<Value, Diagnostic> {
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.expr(arg, env, d)?);
        }
        self.call(name, values, span, d)
    }

    /// Evaluate an AST binary operation with short-circuiting for `&&`/`||`;
    /// called by `Eval::expr`.
    ///
    /// Topic: reference evaluation
    fn eval_ast_binary(
        &mut self,
        op: Op,
        left: &Expr,
        right: &Expr,
        env: &Env,
        span: Span,
        d: usize,
    ) -> Result<Value, Diagnostic> {
        let a = self.expr(left, env, d)?;
        if (op == Op::And && a == Value::Bool(false)) || (op == Op::Or && a == Value::Bool(true)) {
            return Ok(a);
        }
        let b = self.expr(right, env, d)?;
        binary(op, a, b, span)
    }

    /// Evaluate a single surface AST expression with checked arithmetic and short-circuiting.
    ///
    /// Topic: reference evaluation
    fn expr(&mut self, expr: &Expr, env: &Env, depth: usize) -> Result<Value, Diagnostic> {
        self.tick(expr.span, depth)?;
        let d = depth + 1;
        match &expr.kind {
            ExprKind::Number(n) => Ok(Value::U64(*n)),
            ExprKind::BigNumber(_) => Err(Diagnostic::new(
                "E_LITERAL",
                expr.span,
                "integer literal exceeds U64",
            )),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Name(name) => env
                .get(name)
                .copied()
                .ok_or_else(|| Diagnostic::new("E_NAME", expr.span, "unknown binding")),
            ExprKind::Not(inner) => match self.expr(inner, env, d)? {
                Value::Bool(b) => Ok(Value::Bool(!b)),
                _ => Err(Diagnostic::new("E_TYPE", expr.span, "not requires Bool")),
            },
            ExprKind::If(cond, yes, no) => self.eval_ast_if(cond, yes, no, env, expr.span, d),
            ExprKind::Call(name, args) => self.eval_ast_call(name, args, env, expr.span, d),
            ExprKind::Binary(op, left, right) => {
                self.eval_ast_binary(*op, left, right, env, expr.span, d)
            }
        }
    }
}

/// Apply a checked executable binary operator with no silent wraparound;
/// shared by AST and canonical typed IR evaluators.
///
/// Topic: reference evaluation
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

/// Apply a mathematical contract binary operator over exact `BigNat` values,
/// matching `proofs/Core.lean`'s `specBinary`.
///
/// Topic: mathematical contract arithmetic
fn spec_binary(op: Op, a: SpecValue, b: SpecValue, span: Span) -> Result<SpecValue, Diagnostic> {
    use SpecValue::{Bool, Nat};
    match (op, a, b) {
        (Op::Add, Nat(x), Nat(y)) => x
            .checked_add(&y)
            .map(Nat)
            .ok_or_else(|| Diagnostic::new("E_LIMIT", span, "contract arithmetic exceeds limit")),
        (Op::Sub, Nat(x), Nat(y)) => x.checked_sub(&y).map(Nat).ok_or_else(|| {
            Diagnostic::new(
                "E_ARITH",
                span,
                "contract natural subtraction underflow (negative result)",
            )
        }),
        (Op::Mul, Nat(x), Nat(y)) => x
            .checked_mul(&y)
            .map(Nat)
            .ok_or_else(|| Diagnostic::new("E_LIMIT", span, "contract arithmetic exceeds limit")),
        (Op::Div, Nat(x), Nat(y)) => x
            .checked_div_rem(&y)
            .map(|(q, _)| Nat(q))
            .ok_or_else(|| Diagnostic::new("E_DIV_ZERO", span, "contract division by zero")),
        (Op::Rem, Nat(x), Nat(y)) => x
            .checked_div_rem(&y)
            .map(|(_, r)| Nat(r))
            .ok_or_else(|| Diagnostic::new("E_DIV_ZERO", span, "contract remainder by zero")),
        (Op::Eq, Nat(x), Nat(y)) => Ok(Bool(x == y)),
        (Op::Ne, Nat(x), Nat(y)) => Ok(Bool(x != y)),
        (Op::Lt, Nat(x), Nat(y)) => Ok(Bool(x < y)),
        (Op::Le, Nat(x), Nat(y)) => Ok(Bool(x <= y)),
        (Op::Gt, Nat(x), Nat(y)) => Ok(Bool(x > y)),
        (Op::Ge, Nat(x), Nat(y)) => Ok(Bool(x >= y)),
        (Op::Eq, Bool(x), Bool(y)) => Ok(Bool(x == y)),
        (Op::Ne, Bool(x), Bool(y)) => Ok(Bool(x != y)),
        (Op::And, Bool(x), Bool(y)) => Ok(Bool(x && y)),
        (Op::Or, Bool(x), Bool(y)) => Ok(Bool(x || y)),
        _ => Err(Diagnostic::new(
            "E_TYPE",
            span,
            "invalid contract binary operand types",
        )),
    }
}

/// Bounded canonical typed IR evaluator supporting both contract-free body evaluation
/// and full modular contract checking matching `proofs/Core.lean`'s `irEvalProgram`.
///
/// Topic: canonical IR evaluation
struct IrEval<'a> {
    functions: &'a [IrFunction],
    check_contracts: bool,
    remaining: u64,
}

impl IrEval<'_> {
    /// Consume one evaluation step and check recursion depth bounds.
    ///
    /// Topic: canonical IR evaluation
    fn tick(&mut self, span: Span, depth: usize) -> Result<(), Diagnostic> {
        if self.remaining == 0 || depth > MAX_DEPTH {
            return Err(Diagnostic::new("E_LIMIT", span, "evaluator resource limit"));
        }
        self.remaining -= 1;
        Ok(())
    }

    /// Evaluate a contract binary expression with short-circuiting for `&&`/`||`;
    /// called by `IrEval::eval_spec`.
    ///
    /// Topic: mathematical contract arithmetic
    fn eval_spec_binary(
        &mut self,
        op: Op,
        left: &IrSpecExpr,
        right: &IrSpecExpr,
        env: &[SpecValue],
        span: Span,
        d: usize,
    ) -> Result<SpecValue, Diagnostic> {
        let a = self.eval_spec(left, env, d)?;
        if (op == Op::And && a == SpecValue::Bool(false))
            || (op == Op::Or && a == SpecValue::Bool(true))
        {
            return Ok(a);
        }
        let b = self.eval_spec(right, env, d)?;
        spec_binary(op, a, b, span)
    }

    /// Evaluate a contract conditional expression; called by `IrEval::eval_spec`.
    ///
    /// Topic: mathematical contract arithmetic
    fn eval_spec_if(
        &mut self,
        cond: &IrSpecExpr,
        yes: &IrSpecExpr,
        no: &IrSpecExpr,
        env: &[SpecValue],
        span: Span,
        d: usize,
    ) -> Result<SpecValue, Diagnostic> {
        match self.eval_spec(cond, env, d)? {
            SpecValue::Bool(true) => self.eval_spec(yes, env, d),
            SpecValue::Bool(false) => self.eval_spec(no, env, d),
            SpecValue::Nat(_) => Err(Diagnostic::new(
                "E_TYPE",
                span,
                "contract conditional requires Bool",
            )),
        }
    }

    /// Evaluate a canonical `IrSpecExpr` in mathematical `SpecValue` semantics.
    ///
    /// Topic: mathematical contract arithmetic
    fn eval_spec(
        &mut self,
        expr: &IrSpecExpr,
        env: &[SpecValue],
        depth: usize,
    ) -> Result<SpecValue, Diagnostic> {
        self.tick(expr.span, depth)?;
        let d = depth + 1;
        match &expr.kind {
            IrSpecExprKind::Nat(digits) => BigNat::parse_decimal(digits)
                .map(SpecValue::Nat)
                .map_err(|msg| Diagnostic::new("E_LITERAL", expr.span, msg)),
            IrSpecExprKind::Bool(b) => Ok(SpecValue::Bool(*b)),
            IrSpecExprKind::Var(idx) => env.get(*idx).cloned().ok_or_else(|| {
                Diagnostic::new("E_TYPE", expr.span, "out-of-bounds contract variable")
            }),
            IrSpecExprKind::Not(inner) => match self.eval_spec(inner, env, d)? {
                SpecValue::Bool(b) => Ok(SpecValue::Bool(!b)),
                SpecValue::Nat(_) => Err(Diagnostic::new(
                    "E_TYPE",
                    expr.span,
                    "contract negation requires Bool",
                )),
            },
            IrSpecExprKind::Binary(op, left, right) => {
                self.eval_spec_binary(*op, left, right, env, expr.span, d)
            }
            IrSpecExprKind::If(cond, yes, no) => {
                self.eval_spec_if(cond, yes, no, env, expr.span, d)
            }
        }
    }

    /// Evaluate a canonical IR function with typed arguments in source parameter order,
    /// optionally checking `requires` on entry and `ensures` on exit.
    ///
    /// Topic: canonical IR evaluation
    fn call_id(
        &mut self,
        func_id: FuncId,
        args: &[Value],
        span: Span,
        depth: usize,
    ) -> Result<Value, Diagnostic> {
        self.tick(span, depth)?;
        let func = self
            .functions
            .get(func_id)
            .ok_or_else(|| Diagnostic::new("E_NAME", span, "unknown IR function id"))?;
        if args.len() != func.params.len() {
            return Err(Diagnostic::new(
                "E_ARITY",
                span,
                "wrong number of arguments",
            ));
        }
        for (value, expected_ty) in args.iter().zip(&func.params) {
            if !matches!(
                (expected_ty, value),
                (Type::U64, Value::U64(_)) | (Type::Bool, Value::Bool(_))
            ) {
                return Err(Diagnostic::new("E_TYPE", span, "argument type mismatch"));
            }
        }
        // De Bruijn environment stores parameters in reverse declaration order.
        let env: Vec<Value> = args.iter().rev().copied().collect();
        if self.check_contracts {
            let senv: Vec<SpecValue> = env.iter().copied().map(SpecValue::from_value).collect();
            match self.eval_spec(&func.requires, &senv, depth + 1)? {
                SpecValue::Bool(true) => {}
                SpecValue::Bool(false) => {
                    return Err(Diagnostic::new(
                        "E_CONTRACT",
                        func.requires.span,
                        format!("precondition failed for {}", func.name),
                    ));
                }
                SpecValue::Nat(_) => {
                    return Err(Diagnostic::new(
                        "E_TYPE",
                        func.requires.span,
                        "precondition must evaluate to Bool",
                    ));
                }
            }
            let result = self.eval_expr(&func.body, &env, func.id, depth + 1)?;
            let mut post_env = Vec::with_capacity(senv.len() + 1);
            post_env.push(SpecValue::from_value(result));
            post_env.extend(senv);
            match self.eval_spec(&func.ensures, &post_env, depth + 1)? {
                SpecValue::Bool(true) => Ok(result),
                SpecValue::Bool(false) => Err(Diagnostic::new(
                    "E_CONTRACT",
                    func.ensures.span,
                    format!("postcondition failed for {}", func.name),
                )),
                SpecValue::Nat(_) => Err(Diagnostic::new(
                    "E_TYPE",
                    func.ensures.span,
                    "postcondition must evaluate to Bool",
                )),
            }
        } else {
            self.eval_expr(&func.body, &env, func.id, depth + 1)
        }
    }

    /// Evaluate a canonical IR binary expression with short-circuiting; called by
    /// `IrEval::eval_expr`.
    ///
    /// Topic: canonical IR evaluation
    fn eval_ir_binary(
        &mut self,
        op: Op,
        left: &IrExpr,
        right: &IrExpr,
        span: Span,
        frame: (&[Value], FuncId, usize),
    ) -> Result<Value, Diagnostic> {
        let (env, caller_id, d) = frame;
        let a = self.eval_expr(left, env, caller_id, d)?;
        if (op == Op::And && a == Value::Bool(false)) || (op == Op::Or && a == Value::Bool(true)) {
            return Ok(a);
        }
        let b = self.eval_expr(right, env, caller_id, d)?;
        binary(op, a, b, span)
    }

    /// Evaluate a canonical IR `if`/`else` expression; called by `IrEval::eval_expr`.
    ///
    /// Topic: canonical IR evaluation
    fn eval_ir_if(
        &mut self,
        cond: &IrExpr,
        yes: &IrExpr,
        no: &IrExpr,
        span: Span,
        frame: (&[Value], FuncId, usize),
    ) -> Result<Value, Diagnostic> {
        let (env, caller_id, d) = frame;
        match self.eval_expr(cond, env, caller_id, d)? {
            Value::Bool(true) => self.eval_expr(yes, env, caller_id, d),
            Value::Bool(false) => self.eval_expr(no, env, caller_id, d),
            Value::U64(_) => Err(Diagnostic::new("E_TYPE", span, "if requires Bool")),
        }
    }

    /// Evaluate a canonical IR function call after checking strict topological order;
    /// called by `IrEval::eval_expr`.
    ///
    /// Topic: canonical IR evaluation
    fn eval_ir_call(
        &mut self,
        callee: FuncId,
        args: &[IrExpr],
        span: Span,
        frame: (&[Value], FuncId, usize),
    ) -> Result<Value, Diagnostic> {
        let (env, caller_id, d) = frame;
        if callee >= caller_id {
            return Err(Diagnostic::new(
                "E_RECURSION",
                span,
                "IR call violates strict topological ordering",
            ));
        }
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.eval_expr(arg, env, caller_id, d)?);
        }
        self.call_id(callee, &values, span, d)
    }

    /// Evaluate a canonical typed `IrExpr` under de Bruijn environment `env`.
    ///
    /// Topic: canonical IR evaluation
    fn eval_expr(
        &mut self,
        expr: &IrExpr,
        env: &[Value],
        caller_id: FuncId,
        depth: usize,
    ) -> Result<Value, Diagnostic> {
        self.tick(expr.span, depth)?;
        let d = depth + 1;
        let frame = (env, caller_id, d);
        match &expr.kind {
            IrExprKind::U64(n) => Ok(Value::U64(*n)),
            IrExprKind::Bool(b) => Ok(Value::Bool(*b)),
            IrExprKind::Var(idx) => env
                .get(*idx)
                .copied()
                .ok_or_else(|| Diagnostic::new("E_TYPE", expr.span, "out-of-bounds IR variable")),
            IrExprKind::Not(inner) => match self.eval_expr(inner, env, caller_id, d)? {
                Value::Bool(b) => Ok(Value::Bool(!b)),
                Value::U64(_) => Err(Diagnostic::new("E_TYPE", expr.span, "not requires Bool")),
            },
            IrExprKind::Binary(op, left, right) => {
                self.eval_ir_binary(*op, left, right, expr.span, frame)
            }
            IrExprKind::If(cond, yes, no) => self.eval_ir_if(cond, yes, no, expr.span, frame),
            IrExprKind::Let { value, body } => {
                let bound = self.eval_expr(value, env, caller_id, d)?;
                let mut next_env = Vec::with_capacity(env.len() + 1);
                next_env.push(bound);
                next_env.extend_from_slice(env);
                self.eval_expr(body, &next_env, caller_id, d)
            }
            IrExprKind::Call { callee, args } => self.eval_ir_call(*callee, args, expr.span, frame),
        }
    }
}

/// Evaluate a canonical `IrSpecExpr` under mathematical `SpecValue` environment `env`.
///
/// Topic: mathematical contract arithmetic
pub fn evaluate_ir_spec(expr: &IrSpecExpr, env: &[SpecValue]) -> Result<SpecValue, Diagnostic> {
    IrEval {
        functions: &[],
        check_contracts: false,
        remaining: MAX_STEPS,
    }
    .eval_spec(expr, env, 0)
}

/// Evaluate `main` directly on a canonical typed `IrProgram` without contract checking;
/// intended for witness search and AST-vs-IR parity checks.
///
/// Topic: canonical IR evaluation
pub fn evaluate_ir_body(ir: &IrProgram) -> Result<Value, Diagnostic> {
    let main_id = ir
        .main
        .ok_or_else(|| Diagnostic::new("E_MAIN", Span { start: 0, end: 0 }, "missing main"))?;
    evaluate_ir_function(ir, main_id, &[])
}

/// Evaluate an arbitrary function `func_id` on a canonical typed `IrProgram` without
/// checking contracts.
///
/// Topic: canonical IR evaluation
pub fn evaluate_ir_function(
    ir: &IrProgram,
    func_id: FuncId,
    args: &[Value],
) -> Result<Value, Diagnostic> {
    IrEval {
        functions: &ir.functions,
        check_contracts: false,
        remaining: MAX_STEPS,
    }
    .call_id(func_id, args, Span { start: 0, end: 0 }, 0)
}

/// Evaluate an arbitrary function `func_id` on a canonical typed `IrProgram` WITH full
/// modular contract checking (`requires` and `ensures` at entry and every reached callee),
/// matching `proofs/Core.lean`'s `irEvalProgram`.
///
/// Topic: canonical IR evaluation
pub fn evaluate_ir_checked(
    ir: &IrProgram,
    func_id: FuncId,
    args: &[Value],
) -> Result<Value, Diagnostic> {
    IrEval {
        functions: &ir.functions,
        check_contracts: true,
        remaining: MAX_STEPS,
    }
    .call_id(func_id, args, Span { start: 0, end: 0 }, 0)
}

/// Evaluate `main` on a canonical typed `IrProgram` WITH full contract checking at `main`
/// and every reached callee.
///
/// Topic: canonical IR evaluation
pub fn evaluate_ir_main_checked(ir: &IrProgram) -> Result<Value, Diagnostic> {
    let main_id = ir
        .main
        .ok_or_else(|| Diagnostic::new("E_MAIN", Span { start: 0, end: 0 }, "missing main"))?;
    evaluate_ir_checked(ir, main_id, &[])
}

/// Exploratory reference evaluation for a contract-free `CheckedProgram` (rejects
/// contract-bearing programs so callers must use strict proof checking instead).
///
/// Topic: reference evaluation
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
///
/// Topic: reference evaluation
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

/// Untrusted witness search on `main`'s body, not validation of contracts or a proof.
///
/// Topic: reference evaluation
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

    /// Parse, statically check, and run exploratory evaluation for test fixtures.
    ///
    /// Topic: tests
    fn eval(s: &str) -> Result<Value, Diagnostic> {
        evaluate_main(&niyam_core::check(niyam_syntax::parse(s)?, true)?)
    }

    /// Verify arithmetic precedence, left-associative subtraction, and function calls.
    ///
    /// Topic: tests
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

    /// Verify branch selection and short-circuit `&&`/`||` avoid unreachable faults.
    ///
    /// Topic: tests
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

    /// Verify checked arithmetic faults produce explicit stable diagnostic codes.
    ///
    /// Topic: tests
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

    /// Verify static type, name, recursion, duplicate, chaining, contract, and main rejections.
    ///
    /// Topic: tests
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

    /// Verify malformed source rejection and deterministic repeated evaluation.
    ///
    /// Topic: tests
    #[test]
    fn malformed_and_repeatable() {
        assert_eq!(eval("fn main() -> U64 {").unwrap_err().code, "E_PARSE");
        let s = "fn main() -> U64 { if 1 == 1 { 42 } else { 0 } }";
        assert_eq!(eval(s), eval(s));
    }

    /// Verify exact differential parity between surface AST evaluation and canonical
    /// typed IR evaluation across valid programs, multi-level calls, boundaries, and faults.
    ///
    /// Topic: tests
    #[test]
    fn ast_and_canonical_ir_evaluation_parity() {
        let valid_cases = [
            (
                "fn square(x: U64) -> U64 { x * x } fn main() -> U64 { square(5) }",
                Value::U64(25),
            ),
            (
                "fn add1(x: U64) -> U64 { x + 1 } fn main() -> U64 { add1(41) }",
                Value::U64(42),
            ),
            (
                "fn safe_div(a: U64, b: U64) -> U64 { if b == 0 { 0 } else { a / b } }
                 fn main() -> U64 { safe_div(20, 0) + safe_div(20, 4) }",
                Value::U64(5),
            ),
            (
                "fn a(x: U64, flag: Bool) -> U64 { if flag { x + 1 } else { x } }
                 fn b(y: U64) -> U64 { let t = a(y, true); a(t, false) + t }
                 fn main() -> U64 { b(20) }",
                Value::U64(42),
            ),
            (
                "fn main() -> Bool { false && (1 / 0 == 0) || (!false && 18446744073709551615 == 18446744073709551615) }",
                Value::Bool(true),
            ),
            (
                "fn sub_order(a: U64, b: U64) -> U64 { let x = a - b; x * 2 }
                 fn main() -> U64 { sub_order(18446744073709551615, 18446744073709551610) }",
                Value::U64(10),
            ),
        ];
        for (src, expected) in valid_cases {
            let checked = niyam_core::check(niyam_syntax::parse(src).unwrap(), true).unwrap();
            let ast_val = evaluate_main(&checked).unwrap();
            let ir_val = evaluate_ir_body(checked.ir()).unwrap();
            let checked_ir_val = evaluate_ir_main_checked(checked.ir()).unwrap();
            assert_eq!(ast_val, expected, "AST mismatch for {src}");
            assert_eq!(ir_val, expected, "IR mismatch for {src}");
            assert_eq!(checked_ir_val, expected, "checked IR mismatch for {src}");
        }

        let fault_cases = [
            ("fn main() -> U64 { 18446744073709551615 + 1 }", "E_ARITH"),
            ("fn main() -> U64 { 0 - 1 }", "E_ARITH"),
            ("fn main() -> U64 { 18446744073709551615 * 2 }", "E_ARITH"),
            ("fn main() -> U64 { 10 / 0 }", "E_DIV_ZERO"),
            ("fn main() -> U64 { 10 % 0 }", "E_DIV_ZERO"),
        ];
        for (src, code) in fault_cases {
            let checked = niyam_core::check(niyam_syntax::parse(src).unwrap(), true).unwrap();
            assert_eq!(evaluate_main(&checked).unwrap_err().code, code);
            assert_eq!(evaluate_ir_body(checked.ir()).unwrap_err().code, code);
            assert_eq!(
                evaluate_ir_main_checked(checked.ir()).unwrap_err().code,
                code
            );
        }
    }

    /// Verify contract-checked IR evaluation enforces mathematical Nat contract semantics
    /// including literals > U64, callee preconditions, postconditions, and contract faults.
    ///
    /// Topic: tests
    #[test]
    fn ir_checked_contract_semantics_and_rejections() {
        let big_ok = "fn add1(x: U64) -> U64
                requires x + 1 < 18446744073709551616
                ensures result == x + 1 && result < 18446744073709551616
            { x + 1 }
            fn main() -> U64 ensures result == 42 { add1(41) }";
        let checked = niyam_core::check(niyam_syntax::parse(big_ok).unwrap(), true).unwrap();
        assert_eq!(
            evaluate_ir_main_checked(checked.ir()).unwrap(),
            Value::U64(42)
        );

        let short_circuit_contract = "fn f(a: U64, b: U64) -> U64
                requires b == 0 || a / b <= 18446744073709551615
                ensures result <= a
            { if b == 0 { 0 } else { a / b } }
            fn main() -> U64 { f(10, 0) + f(10, 2) }";
        let checked =
            niyam_core::check(niyam_syntax::parse(short_circuit_contract).unwrap(), true).unwrap();
        assert_eq!(
            evaluate_ir_main_checked(checked.ir()).unwrap(),
            Value::U64(5)
        );

        for (src, code) in [
            (
                "fn add1(x: U64) -> U64 requires x < 18446744073709551615 { x + 1 }
                 fn main() -> U64 { add1(18446744073709551615) }",
                "E_CONTRACT",
            ),
            (
                "fn bad(x: U64) -> U64 ensures result == x + 2 { x + 1 }
                 fn main() -> U64 { bad(1) }",
                "E_CONTRACT",
            ),
            ("fn main() -> U64 requires false { 1 }", "E_CONTRACT"),
            ("fn main() -> U64 ensures 0 - 1 == 0 { 1 }", "E_ARITH"),
            ("fn main() -> U64 ensures 1 / 0 == 1 { 1 }", "E_DIV_ZERO"),
        ] {
            let checked = niyam_core::check(niyam_syntax::parse(src).unwrap(), true).unwrap();
            assert_eq!(
                evaluate_ir_main_checked(checked.ir()).unwrap_err().code,
                code,
                "source: {src}"
            );
        }
    }
}
