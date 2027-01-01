//! Canonical typed core IR, topological lowering, independent validation, and
//! deterministic versioned artifact serialization/deserialization.
use crate::sha256::sha256_hex;
use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Op, Program, Span, Type};
use std::collections::{BTreeMap, BTreeSet};

/// Canonical typed IR artifact format header.
///
/// Topic: canonical typed IR
pub const IR_FORMAT_VERSION: &str = "niyam-ir-v1";

/// Version identifier of the Lean core reference model bound to canonical IR.
///
/// Topic: canonical typed IR
pub const CORE_MODEL_VERSION: &str = "core-model-v1";

/// Maximum serialized IR artifact size accepted from untrusted input.
///
/// Topic: canonical typed IR
pub const MAX_IR_BYTES: usize = 256 * 1024;

/// Maximum number of functions admitted in one canonical IR module.
///
/// Topic: canonical typed IR
pub const MAX_IR_FUNCTIONS: usize = 64;

/// Maximum expression tree nesting depth admitted in canonical IR.
///
/// Topic: canonical typed IR
pub const MAX_IR_DEPTH: usize = 64;

/// Maximum decimal digit length for mathematical contract natural literals.
///
/// Topic: canonical typed IR
pub const MAX_CONTRACT_DIGITS: usize = 64;

/// Canonical zero-based function index in topological order (`callee < caller`).
///
/// Topic: canonical typed IR
pub type FuncId = usize;

/// Typed mathematical contract expression node in canonical de Bruijn form.
///
/// Topic: canonical typed IR
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrSpecExpr {
    pub ty: Type,
    pub kind: IrSpecExprKind,
    pub span: Span,
}

/// Mathematical contract expression variants (no local bindings or user calls).
///
/// Topic: canonical typed IR
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrSpecExprKind {
    /// Canonical base-10 non-negative integer literal (unbounded natural number).
    Nat(String),
    Bool(bool),
    /// De Bruijn index into the contract environment.
    Var(usize),
    Not(Box<IrSpecExpr>),
    Binary(Op, Box<IrSpecExpr>, Box<IrSpecExpr>),
    If(Box<IrSpecExpr>, Box<IrSpecExpr>, Box<IrSpecExpr>),
}

/// Typed executable expression node in canonical de Bruijn form.
///
/// Topic: canonical typed IR
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrExpr {
    pub ty: Type,
    pub kind: IrExprKind,
    pub span: Span,
}

/// Executable expression variants in canonical typed IR.
///
/// Topic: canonical typed IR
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IrExprKind {
    U64(u64),
    Bool(bool),
    /// De Bruijn index into the lexical environment (innermost `let` = 0, then params reversed).
    Var(usize),
    Not(Box<IrExpr>),
    Binary(Op, Box<IrExpr>, Box<IrExpr>),
    If(Box<IrExpr>, Box<IrExpr>, Box<IrExpr>),
    Let {
        value: Box<IrExpr>,
        body: Box<IrExpr>,
    },
    /// Statically resolved call targeting strictly earlier function `callee < caller.id`.
    Call {
        callee: FuncId,
        args: Vec<IrExpr>,
    },
}

/// Canonical typed function with explicit default-true contracts and de Bruijn body.
///
/// Topic: canonical typed IR
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrFunction {
    pub id: FuncId,
    pub name: String,
    pub span: Span,
    /// Parameter types in source declaration order; bound at runtime in reverse de Bruijn order.
    pub params: Vec<Type>,
    pub result: Type,
    pub requires: IrSpecExpr,
    pub ensures: IrSpecExpr,
    pub body: IrExpr,
}

/// Canonical acyclic typed program ordered topologically (callees strictly before callers).
///
/// Topic: canonical typed IR
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrProgram {
    pub functions: Vec<IrFunction>,
    pub main: Option<FuncId>,
}

/// Construct a diagnostic with a zero span for artifact-level errors; called by IR helpers.
///
/// Topic: canonical typed IR
fn zero_err(code: &'static str, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, Span { start: 0, end: 0 }, message)
}

/// Compute the result type of binary operator `op` on typed operands `(a, b)`,
/// matching `proofs/Core.lean`'s `opType`; called by lowering and IR validation.
///
/// Topic: canonical typed IR
pub fn binary_result_type(op: Op, a: Type, b: Type) -> Option<Type> {
    match (op, a, b) {
        (Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem, Type::U64, Type::U64) => Some(Type::U64),
        (Op::Lt | Op::Le | Op::Gt | Op::Ge, Type::U64, Type::U64) => Some(Type::Bool),
        (Op::Eq | Op::Ne, x, y) if x == y => Some(Type::Bool),
        (Op::And | Op::Or, Type::Bool, Type::Bool) => Some(Type::Bool),
        _ => None,
    }
}

/// Check whether `s` is a canonical base-10 non-negative integer string within
/// `MAX_CONTRACT_DIGITS`; called by IR validation and artifact parsing.
///
/// Topic: canonical typed IR
pub fn is_canonical_nat(s: &str) -> bool {
    if s.is_empty() || s.len() > MAX_CONTRACT_DIGITS {
        return false;
    }
    if !s.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    s == "0" || !s.starts_with('0')
}

/// Check whether `name` is a valid non-reserved Niyam v0.1 function identifier;
/// called by `validate_ir`.
///
/// Topic: canonical typed IR
fn is_valid_func_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes.len() > 128 {
        return false;
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return false;
    }
    if !bytes[1..]
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
    {
        return false;
    }
    !matches!(
        name,
        "fn" | "let"
            | "if"
            | "else"
            | "true"
            | "false"
            | "U64"
            | "Bool"
            | "requires"
            | "ensures"
            | "result"
    )
}

/// Format a `Type` token for canonical IR serialization; called by IR encoders.
///
/// Topic: canonical typed IR
fn type_tag(ty: Type) -> &'static str {
    match ty {
        Type::U64 => "U64",
        Type::Bool => "Bool",
    }
}

/// Format an `Op` token for canonical IR serialization; called by IR encoders.
///
/// Topic: canonical typed IR
fn op_tag(op: Op) -> &'static str {
    match op {
        Op::Add => "+",
        Op::Sub => "-",
        Op::Mul => "*",
        Op::Div => "/",
        Op::Rem => "%",
        Op::Eq => "==",
        Op::Ne => "!=",
        Op::Lt => "<",
        Op::Le => "<=",
        Op::Gt => ">",
        Op::Ge => ">=",
        Op::And => "&&",
        Op::Or => "||",
    }
}

/// Parse a `Type` token from canonical IR text; called by `IrParser`.
///
/// Topic: canonical typed IR
fn parse_type_tag(tag: &str) -> Result<Type, Diagnostic> {
    match tag {
        "U64" => Ok(Type::U64),
        "Bool" => Ok(Type::Bool),
        _ => Err(zero_err("E_IR_FORMAT", format!("unknown IR type '{tag}'"))),
    }
}

/// Parse an `Op` token from canonical IR text; called by `IrParser`.
///
/// Topic: canonical typed IR
fn parse_op_tag(tag: &str) -> Result<Op, Diagnostic> {
    match tag {
        "+" => Ok(Op::Add),
        "-" => Ok(Op::Sub),
        "*" => Ok(Op::Mul),
        "/" => Ok(Op::Div),
        "%" => Ok(Op::Rem),
        "==" => Ok(Op::Eq),
        "!=" => Ok(Op::Ne),
        "<" => Ok(Op::Lt),
        "<=" => Ok(Op::Le),
        ">" => Ok(Op::Gt),
        ">=" => Ok(Op::Ge),
        "&&" => Ok(Op::And),
        "||" => Ok(Op::Or),
        _ => Err(zero_err(
            "E_IR_FORMAT",
            format!("unknown IR operator '{tag}'"),
        )),
    }
}

/// Serialize a contract expression into canonical S-expression notation;
/// called by `IrProgram::encode_canonical_body`.
///
/// Topic: canonical typed IR
fn encode_spec_expr(expr: &IrSpecExpr, out: &mut String) {
    match &expr.kind {
        IrSpecExprKind::Nat(digits) => {
            out.push_str("(nat ");
            out.push_str(digits);
            out.push(')');
        }
        IrSpecExprKind::Bool(b) => {
            out.push_str(if *b { "(bool true)" } else { "(bool false)" });
        }
        IrSpecExprKind::Var(idx) => {
            out.push_str("(var:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            out.push_str(&idx.to_string());
            out.push(')');
        }
        IrSpecExprKind::Not(inner) => {
            out.push_str("(not:Bool ");
            encode_spec_expr(inner, out);
            out.push(')');
        }
        IrSpecExprKind::Binary(op, left, right) => {
            out.push_str("(bin:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            out.push_str(op_tag(*op));
            out.push(' ');
            encode_spec_expr(left, out);
            out.push(' ');
            encode_spec_expr(right, out);
            out.push(')');
        }
        IrSpecExprKind::If(cond, yes, no) => {
            out.push_str("(if:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            encode_spec_expr(cond, out);
            out.push(' ');
            encode_spec_expr(yes, out);
            out.push(' ');
            encode_spec_expr(no, out);
            out.push(')');
        }
    }
}

/// Serialize an executable typed IR expression into canonical S-expression notation;
/// called by `IrProgram::encode_canonical_body`.
///
/// Topic: canonical typed IR
fn encode_ir_expr(expr: &IrExpr, out: &mut String) {
    match &expr.kind {
        IrExprKind::U64(n) => {
            out.push_str("(u64 ");
            out.push_str(&n.to_string());
            out.push(')');
        }
        IrExprKind::Bool(b) => {
            out.push_str(if *b { "(bool true)" } else { "(bool false)" });
        }
        IrExprKind::Var(idx) => {
            out.push_str("(var:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            out.push_str(&idx.to_string());
            out.push(')');
        }
        IrExprKind::Not(inner) => {
            out.push_str("(not:Bool ");
            encode_ir_expr(inner, out);
            out.push(')');
        }
        IrExprKind::Binary(op, left, right) => {
            out.push_str("(bin:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            out.push_str(op_tag(*op));
            out.push(' ');
            encode_ir_expr(left, out);
            out.push(' ');
            encode_ir_expr(right, out);
            out.push(')');
        }
        IrExprKind::If(cond, yes, no) => {
            out.push_str("(if:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            encode_ir_expr(cond, out);
            out.push(' ');
            encode_ir_expr(yes, out);
            out.push(' ');
            encode_ir_expr(no, out);
            out.push(')');
        }
        IrExprKind::Let { value, body } => {
            out.push_str("(let:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            encode_ir_expr(value, out);
            out.push(' ');
            encode_ir_expr(body, out);
            out.push(')');
        }
        IrExprKind::Call { callee, args } => {
            out.push_str("(call:");
            out.push_str(type_tag(expr.ty));
            out.push(' ');
            out.push_str(&callee.to_string());
            out.push_str(" (");
            for (i, arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                encode_ir_expr(arg, out);
            }
            out.push_str("))");
        }
    }
}

impl IrProgram {
    /// Return the canonical `main` function if present.
    ///
    /// Topic: canonical typed IR
    pub fn main_function(&self) -> Option<&IrFunction> {
        self.main.and_then(|id| self.functions.get(id))
    }

    /// Encode the canonical LF body (without version/hash header) deterministically;
    /// called by `encode_artifact` and `sha256_hex`.
    ///
    /// Topic: canonical typed IR
    pub fn encode_canonical_body(&self) -> String {
        let mut out = String::new();
        match self.main {
            Some(id) => out.push_str(&format!("main={id}\n")),
            None => out.push_str("main=none\n"),
        }
        for func in &self.functions {
            let params = func
                .params
                .iter()
                .map(|ty| type_tag(*ty))
                .collect::<Vec<_>>()
                .join(",");
            out.push_str(&format!(
                "fn {} {} ({}) -> {}\n",
                func.id,
                func.name,
                params,
                type_tag(func.result)
            ));
            out.push_str("pre ");
            encode_spec_expr(&func.requires, &mut out);
            out.push('\n');
            out.push_str("post ");
            encode_spec_expr(&func.ensures, &mut out);
            out.push('\n');
            out.push_str("body ");
            encode_ir_expr(&func.body, &mut out);
            out.push('\n');
        }
        out
    }

    /// Compute the canonical FIPS 180-4 SHA-256 hex digest of this IR module's body.
    ///
    /// Topic: canonical typed IR
    pub fn sha256_hex(&self) -> String {
        sha256_hex(self.encode_canonical_body().as_bytes())
    }

    /// Encode a complete versioned, model-bound, SHA-256-hashed `.nyir` artifact.
    ///
    /// Topic: canonical typed IR
    pub fn encode_artifact(&self) -> String {
        let body = self.encode_canonical_body();
        let hash = sha256_hex(body.as_bytes());
        format!("{IR_FORMAT_VERSION}\nmodel={CORE_MODEL_VERSION}\nir_sha256={hash}\n{body}")
    }

    /// Parse and independently validate an untrusted `.nyir` artifact, failing closed
    /// on size limit, version/model mismatch, hash mismatch, syntax error, or ill-typed IR.
    ///
    /// Topic: canonical typed IR
    pub fn parse_and_validate_artifact(text: &str, executable: bool) -> Result<Self, Diagnostic> {
        if text.len() > MAX_IR_BYTES {
            return Err(zero_err("E_LIMIT", "IR artifact exceeds 256 KiB limit"));
        }
        if text.contains('\r') {
            return Err(zero_err(
                "E_IR_FORMAT",
                "IR artifact must use canonical LF line endings",
            ));
        }
        let mut lines = text.split_inclusive('\n');
        let version_line = lines
            .next()
            .ok_or_else(|| zero_err("E_IR_VERSION", "missing IR format version header"))?;
        if version_line != format!("{IR_FORMAT_VERSION}\n") {
            return Err(zero_err(
                "E_IR_VERSION",
                format!("unsupported IR format version (expected {IR_FORMAT_VERSION})"),
            ));
        }
        let model_line = lines
            .next()
            .ok_or_else(|| zero_err("E_IR_VERSION", "missing IR model version header"))?;
        if model_line != format!("model={CORE_MODEL_VERSION}\n") {
            return Err(zero_err(
                "E_IR_VERSION",
                format!("incompatible core model version (expected {CORE_MODEL_VERSION})"),
            ));
        }
        let hash_line = lines
            .next()
            .ok_or_else(|| zero_err("E_IR_HASH", "missing ir_sha256 header"))?;
        let recorded_hash = hash_line
            .strip_prefix("ir_sha256=")
            .and_then(|s| s.strip_suffix('\n'))
            .ok_or_else(|| zero_err("E_IR_HASH", "malformed ir_sha256 header"))?;
        if recorded_hash.len() != 64
            || !recorded_hash
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(zero_err(
                "E_IR_HASH",
                "ir_sha256 must be 64 lowercase hexadecimal characters",
            ));
        }
        let header_len = version_line.len() + model_line.len() + hash_line.len();
        let body = &text[header_len..];
        let actual_hash = sha256_hex(body.as_bytes());
        if actual_hash != recorded_hash {
            return Err(zero_err("E_IR_HASH", "IR artifact SHA-256 hash mismatch"));
        }

        let program = parse_canonical_body(body)?;
        validate_ir(&program, executable)?;
        if program.encode_canonical_body() != body {
            return Err(zero_err(
                "E_IR_FORMAT",
                "IR artifact body is not in canonical form",
            ));
        }
        Ok(program)
    }
}

/// Cursor parser for canonical `.nyir` S-expressions; used by `parse_canonical_body`.
///
/// Topic: canonical typed IR
struct SexpCursor<'a> {
    bytes: &'a [u8],
    src: &'a str,
    pos: usize,
}

impl<'a> SexpCursor<'a> {
    /// Create a cursor positioned at the beginning of a canonical S-expression line.
    ///
    /// Topic: canonical typed IR
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            src,
            pos: 0,
        }
    }

    /// Consume an exact ASCII byte or fail with `E_IR_FORMAT`.
    ///
    /// Topic: canonical typed IR
    fn expect_byte(&mut self, expected: u8) -> Result<(), Diagnostic> {
        if self.bytes.get(self.pos) == Some(&expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(zero_err(
                "E_IR_FORMAT",
                format!("expected '{}' in IR expression", expected as char),
            ))
        }
    }

    /// Peek at the next byte without advancing.
    ///
    /// Topic: canonical typed IR
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    /// Read a non-empty atom terminated by space, `)`, or end-of-input.
    ///
    /// Topic: canonical typed IR
    fn atom(&mut self) -> Result<&'a str, Diagnostic> {
        let start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b' ' || b == b')' || b == b'(' {
                break;
            }
            self.pos += 1;
        }
        if self.pos == start {
            return Err(zero_err("E_IR_FORMAT", "expected IR atom"));
        }
        Ok(&self.src[start..self.pos])
    }

    /// Require that no trailing characters remain in the S-expression line.
    ///
    /// Topic: canonical typed IR
    fn expect_eof(&self) -> Result<(), Diagnostic> {
        if self.pos == self.bytes.len() {
            Ok(())
        } else {
            Err(zero_err(
                "E_IR_FORMAT",
                "unexpected trailing data in IR expression",
            ))
        }
    }

    /// Parse a canonical `true` or `false` Boolean atom; called by `parse_spec` and `parse_expr`.
    ///
    /// Topic: canonical typed IR
    fn parse_bool_atom(&mut self) -> Result<bool, Diagnostic> {
        match self.atom()? {
            "true" => Ok(true),
            "false" => Ok(false),
            _ => Err(zero_err("E_IR_FORMAT", "invalid bool literal")),
        }
    }

    /// Parse a `bin` `IrSpecExpr` node; called by `parse_typed_spec`.
    ///
    /// Topic: canonical typed IR
    fn parse_spec_bin(&mut self, ty: Type, depth: usize) -> Result<IrSpecExpr, Diagnostic> {
        let op = parse_op_tag(self.atom()?)?;
        self.expect_byte(b' ')?;
        let left = self.parse_spec(depth + 1)?;
        self.expect_byte(b' ')?;
        let right = self.parse_spec(depth + 1)?;
        Ok(IrSpecExpr {
            ty,
            kind: IrSpecExprKind::Binary(op, Box::new(left), Box::new(right)),
            span: Span { start: 0, end: 0 },
        })
    }

    /// Parse an `if` `IrSpecExpr` node; called by `parse_typed_spec`.
    ///
    /// Topic: canonical typed IR
    fn parse_spec_if(&mut self, ty: Type, depth: usize) -> Result<IrSpecExpr, Diagnostic> {
        let cond = self.parse_spec(depth + 1)?;
        self.expect_byte(b' ')?;
        let yes = self.parse_spec(depth + 1)?;
        self.expect_byte(b' ')?;
        let no = self.parse_spec(depth + 1)?;
        Ok(IrSpecExpr {
            ty,
            kind: IrSpecExprKind::If(Box::new(cond), Box::new(yes), Box::new(no)),
            span: Span { start: 0, end: 0 },
        })
    }

    /// Parse a type-tagged `IrSpecExpr` node (`var`, `not`, `bin`, `if`); called by `parse_spec`.
    ///
    /// Topic: canonical typed IR
    fn parse_typed_spec(&mut self, head: &str, depth: usize) -> Result<IrSpecExpr, Diagnostic> {
        let (tag, ty_str) = head
            .split_once(':')
            .ok_or_else(|| zero_err("E_IR_FORMAT", "missing type annotation in IR spec"))?;
        let ty = parse_type_tag(ty_str)?;
        let span = Span { start: 0, end: 0 };
        match tag {
            "var" => {
                let idx: usize = self
                    .atom()?
                    .parse()
                    .map_err(|_| zero_err("E_IR_FORMAT", "invalid var index"))?;
                Ok(IrSpecExpr {
                    ty,
                    kind: IrSpecExprKind::Var(idx),
                    span,
                })
            }
            "not" => Ok(IrSpecExpr {
                ty,
                kind: IrSpecExprKind::Not(Box::new(self.parse_spec(depth + 1)?)),
                span,
            }),
            "bin" => self.parse_spec_bin(ty, depth),
            "if" => self.parse_spec_if(ty, depth),
            _ => Err(zero_err("E_IR_FORMAT", "unknown IR spec node")),
        }
    }

    /// Parse a bounded canonical `IrSpecExpr` S-expression.
    ///
    /// Topic: canonical typed IR
    fn parse_spec(&mut self, depth: usize) -> Result<IrSpecExpr, Diagnostic> {
        if depth > MAX_IR_DEPTH {
            return Err(zero_err("E_LIMIT", "IR expression nesting limit exceeded"));
        }
        self.expect_byte(b'(')?;
        let head = self.atom()?;
        self.expect_byte(b' ')?;
        let span = Span { start: 0, end: 0 };
        let expr = match head {
            "nat" => {
                let digits = self.atom()?;
                if !is_canonical_nat(digits) {
                    return Err(zero_err("E_IR_FORMAT", "invalid canonical nat literal"));
                }
                IrSpecExpr {
                    ty: Type::U64,
                    kind: IrSpecExprKind::Nat(digits.to_owned()),
                    span,
                }
            }
            "bool" => IrSpecExpr {
                ty: Type::Bool,
                kind: IrSpecExprKind::Bool(self.parse_bool_atom()?),
                span,
            },
            _ => self.parse_typed_spec(head, depth)?,
        };
        self.expect_byte(b')')?;
        Ok(expr)
    }

    /// Parse a `bin` `IrExpr` node; called by `parse_typed_expr`.
    ///
    /// Topic: canonical typed IR
    fn parse_expr_bin(&mut self, ty: Type, depth: usize) -> Result<IrExpr, Diagnostic> {
        let op = parse_op_tag(self.atom()?)?;
        self.expect_byte(b' ')?;
        let left = self.parse_expr(depth + 1)?;
        self.expect_byte(b' ')?;
        let right = self.parse_expr(depth + 1)?;
        Ok(IrExpr {
            ty,
            kind: IrExprKind::Binary(op, Box::new(left), Box::new(right)),
            span: Span { start: 0, end: 0 },
        })
    }

    /// Parse an `if` `IrExpr` node; called by `parse_typed_expr`.
    ///
    /// Topic: canonical typed IR
    fn parse_expr_if(&mut self, ty: Type, depth: usize) -> Result<IrExpr, Diagnostic> {
        let cond = self.parse_expr(depth + 1)?;
        self.expect_byte(b' ')?;
        let yes = self.parse_expr(depth + 1)?;
        self.expect_byte(b' ')?;
        let no = self.parse_expr(depth + 1)?;
        Ok(IrExpr {
            ty,
            kind: IrExprKind::If(Box::new(cond), Box::new(yes), Box::new(no)),
            span: Span { start: 0, end: 0 },
        })
    }

    /// Parse a `let` `IrExpr` node; called by `parse_typed_expr`.
    ///
    /// Topic: canonical typed IR
    fn parse_expr_let(&mut self, ty: Type, depth: usize) -> Result<IrExpr, Diagnostic> {
        let value = self.parse_expr(depth + 1)?;
        self.expect_byte(b' ')?;
        let body = self.parse_expr(depth + 1)?;
        Ok(IrExpr {
            ty,
            kind: IrExprKind::Let {
                value: Box::new(value),
                body: Box::new(body),
            },
            span: Span { start: 0, end: 0 },
        })
    }

    /// Parse a `call` `IrExpr` node and its argument list; called by `parse_typed_expr`.
    ///
    /// Topic: canonical typed IR
    fn parse_expr_call(&mut self, ty: Type, depth: usize) -> Result<IrExpr, Diagnostic> {
        let callee: FuncId = self
            .atom()?
            .parse()
            .map_err(|_| zero_err("E_IR_FORMAT", "invalid call target id"))?;
        self.expect_byte(b' ')?;
        self.expect_byte(b'(')?;
        let mut args = Vec::new();
        if self.peek() != Some(b')') {
            loop {
                args.push(self.parse_expr(depth + 1)?);
                if self.peek() == Some(b')') {
                    break;
                }
                self.expect_byte(b' ')?;
            }
        }
        self.expect_byte(b')')?;
        Ok(IrExpr {
            ty,
            kind: IrExprKind::Call { callee, args },
            span: Span { start: 0, end: 0 },
        })
    }

    /// Parse a type-tagged `IrExpr` node (`var`, `not`, `bin`, `if`, `let`, `call`);
    /// called by `parse_expr`.
    ///
    /// Topic: canonical typed IR
    fn parse_typed_expr(&mut self, head: &str, depth: usize) -> Result<IrExpr, Diagnostic> {
        let (tag, ty_str) = head
            .split_once(':')
            .ok_or_else(|| zero_err("E_IR_FORMAT", "missing type annotation in IR expr"))?;
        let ty = parse_type_tag(ty_str)?;
        let span = Span { start: 0, end: 0 };
        match tag {
            "var" => {
                let idx: usize = self
                    .atom()?
                    .parse()
                    .map_err(|_| zero_err("E_IR_FORMAT", "invalid var index"))?;
                Ok(IrExpr {
                    ty,
                    kind: IrExprKind::Var(idx),
                    span,
                })
            }
            "not" => Ok(IrExpr {
                ty,
                kind: IrExprKind::Not(Box::new(self.parse_expr(depth + 1)?)),
                span,
            }),
            "bin" => self.parse_expr_bin(ty, depth),
            "if" => self.parse_expr_if(ty, depth),
            "let" => self.parse_expr_let(ty, depth),
            "call" => self.parse_expr_call(ty, depth),
            _ => Err(zero_err("E_IR_FORMAT", "unknown IR expr node")),
        }
    }

    /// Parse a bounded canonical `IrExpr` S-expression.
    ///
    /// Topic: canonical typed IR
    fn parse_expr(&mut self, depth: usize) -> Result<IrExpr, Diagnostic> {
        if depth > MAX_IR_DEPTH {
            return Err(zero_err("E_LIMIT", "IR expression nesting limit exceeded"));
        }
        self.expect_byte(b'(')?;
        let head = self.atom()?;
        self.expect_byte(b' ')?;
        let span = Span { start: 0, end: 0 };
        let expr = match head {
            "u64" => {
                let n: u64 = self
                    .atom()?
                    .parse()
                    .map_err(|_| zero_err("E_LITERAL", "IR U64 literal out of range"))?;
                IrExpr {
                    ty: Type::U64,
                    kind: IrExprKind::U64(n),
                    span,
                }
            }
            "bool" => IrExpr {
                ty: Type::Bool,
                kind: IrExprKind::Bool(self.parse_bool_atom()?),
                span,
            },
            _ => self.parse_typed_expr(head, depth)?,
        };
        self.expect_byte(b')')?;
        Ok(expr)
    }
}

/// Parse the `main=<id|none>` header line of a canonical `.nyir` body; called by
/// `parse_canonical_body`.
///
/// Topic: canonical typed IR
fn parse_main_header(line: &str) -> Result<Option<FuncId>, Diagnostic> {
    let main_val = line
        .strip_prefix("main=")
        .ok_or_else(|| zero_err("E_IR_FORMAT", "expected main=<id|none>"))?;
    if main_val == "none" {
        return Ok(None);
    }
    main_val
        .parse::<FuncId>()
        .map(Some)
        .map_err(|_| zero_err("E_IR_FORMAT", "invalid main function id"))
}

/// Parse a single `fn <id> <name> (<params>) -> <ret>` header line; called by
/// `parse_ir_function`.
///
/// Topic: canonical typed IR
fn parse_ir_fn_header(header: &str) -> Result<(FuncId, String, Vec<Type>, Type), Diagnostic> {
    let rest = header
        .strip_prefix("fn ")
        .ok_or_else(|| zero_err("E_IR_FORMAT", "expected function header line"))?;
    let mut parts = rest.splitn(3, ' ');
    let id: FuncId = parts
        .next()
        .ok_or_else(|| zero_err("E_IR_FORMAT", "missing function id"))?
        .parse()
        .map_err(|_| zero_err("E_IR_FORMAT", "invalid function id"))?;
    let name = parts
        .next()
        .ok_or_else(|| zero_err("E_IR_FORMAT", "missing function name"))?
        .to_owned();
    let sig = parts
        .next()
        .ok_or_else(|| zero_err("E_IR_FORMAT", "missing function signature"))?;
    let (params_part, ret_part) = sig
        .split_once(" -> ")
        .ok_or_else(|| zero_err("E_IR_FORMAT", "malformed function signature"))?;
    let params_inner = params_part
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| zero_err("E_IR_FORMAT", "malformed parameter type list"))?;
    let mut params = Vec::new();
    if !params_inner.is_empty() {
        for ty_str in params_inner.split(',') {
            params.push(parse_type_tag(ty_str)?);
        }
    }
    Ok((id, name, params, parse_type_tag(ret_part)?))
}

/// Parse one complete four-line function record (`fn`, `pre`, `post`, `body`);
/// called by `parse_canonical_body`.
///
/// Topic: canonical typed IR
fn parse_ir_function<'a>(
    header: &str,
    lines: &mut impl Iterator<Item = &'a str>,
) -> Result<IrFunction, Diagnostic> {
    let (id, name, params, result) = parse_ir_fn_header(header)?;
    let pre_line = lines
        .next()
        .and_then(|l| l.strip_prefix("pre "))
        .ok_or_else(|| zero_err("E_IR_FORMAT", "missing pre line for IR function"))?;
    let mut pre_cursor = SexpCursor::new(pre_line);
    let requires = pre_cursor.parse_spec(0)?;
    pre_cursor.expect_eof()?;

    let post_line = lines
        .next()
        .and_then(|l| l.strip_prefix("post "))
        .ok_or_else(|| zero_err("E_IR_FORMAT", "missing post line for IR function"))?;
    let mut post_cursor = SexpCursor::new(post_line);
    let ensures = post_cursor.parse_spec(0)?;
    post_cursor.expect_eof()?;

    let body_line = lines
        .next()
        .and_then(|l| l.strip_prefix("body "))
        .ok_or_else(|| zero_err("E_IR_FORMAT", "missing body line for IR function"))?;
    let mut body_cursor = SexpCursor::new(body_line);
    let body = body_cursor.parse_expr(0)?;
    body_cursor.expect_eof()?;

    Ok(IrFunction {
        id,
        name,
        span: Span { start: 0, end: 0 },
        params,
        result,
        requires,
        ensures,
        body,
    })
}

/// Parse the canonical body section of a `.nyir` artifact; called by
/// `IrProgram::parse_and_validate_artifact`.
///
/// Topic: canonical typed IR
fn parse_canonical_body(body: &str) -> Result<IrProgram, Diagnostic> {
    if !body.ends_with('\n') {
        return Err(zero_err("E_IR_FORMAT", "IR body must terminate with LF"));
    }
    let mut lines = body.lines();
    let main_line = lines
        .next()
        .ok_or_else(|| zero_err("E_IR_FORMAT", "missing main entry declaration"))?;
    let main = parse_main_header(main_line)?;

    let mut functions = Vec::new();
    while let Some(header) = lines.next() {
        if functions.len() >= MAX_IR_FUNCTIONS {
            return Err(zero_err("E_LIMIT", "IR function count limit exceeded"));
        }
        functions.push(parse_ir_function(header, &mut lines)?);
    }
    Ok(IrProgram { functions, main })
}

/// Validate a contract conditional node and verify matching branch types;
/// called by `validate_spec_expr`.
///
/// Topic: canonical typed IR
fn validate_spec_if(
    cond: &IrSpecExpr,
    yes: &IrSpecExpr,
    no: &IrSpecExpr,
    env: &[Type],
    depth: usize,
) -> Result<Type, Diagnostic> {
    validate_spec_expr(cond, env, depth + 1)?;
    if cond.ty != Type::Bool {
        return Err(Diagnostic::new(
            "E_TYPE",
            cond.span,
            "contract condition requires Bool",
        ));
    }
    validate_spec_expr(yes, env, depth + 1)?;
    validate_spec_expr(no, env, depth + 1)?;
    if yes.ty != no.ty {
        return Err(Diagnostic::new(
            "E_TYPE",
            no.span,
            "contract conditional branches have mismatched types",
        ));
    }
    Ok(yes.ty)
}

/// Independently validate an `IrSpecExpr` against `env` (checking types, de Bruijn
/// bounds, canonical natural literals, and nesting depth); called by `validate_ir`.
///
/// Topic: canonical typed IR
fn validate_spec_expr(expr: &IrSpecExpr, env: &[Type], depth: usize) -> Result<(), Diagnostic> {
    if depth > MAX_IR_DEPTH {
        return Err(Diagnostic::new(
            "E_LIMIT",
            expr.span,
            "contract IR nesting limit exceeded",
        ));
    }
    let expected = match &expr.kind {
        IrSpecExprKind::Nat(digits) => {
            if !is_canonical_nat(digits) {
                return Err(Diagnostic::new(
                    "E_IR_INVALID",
                    expr.span,
                    "non-canonical contract nat literal",
                ));
            }
            Type::U64
        }
        IrSpecExprKind::Bool(_) => Type::Bool,
        IrSpecExprKind::Var(idx) => *env.get(*idx).ok_or_else(|| {
            Diagnostic::new(
                "E_IR_INVALID",
                expr.span,
                format!("out-of-bounds contract variable index {idx}"),
            )
        })?,
        IrSpecExprKind::Not(inner) => {
            validate_spec_expr(inner, env, depth + 1)?;
            if inner.ty != Type::Bool {
                return Err(Diagnostic::new(
                    "E_TYPE",
                    inner.span,
                    "contract negation requires Bool",
                ));
            }
            Type::Bool
        }
        IrSpecExprKind::Binary(op, left, right) => {
            validate_spec_expr(left, env, depth + 1)?;
            validate_spec_expr(right, env, depth + 1)?;
            binary_result_type(*op, left.ty, right.ty).ok_or_else(|| {
                Diagnostic::new(
                    "E_TYPE",
                    expr.span,
                    "invalid operand types for contract operator",
                )
            })?
        }
        IrSpecExprKind::If(cond, yes, no) => validate_spec_if(cond, yes, no, env, depth)?,
    };
    if expr.ty != expected {
        return Err(Diagnostic::new(
            "E_IR_INVALID",
            expr.span,
            format!(
                "contract IR type tag mismatch: expected {expected:?}, stored {:?}",
                expr.ty
            ),
        ));
    }
    Ok(())
}

/// Validate an executable IR conditional node; called by `validate_ir_expr`.
///
/// Topic: canonical typed IR
fn validate_ir_if(
    cond: &IrExpr,
    yes: &IrExpr,
    no: &IrExpr,
    env: &[Type],
    earlier: &[IrFunction],
    caller_id: FuncId,
    depth: usize,
) -> Result<Type, Diagnostic> {
    validate_ir_expr(cond, env, earlier, caller_id, depth + 1)?;
    if cond.ty != Type::Bool {
        return Err(Diagnostic::new(
            "E_TYPE",
            cond.span,
            "conditional requires Bool",
        ));
    }
    validate_ir_expr(yes, env, earlier, caller_id, depth + 1)?;
    validate_ir_expr(no, env, earlier, caller_id, depth + 1)?;
    if yes.ty != no.ty {
        return Err(Diagnostic::new(
            "E_TYPE",
            no.span,
            "conditional branches have mismatched types",
        ));
    }
    Ok(yes.ty)
}

/// Validate an executable IR function call against topological order, arity, and
/// parameter types; called by `validate_ir_expr`.
///
/// Topic: canonical typed IR
fn validate_ir_call(
    callee: FuncId,
    args: &[IrExpr],
    span: Span,
    env: &[Type],
    earlier: &[IrFunction],
    caller_id: FuncId,
    depth: usize,
) -> Result<Type, Diagnostic> {
    if callee >= caller_id {
        return Err(Diagnostic::new(
            "E_RECURSION",
            span,
            format!("call target {callee} violates strict topological order (< {caller_id})"),
        ));
    }
    let target = &earlier[callee];
    if args.len() != target.params.len() {
        return Err(Diagnostic::new(
            "E_ARITY",
            span,
            "wrong number of arguments in IR call",
        ));
    }
    for (arg, expected_ty) in args.iter().zip(&target.params) {
        validate_ir_expr(arg, env, earlier, caller_id, depth + 1)?;
        if arg.ty != *expected_ty {
            return Err(Diagnostic::new(
                "E_TYPE",
                arg.span,
                format!("expected {expected_ty:?}, found {:?}", arg.ty),
            ));
        }
    }
    Ok(target.result)
}

/// Validate an executable IR `let` binding node; called by `validate_ir_expr`.
///
/// Topic: canonical typed IR
fn validate_ir_let(
    value: &IrExpr,
    body: &IrExpr,
    env: &[Type],
    earlier: &[IrFunction],
    caller_id: FuncId,
    depth: usize,
) -> Result<Type, Diagnostic> {
    validate_ir_expr(value, env, earlier, caller_id, depth + 1)?;
    let mut next_env = Vec::with_capacity(env.len() + 1);
    next_env.push(value.ty);
    next_env.extend_from_slice(env);
    validate_ir_expr(body, &next_env, earlier, caller_id, depth + 1)?;
    Ok(body.ty)
}

/// Independently validate an `IrExpr` against `env` and earlier function signatures
/// (`callee < caller_id`), checking types, de Bruijn bounds, arity, and acyclicity;
/// called by `validate_ir`.
///
/// Topic: canonical typed IR
fn validate_ir_expr(
    expr: &IrExpr,
    env: &[Type],
    earlier: &[IrFunction],
    caller_id: FuncId,
    depth: usize,
) -> Result<(), Diagnostic> {
    if depth > MAX_IR_DEPTH {
        return Err(Diagnostic::new(
            "E_LIMIT",
            expr.span,
            "IR expression nesting limit exceeded",
        ));
    }
    let expected = match &expr.kind {
        IrExprKind::U64(_) => Type::U64,
        IrExprKind::Bool(_) => Type::Bool,
        IrExprKind::Var(idx) => *env.get(*idx).ok_or_else(|| {
            Diagnostic::new(
                "E_IR_INVALID",
                expr.span,
                format!("out-of-bounds IR variable index {idx}"),
            )
        })?,
        IrExprKind::Not(inner) => {
            validate_ir_expr(inner, env, earlier, caller_id, depth + 1)?;
            if inner.ty != Type::Bool {
                return Err(Diagnostic::new(
                    "E_TYPE",
                    inner.span,
                    "negation requires Bool",
                ));
            }
            Type::Bool
        }
        IrExprKind::Binary(op, left, right) => {
            validate_ir_expr(left, env, earlier, caller_id, depth + 1)?;
            validate_ir_expr(right, env, earlier, caller_id, depth + 1)?;
            binary_result_type(*op, left.ty, right.ty).ok_or_else(|| {
                Diagnostic::new("E_TYPE", expr.span, "invalid operand types for operator")
            })?
        }
        IrExprKind::If(cond, yes, no) => {
            validate_ir_if(cond, yes, no, env, earlier, caller_id, depth)?
        }
        IrExprKind::Let { value, body } => {
            validate_ir_let(value, body, env, earlier, caller_id, depth)?
        }
        IrExprKind::Call { callee, args } => {
            validate_ir_call(*callee, args, expr.span, env, earlier, caller_id, depth)?
        }
    };
    if expr.ty != expected {
        return Err(Diagnostic::new(
            "E_IR_INVALID",
            expr.span,
            format!(
                "IR type tag mismatch: expected {expected:?}, stored {:?}",
                expr.ty
            ),
        ));
    }
    Ok(())
}

/// Independently validate all structural, naming, typing, contract, entry-point,
/// and topological acyclicity invariants of a canonical `IrProgram`.
///
/// Topic: canonical typed IR
pub fn validate_ir(program: &IrProgram, executable: bool) -> Result<(), Diagnostic> {
    if program.functions.len() > MAX_IR_FUNCTIONS {
        return Err(zero_err("E_LIMIT", "IR function count limit exceeded"));
    }
    let mut seen_names = BTreeSet::new();
    let mut discovered_main: Option<FuncId> = None;
    for (idx, func) in program.functions.iter().enumerate() {
        if func.id != idx {
            return Err(Diagnostic::new(
                "E_IR_INVALID",
                func.span,
                format!(
                    "function id {} does not match canonical index {idx}",
                    func.id
                ),
            ));
        }
        if !is_valid_func_name(&func.name) {
            return Err(Diagnostic::new(
                "E_IR_INVALID",
                func.span,
                format!("invalid function identifier '{}'", func.name),
            ));
        }
        if !seen_names.insert(func.name.as_str()) {
            return Err(Diagnostic::new(
                "E_DUPLICATE",
                func.span,
                format!("duplicate function {}", func.name),
            ));
        }
        if func.name == "main" {
            if executable && !func.params.is_empty() {
                return Err(Diagnostic::new(
                    "E_MAIN",
                    func.span,
                    "main must take zero arguments",
                ));
            }
            discovered_main = Some(idx);
        }
        let rev_params: Vec<Type> = func.params.iter().rev().copied().collect();
        validate_spec_expr(&func.requires, &rev_params, 0)?;
        if func.requires.ty != Type::Bool {
            return Err(Diagnostic::new(
                "E_TYPE",
                func.requires.span,
                "requires contract must have Bool type",
            ));
        }
        let mut post_env = Vec::with_capacity(rev_params.len() + 1);
        post_env.push(func.result);
        post_env.extend_from_slice(&rev_params);
        validate_spec_expr(&func.ensures, &post_env, 0)?;
        if func.ensures.ty != Type::Bool {
            return Err(Diagnostic::new(
                "E_TYPE",
                func.ensures.span,
                "ensures contract must have Bool type",
            ));
        }
        validate_ir_expr(&func.body, &rev_params, &program.functions[..idx], idx, 0)?;
        if func.body.ty != func.result {
            return Err(Diagnostic::new(
                "E_TYPE",
                func.body.span,
                format!(
                    "function body type {:?} does not match declared return type {:?}",
                    func.body.ty, func.result
                ),
            ));
        }
    }
    if program.main != discovered_main {
        return Err(zero_err(
            "E_IR_INVALID",
            "recorded main index does not match program functions",
        ));
    }
    if executable && program.main.is_none() {
        return Err(zero_err("E_MAIN", "missing main function"));
    }
    Ok(())
}

/// Lower a contract conditional AST node into an `IrSpecExpr::If`, forbidding
/// branch-local `let` bindings; called by `lower_spec_expr`.
///
/// Topic: canonical typed IR
fn lower_spec_if(
    cond: &Expr,
    yes: &Block,
    no: &Block,
    span: Span,
    env: &[(String, Type)],
) -> Result<IrSpecExpr, Diagnostic> {
    if !yes.bindings.is_empty() || !no.bindings.is_empty() {
        return Err(Diagnostic::new(
            "E_UNSUPPORTED",
            span,
            "contract-local bindings are unsupported",
        ));
    }
    let cond = lower_spec_expr(cond, env)?;
    if cond.ty != Type::Bool {
        return Err(Diagnostic::new(
            "E_TYPE",
            cond.span,
            format!("expected Bool, found {:?}", cond.ty),
        ));
    }
    let yes = lower_spec_expr(&yes.result, env)?;
    let no = lower_spec_expr(&no.result, env)?;
    if yes.ty != no.ty {
        return Err(Diagnostic::new(
            "E_TYPE",
            no.span,
            format!("expected {:?}, found {:?}", yes.ty, no.ty),
        ));
    }
    Ok(IrSpecExpr {
        ty: yes.ty,
        kind: IrSpecExprKind::If(Box::new(cond), Box::new(yes), Box::new(no)),
        span,
    })
}

/// Lower a validated contract AST expression into a typed de Bruijn `IrSpecExpr`;
/// called by `lower_program_to_ir`.
///
/// Topic: canonical typed IR
fn lower_spec_expr(expr: &Expr, env: &[(String, Type)]) -> Result<IrSpecExpr, Diagnostic> {
    match &expr.kind {
        ExprKind::Number(n) => Ok(IrSpecExpr {
            ty: Type::U64,
            kind: IrSpecExprKind::Nat(n.to_string()),
            span: expr.span,
        }),
        ExprKind::BigNumber(digits) => {
            if !is_canonical_nat(digits) {
                return Err(Diagnostic::new(
                    "E_LITERAL",
                    expr.span,
                    "invalid contract natural literal",
                ));
            }
            Ok(IrSpecExpr {
                ty: Type::U64,
                kind: IrSpecExprKind::Nat(digits.clone()),
                span: expr.span,
            })
        }
        ExprKind::Bool(b) => Ok(IrSpecExpr {
            ty: Type::Bool,
            kind: IrSpecExprKind::Bool(*b),
            span: expr.span,
        }),
        ExprKind::Name(name) => {
            let (idx, (_, ty)) = env
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == name)
                .ok_or_else(|| {
                    Diagnostic::new("E_NAME", expr.span, format!("unknown binding {name}"))
                })?;
            Ok(IrSpecExpr {
                ty: *ty,
                kind: IrSpecExprKind::Var(idx),
                span: expr.span,
            })
        }
        ExprKind::Not(inner) => {
            let inner = lower_spec_expr(inner, env)?;
            if inner.ty != Type::Bool {
                return Err(Diagnostic::new(
                    "E_TYPE",
                    inner.span,
                    format!("expected Bool, found {:?}", inner.ty),
                ));
            }
            Ok(IrSpecExpr {
                ty: Type::Bool,
                kind: IrSpecExprKind::Not(Box::new(inner)),
                span: expr.span,
            })
        }
        ExprKind::Binary(op, left, right) => {
            let left = lower_spec_expr(left, env)?;
            let right = lower_spec_expr(right, env)?;
            let ty = binary_result_type(*op, left.ty, right.ty).ok_or_else(|| {
                Diagnostic::new("E_TYPE", expr.span, "invalid operand types for operator")
            })?;
            Ok(IrSpecExpr {
                ty,
                kind: IrSpecExprKind::Binary(*op, Box::new(left), Box::new(right)),
                span: expr.span,
            })
        }
        ExprKind::If(cond, yes, no) => lower_spec_if(cond, yes, no, expr.span, env),
        ExprKind::Call(_, _) => Err(Diagnostic::new(
            "E_UNSUPPORTED",
            expr.span,
            "calls in contracts are unsupported",
        )),
    }
}

/// Lower and independently validate a single `requires` or `ensures` contract
/// AST expression into canonical typed `IrSpecExpr` form using M1's contract
/// typing and structural rules; called by proof adapters (`niyam-proof`).
///
/// Topic: canonical typed IR
pub fn check_contract_expr(
    expr: &Expr,
    params: &[(String, Type)],
    allow_result: Option<Type>,
) -> Result<IrSpecExpr, Diagnostic> {
    let mut env: Vec<(String, Type)> =
        Vec::with_capacity(params.len() + usize::from(allow_result.is_some()));
    if let Some(res_ty) = allow_result {
        env.push(("result".to_owned(), res_ty));
    }
    env.extend(params.iter().rev().cloned());
    let ir = lower_spec_expr(expr, &env)?;
    let tys: Vec<Type> = env.iter().map(|(_, ty)| *ty).collect();
    validate_spec_expr(&ir, &tys, 0)?;
    if ir.ty != Type::Bool {
        return Err(Diagnostic::new(
            "E_TYPE",
            expr.span,
            format!("contract must have type Bool, found {:?}", ir.ty),
        ));
    }
    Ok(ir)
}

/// Lower a validated executable AST block into nested de Bruijn `IrExpr::Let` nodes;
/// called by `lower_ir_expr` and `lower_program_to_ir`.
///
/// Topic: canonical typed IR
fn lower_block(
    block: &Block,
    env: &[(String, Type)],
    id_map: &BTreeMap<&str, (FuncId, &Function)>,
) -> Result<IrExpr, Diagnostic> {
    let mut locals = env.to_vec();
    let mut init_exprs = Vec::with_capacity(block.bindings.len());
    for (name, _, expr) in &block.bindings {
        let lowered = lower_ir_expr(expr, &locals, id_map)?;
        locals.insert(0, (name.clone(), lowered.ty));
        init_exprs.push(lowered);
    }
    let mut body = lower_ir_expr(&block.result, &locals, id_map)?;
    for value in init_exprs.into_iter().rev() {
        let span = Span {
            start: value.span.start,
            end: body.span.end,
        };
        let ty = body.ty;
        body = IrExpr {
            ty,
            kind: IrExprKind::Let {
                value: Box::new(value),
                body: Box::new(body),
            },
            span,
        };
    }
    Ok(body)
}

/// Lower a validated executable AST expression into a typed de Bruijn `IrExpr`;
/// called by `lower_block`.
///
/// Topic: canonical typed IR
fn lower_ir_expr(
    expr: &Expr,
    env: &[(String, Type)],
    id_map: &BTreeMap<&str, (FuncId, &Function)>,
) -> Result<IrExpr, Diagnostic> {
    match &expr.kind {
        ExprKind::Number(n) => Ok(IrExpr {
            ty: Type::U64,
            kind: IrExprKind::U64(*n),
            span: expr.span,
        }),
        ExprKind::BigNumber(_) => Err(Diagnostic::new(
            "E_LITERAL",
            expr.span,
            "integer literal exceeds U64",
        )),
        ExprKind::Bool(b) => Ok(IrExpr {
            ty: Type::Bool,
            kind: IrExprKind::Bool(*b),
            span: expr.span,
        }),
        ExprKind::Name(name) => {
            let (idx, (_, ty)) = env
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == name)
                .ok_or_else(|| {
                    Diagnostic::new("E_NAME", expr.span, format!("unknown binding {name}"))
                })?;
            Ok(IrExpr {
                ty: *ty,
                kind: IrExprKind::Var(idx),
                span: expr.span,
            })
        }
        ExprKind::Not(inner) => {
            let inner = lower_ir_expr(inner, env, id_map)?;
            Ok(IrExpr {
                ty: Type::Bool,
                kind: IrExprKind::Not(Box::new(inner)),
                span: expr.span,
            })
        }
        ExprKind::Binary(op, left, right) => {
            let left = lower_ir_expr(left, env, id_map)?;
            let right = lower_ir_expr(right, env, id_map)?;
            let ty = binary_result_type(*op, left.ty, right.ty).ok_or_else(|| {
                Diagnostic::new("E_TYPE", expr.span, "invalid operand types for operator")
            })?;
            Ok(IrExpr {
                ty,
                kind: IrExprKind::Binary(*op, Box::new(left), Box::new(right)),
                span: expr.span,
            })
        }
        ExprKind::If(cond, yes, no) => {
            let cond = lower_ir_expr(cond, env, id_map)?;
            let yes = lower_block(yes, env, id_map)?;
            let no = lower_block(no, env, id_map)?;
            Ok(IrExpr {
                ty: yes.ty,
                kind: IrExprKind::If(Box::new(cond), Box::new(yes), Box::new(no)),
                span: expr.span,
            })
        }
        ExprKind::Call(name, args) => {
            let (callee, target) = id_map.get(name.as_str()).copied().ok_or_else(|| {
                Diagnostic::new("E_NAME", expr.span, format!("unknown function {name}"))
            })?;
            let mut lowered_args = Vec::with_capacity(args.len());
            for arg in args {
                lowered_args.push(lower_ir_expr(arg, env, id_map)?);
            }
            Ok(IrExpr {
                ty: target.result,
                kind: IrExprKind::Call {
                    callee,
                    args: lowered_args,
                },
                span: expr.span,
            })
        }
    }
}

/// Compute the deterministic canonical topological function order (callees strictly
/// before callers, ties broken lexicographically by ASCII name); called by
/// `lower_program_to_ir`.
///
/// Topic: canonical typed IR
fn canonical_topological_order<'a>(
    program: &'a Program,
    edges: &BTreeMap<String, BTreeSet<String>>,
) -> Result<Vec<&'a Function>, Diagnostic> {
    let by_name: BTreeMap<&str, &Function> = program
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let mut remaining_deps: BTreeMap<&str, usize> = BTreeMap::new();
    let mut reverse_edges: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for f in &program.functions {
        let callees = &edges[&f.name];
        remaining_deps.insert(f.name.as_str(), callees.len());
        for callee in callees {
            reverse_edges
                .entry(callee.as_str())
                .or_default()
                .push(f.name.as_str());
        }
    }
    let mut ready: BTreeSet<&str> = remaining_deps
        .iter()
        .filter_map(|(&name, &deg)| (deg == 0).then_some(name))
        .collect();
    let mut ordered = Vec::with_capacity(program.functions.len());
    while let Some(name) = ready.pop_first() {
        ordered.push(by_name[name]);
        if let Some(callers) = reverse_edges.get(name) {
            for &caller in callers {
                let deg = remaining_deps.get_mut(caller).ok_or_else(|| {
                    zero_err("E_IR_INVALID", "internal topological state mismatch")
                })?;
                *deg = deg.checked_sub(1).ok_or_else(|| {
                    zero_err("E_IR_INVALID", "internal topological degree underflow")
                })?;
                if *deg == 0 {
                    ready.insert(caller);
                }
            }
        }
    }
    if ordered.len() != program.functions.len() {
        let cyclic = program
            .functions
            .iter()
            .find(|f| remaining_deps[f.name.as_str()] > 0)
            .map_or(Span { start: 0, end: 0 }, |f| f.span);
        return Err(Diagnostic::new(
            "E_RECURSION",
            cyclic,
            "call cycle detected during canonical IR ordering",
        ));
    }
    Ok(ordered)
}

/// Lower a statically checked AST `Program` into a validated canonical `IrProgram`;
/// called by `crate::check`.
///
/// Topic: canonical typed IR
pub(crate) fn lower_program_to_ir(
    program: &Program,
    edges: &BTreeMap<String, BTreeSet<String>>,
    executable: bool,
) -> Result<IrProgram, Diagnostic> {
    if program.functions.len() > MAX_IR_FUNCTIONS {
        return Err(zero_err("E_LIMIT", "function count exceeds IR limit"));
    }
    let ordered = canonical_topological_order(program, edges)?;
    let id_map: BTreeMap<&str, (FuncId, &Function)> = ordered
        .iter()
        .enumerate()
        .map(|(id, f)| (f.name.as_str(), (id, *f)))
        .collect();
    let mut main = None;
    let mut functions = Vec::with_capacity(ordered.len());
    for (id, func) in ordered.into_iter().enumerate() {
        if func.name == "main" {
            main = Some(id);
        }
        let rev_env: Vec<(String, Type)> = func
            .params
            .iter()
            .rev()
            .map(|(n, _, ty)| (n.clone(), *ty))
            .collect();
        let default_true = IrSpecExpr {
            ty: Type::Bool,
            kind: IrSpecExprKind::Bool(true),
            span: func.span,
        };
        let requires = match &func.requires {
            Some(pre) => lower_spec_expr(pre, &rev_env)?,
            None => default_true.clone(),
        };
        let mut post_env = Vec::with_capacity(rev_env.len() + 1);
        post_env.push(("result".to_owned(), func.result));
        post_env.extend(rev_env.iter().cloned());
        let ensures = match &func.ensures {
            Some(post) => lower_spec_expr(post, &post_env)?,
            None => default_true,
        };
        let body = lower_block(&func.body, &rev_env, &id_map)?;
        functions.push(IrFunction {
            id,
            name: func.name.clone(),
            span: func.span,
            params: func.params.iter().map(|(_, _, ty)| *ty).collect(),
            result: func.result,
            requires,
            ensures,
            body,
        });
    }
    let ir = IrProgram { functions, main };
    validate_ir(&ir, executable)?;
    Ok(ir)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify canonical topological ordering produces identical IR and SHA-256
    /// regardless of source function declaration order, and round-trips cleanly.
    ///
    /// Topic: tests
    #[test]
    fn canonical_ir_order_independence_and_roundtrip() {
        let a = "fn main() -> U64 { outer(3) }
                 fn inner(x: U64) -> U64 requires x < 18446744073709551616 ensures result == x + 1 { x + 1 }
                 fn outer(y: U64) -> U64 requires y <= 10 ensures result == y + 2 { inner(inner(y)) }";
        let b = "fn outer(z: U64) -> U64 requires z <= 10 ensures result == z + 2 { inner(inner(z)) }
                 fn inner(w: U64) -> U64 requires w < 18446744073709551616 ensures result == w + 1 { w + 1 }
                 fn main() -> U64 { outer(3) }";
        let checked_a = crate::check(niyam_syntax::parse(a).unwrap(), true).unwrap();
        let checked_b = crate::check(niyam_syntax::parse(b).unwrap(), true).unwrap();
        assert_eq!(checked_a.ir().sha256_hex(), checked_b.ir().sha256_hex());
        assert_eq!(
            checked_a.ir().encode_artifact(),
            checked_b.ir().encode_artifact()
        );
        // Verify topological order: inner (0) < outer (1) < main (2).
        let names: Vec<&str> = checked_a
            .ir()
            .functions
            .iter()
            .map(|f| f.name.as_str())
            .collect();
        assert_eq!(names, vec!["inner", "outer", "main"]);
        // Artifact parses and validates back identically.
        let artifact = checked_a.ir().encode_artifact();
        let reparsed = IrProgram::parse_and_validate_artifact(&artifact, true).unwrap();
        assert_eq!(reparsed.encode_artifact(), artifact);
    }

    /// Verify malformed artifacts, version/model mismatches, hash mismatches,
    /// non-canonical encodings, and ill-typed/cyclic IR all fail closed.
    ///
    /// Topic: tests
    #[test]
    fn ir_artifact_rejects_version_hash_and_malformed_inputs() {
        let src = "fn add1(x: U64) -> U64 requires x < 10 ensures result == x + 1 { x + 1 }
                   fn main() -> U64 { add1(4) }";
        let ir = crate::check(niyam_syntax::parse(src).unwrap(), true)
            .unwrap()
            .ir()
            .clone();
        let valid = ir.encode_artifact();
        assert!(IrProgram::parse_and_validate_artifact(&valid, true).is_ok());

        // Wrong format version.
        let bad_ver = valid.replacen("niyam-ir-v1", "niyam-ir-v0", 1);
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&bad_ver, true)
                .unwrap_err()
                .code,
            "E_IR_VERSION"
        );
        // Wrong model version.
        let bad_model = valid.replacen("model=core-model-v1", "model=core-model-v0", 1);
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&bad_model, true)
                .unwrap_err()
                .code,
            "E_IR_VERSION"
        );
        // Corrupted body without updating hash.
        let bad_hash = valid.replace("(u64 4)", "(u64 5)");
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&bad_hash, true)
                .unwrap_err()
                .code,
            "E_IR_HASH"
        );
        // Forged hash over an ill-typed IR body (U64 function returning Bool).
        let mut forged_body = ir.encode_canonical_body().replace("(u64 4)", "(bool true)");
        let forged_hash = sha256_hex(forged_body.as_bytes());
        let forged = format!(
            "{IR_FORMAT_VERSION}\nmodel={CORE_MODEL_VERSION}\nir_sha256={forged_hash}\n{forged_body}"
        );
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&forged, true)
                .unwrap_err()
                .code,
            "E_TYPE"
        );
        // Forged hash over cyclic call target (fn 0 calling fn 0).
        forged_body = "main=0\nfn 0 main () -> U64\npre (bool true)\npost (bool true)\nbody (call:U64 0 ())\n".to_owned();
        let cyclic_hash = sha256_hex(forged_body.as_bytes());
        let cyclic = format!(
            "{IR_FORMAT_VERSION}\nmodel={CORE_MODEL_VERSION}\nir_sha256={cyclic_hash}\n{forged_body}"
        );
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&cyclic, true)
                .unwrap_err()
                .code,
            "E_RECURSION"
        );
        // CRLF rejected as non-canonical.
        let crlf = valid.replace('\n', "\r\n");
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&crlf, true)
                .unwrap_err()
                .code,
            "E_IR_FORMAT"
        );
        // Oversized artifact fails with E_LIMIT.
        let oversized = "a".repeat(MAX_IR_BYTES + 1);
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&oversized, true)
                .unwrap_err()
                .code,
            "E_LIMIT"
        );
        // Library mode succeeds without main; executable mode rejects library IR.
        let lib = "fn id(x: U64) -> U64 { x }";
        let lib_ir = crate::check(niyam_syntax::parse(lib).unwrap(), false)
            .unwrap()
            .ir()
            .clone();
        let lib_art = lib_ir.encode_artifact();
        assert!(IrProgram::parse_and_validate_artifact(&lib_art, false).is_ok());
        assert_eq!(
            IrProgram::parse_and_validate_artifact(&lib_art, true)
                .unwrap_err()
                .code,
            "E_MAIN"
        );
    }
}
