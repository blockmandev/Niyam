//! Span-aware lexer and parser for the Niyam v0.1 deterministic language and contracts.
use std::fmt;

/// Byte range `[start, end)` inside a UTF-8 source string for diagnostics.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// Structured error carrying a stable diagnostic code, source span, and message.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
}
impl Diagnostic {
    /// Construct a diagnostic with a stable error code, byte span, and explanation.
    ///
    /// Topic: syntax AST and diagnostics
    pub fn new(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Self {
            code,
            span,
            message: message.into(),
        }
    }
}
impl fmt::Display for Diagnostic {
    /// Format a stable diagnostic code, byte span, and human-readable message.
    ///
    /// Topic: syntax AST and diagnostics
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} at bytes {}..{}: {}",
            self.code, self.span.start, self.span.end, self.message
        )
    }
}
impl std::error::Error for Diagnostic {}

/// Primitive value types admitted in Niyam v0.1.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Type {
    U64,
    Bool,
}

/// Binary operators supported in Niyam v0.1 expressions and contracts.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}
impl Op {
    /// Return operator binding precedence for Pratt parsing in `Parser::expr`.
    ///
    /// Topic: syntax lexer and parser
    fn precedence(self) -> u8 {
        match self {
            Self::Or => 1,
            Self::And => 2,
            Self::Eq | Self::Ne => 3,
            Self::Lt | Self::Le | Self::Gt | Self::Ge => 4,
            Self::Add | Self::Sub => 5,
            Self::Mul | Self::Div | Self::Rem => 6,
        }
    }
}

/// Span-annotated expression node produced by `parse`.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}
/// Expression variants in the Niyam v0.1 surface AST.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Number(u64),
    /// Canonical base-10 non-negative integer literal strictly greater than `u64::MAX`,
    /// admitted only in mathematical contract expressions (`requires`/`ensures`).
    BigNumber(String),
    Bool(bool),
    Name(String),
    Not(Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Block, Block),
    Call(String, Vec<Expr>),
}
/// Immutable local binding sequence followed by a result expression.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub bindings: Vec<(String, Span, Expr)>,
    pub result: Box<Expr>,
}
/// Top-level pure function definition with optional `requires`/`ensures` contracts.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub span: Span,
    pub params: Vec<(String, Span, Type)>,
    pub result: Type,
    pub requires: Option<Expr>,
    pub ensures: Option<Expr>,
    pub body: Block,
}
/// Parsed module consisting of top-level function definitions.
///
/// Topic: syntax AST and diagnostics
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub functions: Vec<Function>,
}

/// Lexical token kinds emitted by `lex` and consumed by `Parser`.
///
/// Topic: syntax lexer and parser
#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    Fn,
    Let,
    If,
    Else,
    True,
    False,
    U64,
    Bool,
    Requires,
    Ensures,
    Ident(String),
    Number(u64),
    BigNumber(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Colon,
    Semi,
    Comma,
    Arrow,
    Assign,
    Not,
    Op(Op),
    End,
}
/// Single lexical token with its source byte span.
///
/// Topic: syntax lexer and parser
#[derive(Clone, Debug)]
struct Token {
    kind: Kind,
    span: Span,
}

/// Maximum accepted source file size in bytes.
///
/// Topic: syntax lexer and parser
const MAX_SOURCE: usize = 64 * 1024;
/// Maximum accepted lexical tokens per source unit.
///
/// Topic: syntax lexer and parser
const MAX_TOKENS: usize = 2048;
/// Maximum accepted recursive expression/block nesting depth.
///
/// Topic: syntax lexer and parser
const MAX_NESTING: usize = 48;
/// Maximum canonical decimal digits for unbounded contract integer literals.
///
/// Topic: syntax lexer and parser
const MAX_CONTRACT_DIGITS: usize = 64;

/// Parse a decimal digit sequence into a `U64` token or a bounded canonical
/// natural-number token for mathematical contract expressions; called by `lex`.
///
/// Topic: syntax lexer and parser
fn lex_decimal_literal(raw: &str, span: Span) -> Result<Kind, Diagnostic> {
    let trimmed = raw.trim_start_matches('0');
    let canonical = if trimmed.is_empty() { "0" } else { trimmed };
    if canonical.len() > MAX_CONTRACT_DIGITS {
        return Err(Diagnostic::new(
            "E_LIMIT",
            span,
            "integer literal exceeds 64 decimal digits",
        ));
    }
    match canonical.parse::<u64>() {
        Ok(n) => Ok(Kind::Number(n)),
        Err(_) => Ok(Kind::BigNumber(canonical.to_owned())),
    }
}

/// Advance `i` past ASCII whitespace and `//` line comments; called by `lex`.
///
/// Topic: syntax lexer and parser
fn skip_ws_and_comments(bytes: &[u8], i: &mut usize) {
    while *i < bytes.len() {
        if bytes[*i].is_ascii_whitespace() {
            *i += 1;
        } else if bytes[*i] == b'/' && bytes.get(*i + 1) == Some(&b'/') {
            while *i < bytes.len() && bytes[*i] != b'\n' {
                *i += 1;
            }
        } else {
            break;
        }
    }
}

/// Map an identifier slice to its reserved keyword `Kind` or `Kind::Ident`; called by `lex_token`.
///
/// Topic: syntax lexer and parser
fn lex_keyword(text: &str) -> Kind {
    match text {
        "fn" => Kind::Fn,
        "let" => Kind::Let,
        "if" => Kind::If,
        "else" => Kind::Else,
        "true" => Kind::True,
        "false" => Kind::False,
        "U64" => Kind::U64,
        "Bool" => Kind::Bool,
        "requires" => Kind::Requires,
        "ensures" => Kind::Ensures,
        s => Kind::Ident(s.to_owned()),
    }
}

/// Match a two-byte operator or arrow token starting at `c` and `next`; called by `lex_token`.
///
/// Topic: syntax lexer and parser
fn lex_two_char_op(c: u8, next: Option<u8>) -> Option<Kind> {
    let second = next?;
    let pairs: &[(u8, u8, Kind)] = &[
        (b'-', b'>', Kind::Arrow),
        (b'=', b'=', Kind::Op(Op::Eq)),
        (b'!', b'=', Kind::Op(Op::Ne)),
        (b'<', b'=', Kind::Op(Op::Le)),
        (b'>', b'=', Kind::Op(Op::Ge)),
        (b'&', b'&', Kind::Op(Op::And)),
        (b'|', b'|', Kind::Op(Op::Or)),
    ];
    pairs
        .iter()
        .find(|(a, b, _)| *a == c && *b == second)
        .map(|(_, _, k)| k.clone())
}

/// Match a single-byte punctuation or operator token, or return `E_TOKEN`; called by `lex_token`.
///
/// Topic: syntax lexer and parser
fn lex_single_char_token(c: u8, span: Span) -> Result<Kind, Diagnostic> {
    let singles: &[(u8, Kind)] = &[
        (b'(', Kind::LParen),
        (b')', Kind::RParen),
        (b'{', Kind::LBrace),
        (b'}', Kind::RBrace),
        (b':', Kind::Colon),
        (b';', Kind::Semi),
        (b',', Kind::Comma),
        (b'=', Kind::Assign),
        (b'!', Kind::Not),
        (b'+', Kind::Op(Op::Add)),
        (b'-', Kind::Op(Op::Sub)),
        (b'*', Kind::Op(Op::Mul)),
        (b'/', Kind::Op(Op::Div)),
        (b'%', Kind::Op(Op::Rem)),
        (b'<', Kind::Op(Op::Lt)),
        (b'>', Kind::Op(Op::Gt)),
    ];
    singles
        .iter()
        .find(|(b, _)| *b == c)
        .map(|(_, k)| k.clone())
        .ok_or_else(|| Diagnostic::new("E_TOKEN", span, "unsupported character"))
}

/// Scan a single non-whitespace token starting at `*i`; called by `lex`.
///
/// Topic: syntax lexer and parser
fn lex_token(source: &str, bytes: &[u8], i: &mut usize) -> Result<Token, Diagnostic> {
    let start = *i;
    let c = bytes[start];
    *i += 1;
    let kind = if c.is_ascii_alphabetic() || c == b'_' {
        while bytes
            .get(*i)
            .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            *i += 1;
        }
        lex_keyword(&source[start..*i])
    } else if c.is_ascii_digit() {
        while bytes.get(*i).is_some_and(u8::is_ascii_digit) {
            *i += 1;
        }
        lex_decimal_literal(&source[start..*i], Span { start, end: *i })?
    } else if let Some(kind) = lex_two_char_op(c, bytes.get(*i).copied()) {
        *i += 1;
        kind
    } else {
        lex_single_char_token(c, Span { start, end: *i })?
    };
    Ok(Token {
        kind,
        span: Span { start, end: *i },
    })
}

/// Tokenize UTF-8 Niyam source into a bounded vector of span-annotated tokens;
/// called by `parse`.
///
/// Topic: syntax lexer and parser
fn lex(source: &str) -> Result<Vec<Token>, Diagnostic> {
    let bytes = source.as_bytes();
    let whole = Span {
        start: 0,
        end: bytes.len(),
    };
    if bytes.len() > MAX_SOURCE {
        return Err(Diagnostic::new("E_LIMIT", whole, "source size limit"));
    }
    let mut out = Vec::new();
    let mut i = 0;
    loop {
        skip_ws_and_comments(bytes, &mut i);
        if i >= bytes.len() {
            break;
        }
        if out.len() >= MAX_TOKENS {
            return Err(Diagnostic::new("E_LIMIT", whole, "token limit"));
        }
        out.push(lex_token(source, bytes, &mut i)?);
    }
    out.push(Token {
        kind: Kind::End,
        span: Span { start: i, end: i },
    });
    Ok(out)
}

/// Recursive-descent and precedence-climbing parser over tokens produced by `lex`.
///
/// Topic: syntax lexer and parser
struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    in_contract: bool,
}
impl Parser {
    /// Inspect the current lookahead token without advancing; called by parser methods.
    ///
    /// Topic: syntax lexer and parser
    fn current(&self) -> &Token {
        &self.tokens[self.pos]
    }
    /// Consume and return the current token, clamping at `Kind::End`.
    ///
    /// Topic: syntax lexer and parser
    fn take(&mut self) -> Token {
        let t = self.current().clone();
        if t.kind != Kind::End {
            self.pos += 1;
        }
        t
    }
    /// Consume the current token if it matches `kind` and report whether it matched.
    ///
    /// Topic: syntax lexer and parser
    fn eat(&mut self, kind: &Kind) -> bool {
        if &self.current().kind == kind {
            self.take();
            true
        } else {
            false
        }
    }
    /// Consume the next token and require it to equal `kind`, or return `E_PARSE`.
    ///
    /// Topic: syntax lexer and parser
    fn expect(&mut self, kind: Kind) -> Result<Token, Diagnostic> {
        let t = self.take();
        if t.kind == kind {
            Ok(t)
        } else {
            Err(Diagnostic::new(
                "E_PARSE",
                t.span,
                format!("expected {kind:?}, found {:?}", t.kind),
            ))
        }
    }
    /// Parse a non-reserved identifier (rejecting `result` in declaration positions).
    ///
    /// Topic: syntax lexer and parser
    fn ident(&mut self) -> Result<(String, Span), Diagnostic> {
        let t = self.take();
        match t.kind {
            Kind::Ident(s) if s != "result" => Ok((s, t.span)),
            _ => Err(Diagnostic::new(
                "E_PARSE",
                t.span,
                "expected nonreserved identifier",
            )),
        }
    }
    /// Parse a v0.1 type annotation (`U64` or `Bool`).
    ///
    /// Topic: syntax lexer and parser
    fn ty(&mut self) -> Result<Type, Diagnostic> {
        let t = self.take();
        match t.kind {
            Kind::U64 => Ok(Type::U64),
            Kind::Bool => Ok(Type::Bool),
            _ => Err(Diagnostic::new("E_PARSE", t.span, "expected U64 or Bool")),
        }
    }
    /// Enforce the bounded recursive nesting limit to prevent stack overflow on untrusted input.
    ///
    /// Topic: syntax lexer and parser
    fn depth(&self, depth: usize) -> Result<(), Diagnostic> {
        if depth > MAX_NESTING {
            Err(Diagnostic::new(
                "E_LIMIT",
                self.current().span,
                "expression nesting limit",
            ))
        } else {
            Ok(())
        }
    }
    /// Parse a contract expression with unbounded natural literals permitted.
    ///
    /// Topic: syntax lexer and parser
    fn contract_expr(&mut self) -> Result<Expr, Diagnostic> {
        let previous = self.in_contract;
        self.in_contract = true;
        let parsed = self.expr(1, 0);
        self.in_contract = previous;
        parsed
    }
    /// Parse a top-level function declaration including optional `requires`/`ensures` contracts.
    ///
    /// Topic: syntax lexer and parser
    fn function(&mut self) -> Result<Function, Diagnostic> {
        self.expect(Kind::Fn)?;
        let (name, span) = self.ident()?;
        self.expect(Kind::LParen)?;
        let mut params = Vec::new();
        if !self.eat(&Kind::RParen) {
            loop {
                let (p, s) = self.ident()?;
                self.expect(Kind::Colon)?;
                params.push((p, s, self.ty()?));
                if self.eat(&Kind::RParen) {
                    break;
                }
                self.expect(Kind::Comma)?;
            }
        }
        self.expect(Kind::Arrow)?;
        let result = self.ty()?;
        let requires = if self.eat(&Kind::Requires) {
            Some(self.contract_expr()?)
        } else {
            None
        };
        let ensures = if self.eat(&Kind::Ensures) {
            Some(self.contract_expr()?)
        } else {
            None
        };
        let body = self.block(0)?;
        Ok(Function {
            name,
            span,
            params,
            result,
            requires,
            ensures,
            body,
        })
    }
    /// Parse a brace-delimited block of immutable `let` bindings and a tail expression.
    ///
    /// Topic: syntax lexer and parser
    fn block(&mut self, depth: usize) -> Result<Block, Diagnostic> {
        self.depth(depth)?;
        self.expect(Kind::LBrace)?;
        let mut bindings = Vec::new();
        while self.eat(&Kind::Let) {
            let (name, span) = self.ident()?;
            self.expect(Kind::Assign)?;
            let expr = self.expr(1, depth + 1)?;
            self.expect(Kind::Semi)?;
            bindings.push((name, span, expr));
        }
        let result = Box::new(self.expr(1, depth + 1)?);
        self.expect(Kind::RBrace)?;
        Ok(Block { bindings, result })
    }
    /// Parse a binary expression with precedence climbing and non-chaining comparisons/equality.
    ///
    /// Topic: syntax lexer and parser
    fn expr(&mut self, min: u8, depth: usize) -> Result<Expr, Diagnostic> {
        self.depth(depth)?;
        let mut left = self.atom(depth)?;
        let mut nonchain = None;
        while let Kind::Op(op) = self.current().kind {
            let p = op.precedence();
            if p < min {
                break;
            }
            if (p == 3 || p == 4) && nonchain == Some(p) {
                return Err(Diagnostic::new(
                    "E_PARSE",
                    self.current().span,
                    "comparison/equality cannot be chained",
                ));
            }
            self.take();
            let right = self.expr(p + 1, depth + 1)?;
            let span = Span {
                start: left.span.start,
                end: right.span.end,
            };
            left = Expr {
                kind: ExprKind::Binary(op, Box::new(left), Box::new(right)),
                span,
            };
            if p == 3 || p == 4 {
                nonchain = Some(p);
            }
        }
        Ok(left)
    }
    /// Validate an unbounded contract decimal literal, rejecting it in executable code;
    /// called by `Parser::atom`.
    ///
    /// Topic: syntax lexer and parser
    fn parse_big_number(&self, digits: String, span: Span) -> Result<ExprKind, Diagnostic> {
        if self.in_contract {
            Ok(ExprKind::BigNumber(digits))
        } else {
            Err(Diagnostic::new(
                "E_LITERAL",
                span,
                "integer literal exceeds U64",
            ))
        }
    }

    /// Parse a bare identifier or function call argument list; called by `Parser::atom`.
    ///
    /// Topic: syntax lexer and parser
    fn parse_ident_or_call(&mut self, name: String, depth: usize) -> Result<ExprKind, Diagnostic> {
        if !self.eat(&Kind::LParen) {
            return Ok(ExprKind::Name(name));
        }
        let mut args = Vec::new();
        if !self.eat(&Kind::RParen) {
            loop {
                args.push(self.expr(1, depth + 1)?);
                if self.eat(&Kind::RParen) {
                    break;
                }
                self.expect(Kind::Comma)?;
            }
        }
        Ok(ExprKind::Call(name, args))
    }

    /// Parse an `if cond { ... } else { ... }` expression; called by `Parser::atom`.
    ///
    /// Topic: syntax lexer and parser
    fn parse_if_expr(&mut self, depth: usize) -> Result<ExprKind, Diagnostic> {
        let cond = self.expr(1, depth + 1)?;
        let then = self.block(depth + 1)?;
        self.expect(Kind::Else)?;
        let otherwise = self.block(depth + 1)?;
        Ok(ExprKind::If(Box::new(cond), then, otherwise))
    }

    /// Parse an atomic or unary expression, rejecting literals > U64 outside contracts.
    ///
    /// Topic: syntax lexer and parser
    fn atom(&mut self, depth: usize) -> Result<Expr, Diagnostic> {
        self.depth(depth)?;
        let t = self.take();
        if matches!(t.kind, Kind::LParen) {
            let mut expr = self.expr(1, depth + 1)?;
            let end = self.expect(Kind::RParen)?.span.end;
            expr.span = Span {
                start: t.span.start,
                end,
            };
            return Ok(expr);
        }
        let kind = match t.kind {
            Kind::Number(n) => ExprKind::Number(n),
            Kind::BigNumber(digits) => self.parse_big_number(digits, t.span)?,
            Kind::True => ExprKind::Bool(true),
            Kind::False => ExprKind::Bool(false),
            Kind::Ident(name) => self.parse_ident_or_call(name, depth)?,
            Kind::Not => ExprKind::Not(Box::new(self.atom(depth + 1)?)),
            Kind::If => self.parse_if_expr(depth)?,
            _ => return Err(Diagnostic::new("E_PARSE", t.span, "expected expression")),
        };
        let end = self.tokens[self.pos.saturating_sub(1)].span.end;
        Ok(Expr {
            kind,
            span: Span {
                start: t.span.start,
                end,
            },
        })
    }
}

/// Parse a UTF-8 Niyam v0.1 source string into a span-annotated `Program` AST.
///
/// Topic: syntax lexer and parser
pub fn parse(source: &str) -> Result<Program, Diagnostic> {
    let mut p = Parser {
        tokens: lex(source)?,
        pos: 0,
        in_contract: false,
    };
    let mut functions = Vec::new();
    while p.current().kind != Kind::End {
        functions.push(p.function()?);
    }
    Ok(Program { functions })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify contract literals beyond `u64::MAX` parse canonically inside
    /// `requires`/`ensures` while executable literals beyond `u64::MAX` fail with `E_LITERAL`.
    ///
    /// Topic: tests
    #[test]
    fn contract_big_literals_admitted_and_executable_rejected() {
        let src = "fn f(x: U64) -> U64 requires x < 0018446744073709551616 ensures result <= 340282366920938463463374607431768211456 { x }";
        let prog = parse(src).expect("contract big literal should parse");
        assert_eq!(prog.functions.len(), 1);
        let req = prog.functions[0].requires.as_ref().unwrap();
        match &req.kind {
            ExprKind::Binary(Op::Lt, _, rhs) => {
                assert_eq!(
                    rhs.kind,
                    ExprKind::BigNumber("18446744073709551616".to_owned())
                );
            }
            other => panic!("unexpected requires AST: {other:?}"),
        }

        let exec_overflow = parse("fn main() -> U64 { 18446744073709551616 }").unwrap_err();
        assert_eq!(exec_overflow.code, "E_LITERAL");
        assert_eq!(
            &"fn main() -> U64 { 18446744073709551616 }"
                [exec_overflow.span.start..exec_overflow.span.end],
            "18446744073709551616"
        );
    }

    /// Verify non-chaining comparison/equality, reserved identifier rejection,
    /// and bounded failure without panics on untrusted malformed inputs.
    ///
    /// Topic: tests
    #[test]
    fn parser_rejects_malformed_chaining_and_untrusted_inputs() {
        for (src, code) in [
            ("fn main() -> Bool { 1 < 2 < 3 }", "E_PARSE"),
            ("fn main() -> Bool { 1 == 2 == 3 }", "E_PARSE"),
            ("fn main() -> Bool { 1 <= 2 > 3 }", "E_PARSE"),
            ("fn result() -> U64 { 1 }", "E_PARSE"),
            ("fn f(result: U64) -> U64 { 1 }", "E_PARSE"),
            ("fn main() -> U64 { let result = 1; result }", "E_PARSE"),
            ("fn main() -> U64 { @ }", "E_TOKEN"),
            ("fn main() -> U64 { é }", "E_TOKEN"),
            (
                "fn f(x: U64) -> U64 requires x < 100000000000000000000000000000000000000000000000000000000000000000 { x }",
                "E_LIMIT",
            ),
        ] {
            let err = parse(src).unwrap_err();
            assert_eq!(err.code, code, "source: {src}");
        }
        // Deeply nested untrusted input fails with E_LIMIT, never stack-overflows.
        let deep = format!(
            "fn main() -> U64 {{ {}1{} }}",
            "(".repeat(64),
            ")".repeat(64)
        );
        assert_eq!(parse(&deep).unwrap_err().code, "E_LIMIT");
        // Oversized source fails with E_LIMIT.
        let huge = " ".repeat(MAX_SOURCE + 1);
        assert_eq!(parse(&huge).unwrap_err().code, "E_LIMIT");
        // Empty source parses cleanly as an empty library program.
        assert!(parse("").unwrap().functions.is_empty());
    }
}
