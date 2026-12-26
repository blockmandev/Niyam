//! Span-aware parser for the initial, contract-free v0.1 subset.
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
}
impl Diagnostic {
    pub fn new(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Self {
            code,
            span,
            message: message.into(),
        }
    }
}
impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} at bytes {}..{}: {}",
            self.code, self.span.start, self.span.end, self.message
        )
    }
}
impl std::error::Error for Diagnostic {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    U64,
    Bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}
#[derive(Clone, Debug)]
pub enum ExprKind {
    Number(u64),
    Bool(bool),
    Name(String),
    Not(Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Block, Block),
    Call(String, Vec<Expr>),
}
#[derive(Clone, Debug)]
pub struct Block {
    pub bindings: Vec<(String, Span, Expr)>,
    pub result: Box<Expr>,
}
#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub span: Span,
    pub params: Vec<(String, Span, Type)>,
    pub result: Type,
    pub requires: Option<Expr>,
    pub ensures: Option<Expr>,
    pub body: Block,
}
#[derive(Clone, Debug)]
pub struct Program {
    pub functions: Vec<Function>,
}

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
#[derive(Clone, Debug)]
struct Token {
    kind: Kind,
    span: Span,
}

const MAX_SOURCE: usize = 64 * 1024;
const MAX_TOKENS: usize = 512;
const MAX_NESTING: usize = 48;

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
    while i < bytes.len() {
        let start = i;
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c == b'/' && bytes.get(i + 1) == Some(&b'/') {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if out.len() >= MAX_TOKENS {
            return Err(Diagnostic::new("E_LIMIT", whole, "token limit"));
        }
        i += 1;
        let kind = if c.is_ascii_alphabetic() || c == b'_' {
            while bytes
                .get(i)
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
            {
                i += 1;
            }
            match &source[start..i] {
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
        } else if c.is_ascii_digit() {
            while bytes.get(i).is_some_and(u8::is_ascii_digit) {
                i += 1;
            }
            Kind::Number(source[start..i].parse().map_err(|_| {
                Diagnostic::new(
                    "E_LITERAL",
                    Span { start, end: i },
                    "integer literal exceeds U64",
                )
            })?)
        } else {
            let next = bytes.get(i).copied();
            let pair = match (c, next) {
                (b'-', Some(b'>')) => Some(Kind::Arrow),
                (b'=', Some(b'=')) => Some(Kind::Op(Op::Eq)),
                (b'!', Some(b'=')) => Some(Kind::Op(Op::Ne)),
                (b'<', Some(b'=')) => Some(Kind::Op(Op::Le)),
                (b'>', Some(b'=')) => Some(Kind::Op(Op::Ge)),
                (b'&', Some(b'&')) => Some(Kind::Op(Op::And)),
                (b'|', Some(b'|')) => Some(Kind::Op(Op::Or)),
                _ => None,
            };
            if let Some(kind) = pair {
                i += 1;
                kind
            } else {
                match c {
                    b'(' => Kind::LParen,
                    b')' => Kind::RParen,
                    b'{' => Kind::LBrace,
                    b'}' => Kind::RBrace,
                    b':' => Kind::Colon,
                    b';' => Kind::Semi,
                    b',' => Kind::Comma,
                    b'=' => Kind::Assign,
                    b'!' => Kind::Not,
                    b'+' => Kind::Op(Op::Add),
                    b'-' => Kind::Op(Op::Sub),
                    b'*' => Kind::Op(Op::Mul),
                    b'/' => Kind::Op(Op::Div),
                    b'%' => Kind::Op(Op::Rem),
                    b'<' => Kind::Op(Op::Lt),
                    b'>' => Kind::Op(Op::Gt),
                    _ => {
                        return Err(Diagnostic::new(
                            "E_TOKEN",
                            Span { start, end: i },
                            "unsupported character",
                        ));
                    }
                }
            }
        };
        out.push(Token {
            kind,
            span: Span { start, end: i },
        });
    }
    out.push(Token {
        kind: Kind::End,
        span: Span { start: i, end: i },
    });
    Ok(out)
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}
impl Parser {
    fn current(&self) -> &Token {
        &self.tokens[self.pos]
    }
    fn take(&mut self) -> Token {
        let t = self.current().clone();
        if t.kind != Kind::End {
            self.pos += 1;
        }
        t
    }
    fn eat(&mut self, kind: &Kind) -> bool {
        if &self.current().kind == kind {
            self.take();
            true
        } else {
            false
        }
    }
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
    fn ty(&mut self) -> Result<Type, Diagnostic> {
        let t = self.take();
        match t.kind {
            Kind::U64 => Ok(Type::U64),
            Kind::Bool => Ok(Type::Bool),
            _ => Err(Diagnostic::new("E_PARSE", t.span, "expected U64 or Bool")),
        }
    }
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
            Some(self.expr(1, 0)?)
        } else {
            None
        };
        let ensures = if self.eat(&Kind::Ensures) {
            Some(self.expr(1, 0)?)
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
    fn atom(&mut self, depth: usize) -> Result<Expr, Diagnostic> {
        self.depth(depth)?;
        let t = self.take();
        let kind = match t.kind {
            Kind::Number(n) => ExprKind::Number(n),
            Kind::True => ExprKind::Bool(true),
            Kind::False => ExprKind::Bool(false),
            Kind::Ident(name) => {
                if self.eat(&Kind::LParen) {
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
                    ExprKind::Call(name, args)
                } else {
                    ExprKind::Name(name)
                }
            }
            Kind::Not => ExprKind::Not(Box::new(self.atom(depth + 1)?)),
            Kind::LParen => {
                let mut expr = self.expr(1, depth + 1)?;
                let end = self.expect(Kind::RParen)?.span.end;
                expr.span = Span {
                    start: t.span.start,
                    end,
                };
                return Ok(expr);
            }
            Kind::If => {
                let cond = self.expr(1, depth + 1)?;
                let then = self.block(depth + 1)?;
                self.expect(Kind::Else)?;
                let otherwise = self.block(depth + 1)?;
                ExprKind::If(Box::new(cond), then, otherwise)
            }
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

pub fn parse(source: &str) -> Result<Program, Diagnostic> {
    let mut p = Parser {
        tokens: lex(source)?,
        pos: 0,
    };
    let mut functions = Vec::new();
    while p.current().kind != Kind::End {
        functions.push(p.function()?);
    }
    Ok(Program { functions })
}
