//! Lower proved closed programs into structured stack code and independently
//! certify the concrete IR result. Native encoding remains a trusted layer.
use super::{AXIOM_REPORT, CheckedProof, check_reports, env, err, normalize_lf, op_name};
use niyam_syntax::{Block, Diagnostic, Expr, ExprKind, Function, Op};

#[derive(Clone, Debug)]
pub enum Code {
    Num(u64),
    Bool(bool),
    Load(usize),
    Binary(Op),
    Not,
    DropBelow(usize),
    Seq(Box<Code>, Box<Code>),
    Branch(Box<Code>, Box<Code>),
}
impl Code {
    fn then(self, next: Self) -> Self {
        Self::Seq(Box::new(self), Box::new(next))
    }
    fn branch(yes: Self, no: Self) -> Self {
        Self::Branch(Box::new(yes), Box::new(no))
    }
    pub(super) fn lean(&self) -> String {
        match self {
            Self::Num(n) => format!("(.num {n})"),
            Self::Bool(b) => format!("(.boolean {b})"),
            Self::Load(i) => format!("(.load {i})"),
            Self::Binary(op) => format!("(.binary Niyam.Op.{})", op_name(*op)),
            Self::Not => ".not".into(),
            Self::DropBelow(n) => format!("(.dropBelow {n})"),
            Self::Seq(a, b) => format!("(.seq {} {})", a.lean(), b.lean()),
            Self::Branch(a, b) => format!("(.branch {} {})", a.lean(), b.lean()),
        }
    }
}
type Names = Vec<Option<String>>;
struct Lower<'a> {
    functions: &'a [Function],
    fuel: usize,
}
impl Lower<'_> {
    fn tick(&mut self) -> Result<(), Diagnostic> {
        self.fuel = self.fuel.checked_sub(1).ok_or_else(|| {
            err(
                "E_RUNTIME_LIMIT",
                "runtime expansion exceeds 128 AST visits",
            )
        })?;
        Ok(())
    }
    fn block(&mut self, b: &Block, initial: &Names) -> Result<Code, Diagnostic> {
        let mut names = initial.clone();
        let mut prefix: Option<Code> = None;
        for (name, _, expr) in &b.bindings {
            let c = self.expr(expr, &names)?;
            prefix = Some(match prefix {
                Some(p) => p.then(c),
                None => c,
            });
            names.push(Some(name.clone()));
        }
        let value = self.expr(&b.result, &names)?;
        let code = match prefix {
            Some(p) => p.then(value),
            None => value,
        };
        Ok(if b.bindings.is_empty() {
            code
        } else {
            code.then(Code::DropBelow(b.bindings.len()))
        })
    }
    /// Resolve a lexical variable name from the top of the abstract stack;
    /// called by `Lower::expr`.
    ///
    /// Topic: runtime certificate generation
    fn load_name(&self, names: &Names, name: &str) -> Result<Code, Diagnostic> {
        let idx = names
            .iter()
            .rev()
            .position(|x| x.as_ref().is_some_and(|s| s == name))
            .ok_or_else(|| err("E_RUNTIME_LOWER", "name not on abstract stack"))?;
        Ok(Code::Load(idx))
    }

    /// Lower a binary expression, preserving short-circuit evaluation for
    /// `And` and `Or`; called by `Lower::expr`.
    ///
    /// Topic: runtime certificate generation
    fn binary(&mut self, op: Op, a: &Expr, b: &Expr, names: &Names) -> Result<Code, Diagnostic> {
        match op {
            Op::And => Ok(self
                .expr(a, names)?
                .then(Code::branch(self.expr(b, names)?, Code::Bool(false)))),
            Op::Or => Ok(self
                .expr(a, names)?
                .then(Code::branch(Code::Bool(true), self.expr(b, names)?))),
            _ => {
                let left = self.expr(a, names)?;
                let mut extended = names.clone();
                extended.push(None);
                Ok(left.then(self.expr(b, &extended)?).then(Code::Binary(op)))
            }
        }
    }

    /// Lower a helper function call by evaluating arguments left-to-right and
    /// dropping them beneath the return value; called by `Lower::expr`.
    ///
    /// Topic: runtime certificate generation
    fn call(&mut self, name: &str, args: &[Expr], names: &Names) -> Result<Code, Diagnostic> {
        let f = self
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| err("E_RUNTIME_LOWER", "unknown helper"))?;
        let mut caller = names.clone();
        let mut prefix: Option<Code> = None;
        for arg in args {
            let c = self.expr(arg, &caller)?;
            prefix = Some(match prefix {
                Some(p) => p.then(c),
                None => c,
            });
            caller.push(None);
        }
        // Callee only sees its parameters; caller slots remain below.
        let mut callee = vec![None; names.len()];
        callee.extend(f.params.iter().map(|(n, _, _)| Some(n.clone())));
        let b = self.block(&f.body, &callee)?;
        Ok(match prefix {
            Some(p) => p.then(b).then(Code::DropBelow(args.len())),
            None => b,
        })
    }

    /// Lower a single expression into bounded runtime stack code; called by
    /// `Lower::block`, `Lower::binary`, and `Lower::call`.
    ///
    /// Topic: runtime certificate generation
    fn expr(&mut self, e: &Expr, names: &Names) -> Result<Code, Diagnostic> {
        self.tick()?;
        match &e.kind {
            ExprKind::Number(n) => Ok(Code::Num(*n)),
            ExprKind::BigNumber(_) => Err(err("E_LITERAL", "integer literal exceeds U64")),
            ExprKind::Bool(b) => Ok(Code::Bool(*b)),
            ExprKind::Name(n) => self.load_name(names, n),
            ExprKind::Not(a) => Ok(self.expr(a, names)?.then(Code::Not)),
            ExprKind::Binary(op, a, b) => self.binary(*op, a, b, names),
            ExprKind::If(c, a, b) => Ok(self
                .expr(c, names)?
                .then(Code::branch(self.block(a, names)?, self.block(b, names)?))),
            ExprKind::Call(name, args) => self.call(name, args, names),
        }
    }
}

// Reuse the production stack lowering for the experimental typed DAG.
pub(crate) fn lower_dag(program: &niyam_core::CheckedProgram) -> Result<Code, Diagnostic> {
    let main = program
        .functions()
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| err("E_DAG_SCOPE", "missing main"))?;
    let names = main
        .params
        .iter()
        .map(|(n, _, _)| Some(n.clone()))
        .collect();
    Lower {
        functions: program.functions(),
        fuel: 128,
    }
    .block(&main.body, &names)
}

const RUNTIME_MODEL: &str = include_str!("../../../proofs/Runtime.lean");
const RUNTIME_REPORT: &str = "'NiyamGenerated.runtime_ok' does not depend on any axioms";

/// Lower a checked closed program to stack `Code` and assemble its canonical
/// LF Lean runtime certificate text without spawning Lean.
///
/// Topic: runtime certificate generation
pub fn prepare_runtime(proof: &CheckedProof) -> Result<(Code, String), Diagnostic> {
    let program = niyam_core::check(niyam_syntax::parse(proof.source())?, true)?;
    let main = program
        .functions()
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| err("E_RUNTIME_LOWER", "missing main"))?;
    let code = Lower {
        functions: program.functions(),
        fuel: 128,
    }
    .block(&main.body, &Vec::new())?;
    let text = normalize_lf(&format!(
        "{}\n{RUNTIME_MODEL}\nnamespace NiyamGenerated\nset_option maxRecDepth 2048\ndef runtimeCode : NiyamRuntime.Code := {}\ntheorem runtime_ok : NiyamRuntime.run runtimeCode [] = .ok [witness] := by rfl\n#print axioms runtime_ok\nend NiyamGenerated\n",
        proof.text(),
        code.lean()
    ));
    Ok((code, text))
}

/// Returns the precise lowered code and its separately checked canonical LF
/// certificate. The source's reached contract checks have already been proved;
/// the runtime executes pure bodies, not the mathematical contracts.
///
/// Topic: runtime certificate generation
pub fn check_runtime(proof: &CheckedProof) -> Result<(Code, String), Diagnostic> {
    let (code, text) = prepare_runtime(proof)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&text, &lean, &[AXIOM_REPORT, RUNTIME_REPORT])?;
    Ok((code, text))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Verify `prepare_runtime` lowers closed programs and emits `runtime_ok`
    /// certificate text without spawning Lean.
    ///
    /// Topic: tests
    #[test]
    fn prepare_runtime_emits_certificate_without_spawning_lean() {
        let (text, value) = super::super::prepare("fn main() -> U64 { 20 + 22 }").unwrap();
        let proof = CheckedProof {
            source: "fn main() -> U64 { 20 + 22 }".into(),
            text,
            ir_artifact: String::new(),
            ir_hash: String::new(),
            value,
        };
        let (code, rt_text) = prepare_runtime(&proof).unwrap();
        assert!(matches!(code, Code::Seq(_, _)));
        assert!(rt_text.contains("theorem runtime_ok"));
        assert!(rt_text.contains("NiyamRuntime.run runtimeCode [] = .ok [witness]"));
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn runtime_certificate_and_tamper() {
        let proof = super::super::check_source("fn main() -> U64 { 20 + 22 }").unwrap();
        let (_, text) = check_runtime(&proof).unwrap();
        let altered = text.replace("(.num 22)", "(.num 23)");
        // Alter only the runtime code, not a source definition.
        assert_ne!(text, altered);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_reports(&altered, &lean, &[AXIOM_REPORT, RUNTIME_REPORT]).is_err());
    }
}
