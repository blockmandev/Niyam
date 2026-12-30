//! E2: typed scalar DAG lowering and exact independently rebuilt Lean certificate.
//! Source-to-stack lowering and native host execution remain trusted boundaries.
use super::{
    check_reports, core_expr_model, env, err, formal_value, normalize_lf, op_name,
    runtime::{self, Code},
};
use niyam_eval::Value;
use niyam_syntax::{Diagnostic, Op, Type};
use std::collections::VecDeque;

/// Embedded Lean compiler-DAG verification model appended after core and runtime prefixes.
///
/// Topic: compiler-DAG certificate generation
const MODEL: &str = include_str!("../../../proofs/CompilerDag.lean");
/// Embedded Lean stack-runtime semantics model linked into compiler-DAG certificates.
///
/// Topic: compiler-DAG certificate generation
const RUNTIME: &str = include_str!("../../../proofs/Runtime.lean");
const GRAPH_REPORT: &str = "'NiyamDagGenerated.graph_ok' does not depend on any axioms";
const RUN_REPORT: &str = "'NiyamDagGenerated.run_ok' does not depend on any axioms";
const MAX_NODES: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    Input(usize, Type),
    Num(u64),
    Bool(bool),
    Not(usize),
    Binary(Op, usize, usize),
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Node {
    kind: Kind,
    ty: Type,
    effect: Option<usize>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Graph {
    nodes: Vec<Node>,
    output: usize,
}
fn ty_name(t: Type) -> &'static str {
    match t {
        Type::U64 => ".num",
        Type::Bool => ".boolean",
    }
}
fn fallible(op: Op) -> bool {
    matches!(op, Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem)
}
fn op_type(op: Op, a: Type, b: Type) -> Option<Type> {
    use Type::{Bool, U64};
    match (op, a, b) {
        (Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Rem, U64, U64) => Some(U64),
        (Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Eq | Op::Ne, U64, U64)
        | (Op::Eq | Op::Ne, Bool, Bool) => Some(Bool),
        _ => None,
    }
}
impl Kind {
    fn lean(&self) -> String {
        match *self {
            Self::Input(i, t) => format!("(.input {i} {})", ty_name(t)),
            Self::Num(n) => format!("(.num {n})"),
            Self::Bool(b) => format!("(.boolean {b})"),
            Self::Not(a) => format!("(.neg {a})"),
            Self::Binary(op, a, b) => format!("(.binary Op.{} {a} {b})", op_name(op)),
        }
    }
    fn data(&self) -> Vec<usize> {
        match *self {
            Self::Not(a) => vec![a],
            Self::Binary(_, a, b) => vec![a, b],
            _ => vec![],
        }
    }
}
impl Node {
    fn dependencies(&self) -> Vec<usize> {
        let mut d = self.kind.data();
        d.extend(self.effect);
        d.sort_unstable();
        d.dedup();
        d
    }
}
struct Lower {
    nodes: Vec<Node>,
    stack: Vec<usize>,
    last_fault: Option<usize>,
}
impl Lower {
    fn emit(&mut self, kind: Kind, ty: Type, fault: bool) -> Result<(), Diagnostic> {
        let id = self.nodes.len();
        if id >= MAX_NODES {
            return Err(err("E_DAG_LIMIT", "more than 256 scalar nodes"));
        }
        self.nodes.push(Node {
            kind,
            ty,
            effect: if fault { self.last_fault } else { None },
        });
        self.stack.push(id);
        if fault {
            self.last_fault = Some(id);
        }
        Ok(())
    }
    fn pop(&mut self) -> Result<usize, Diagnostic> {
        self.stack
            .pop()
            .ok_or_else(|| err("E_DAG_STACK", "empty stack"))
    }
    fn code(&mut self, code: &Code) -> Result<(), Diagnostic> {
        match code {
            Code::Num(n) => self.emit(Kind::Num(*n), Type::U64, false),
            Code::Bool(b) => self.emit(Kind::Bool(*b), Type::Bool, false),
            Code::Load(depth) => {
                let id = *self
                    .stack
                    .iter()
                    .rev()
                    .nth(*depth)
                    .ok_or_else(|| err("E_DAG_STACK", "invalid read"))?;
                self.stack.push(id);
                Ok(())
            }
            Code::Not => {
                let a = self.pop()?;
                if self.nodes[a].ty != Type::Bool {
                    return Err(err("E_DAG_TYPE", "not requires Bool"));
                }
                self.emit(Kind::Not(a), Type::Bool, false)
            }
            Code::Binary(op) => {
                let b = self.pop()?;
                let a = self.pop()?;
                let ty = op_type(*op, self.nodes[a].ty, self.nodes[b].ty)
                    .ok_or_else(|| err("E_DAG_TYPE", "invalid eager operation"))?;
                self.emit(Kind::Binary(*op, a, b), ty, fallible(*op))
            }
            Code::DropBelow(n) => {
                let result = self.pop()?;
                let keep = self
                    .stack
                    .len()
                    .checked_sub(*n)
                    .ok_or_else(|| err("E_DAG_STACK", "invalid drop"))?;
                self.stack.truncate(keep);
                self.stack.push(result);
                Ok(())
            }
            Code::Seq(a, b) => {
                self.code(a)?;
                self.code(b)
            }
            Code::Branch(_, _) => Err(err(
                "E_DAG_SCOPE",
                "conditional/short-circuit DAG lowering is not supported",
            )),
        }
    }
}
fn lower(code: &Code, params: &[Type], result: Type) -> Result<Graph, Diagnostic> {
    let mut l = Lower {
        nodes: Vec::new(),
        stack: Vec::new(),
        last_fault: None,
    };
    for (i, &ty) in params.iter().enumerate() {
        l.emit(Kind::Input(i, ty), ty, false)?;
    }
    l.code(code)?;
    let output = l.pop()?;
    if l.stack != (0..params.len()).collect::<Vec<_>>() || l.nodes[output].ty != result {
        return Err(err(
            "E_DAG_STACK",
            "mismatched final result/parameter stack",
        ));
    }
    Ok(Graph {
        nodes: l.nodes,
        output,
    })
}

impl Graph {
    fn lean(&self) -> String {
        let nodes = self
            .nodes
            .iter()
            .map(|n| {
                let effect = n.effect.map_or("none".into(), |i| format!("(some {i})"));
                format!("⟨{}, {}, {}⟩", n.kind.lean(), ty_name(n.ty), effect)
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!("⟨[{nodes}], {}⟩", self.output)
    }

    // Real FIFO Kahn traversal over data and ordered-fault edges. The final
    // permutation is independently checked against every predecessor.
    fn plan(&self) -> Result<(Vec<usize>, Vec<usize>), Diagnostic> {
        let n = self.nodes.len();
        let mut outgoing = vec![Vec::new(); n];
        let mut degree = vec![0usize; n];
        let mut level = vec![0usize; n];
        for (id, node) in self.nodes.iter().enumerate() {
            for dep in node.dependencies() {
                if dep >= id {
                    return Err(err("E_DAG_RANK", "dependency must refer to earlier slot"));
                }
                outgoing[dep].push(id);
                degree[id] += 1;
            }
        }
        let mut ready: VecDeque<_> = (0..n).filter(|&i| degree[i] == 0).collect();
        let mut order = Vec::with_capacity(n);
        while let Some(i) = ready.pop_front() {
            order.push(i);
            for &j in &outgoing[i] {
                degree[j] -= 1;
                level[j] = level[j].max(level[i] + 1);
                if degree[j] == 0 {
                    ready.push_back(j);
                }
            }
        }
        let mut ranks = vec![usize::MAX; n];
        if order.len() != n {
            return Err(err("E_DAG_RANK", "cycle"));
        }
        for (rank, &i) in order.iter().enumerate() {
            if ranks[i] != usize::MAX {
                return Err(err("E_DAG_RANK", "duplicate node"));
            }
            ranks[i] = rank;
        }
        for (i, node) in self.nodes.iter().enumerate() {
            if node.dependencies().iter().any(|&j| ranks[j] >= ranks[i]) {
                return Err(err("E_DAG_RANK", "invalid execution order"));
            }
        }
        Ok((order, level))
    }

    fn eval(&self, inputs: &[Value]) -> Result<Value, Diagnostic> {
        let (order, _) = self.plan()?;
        let mut values = vec![None; self.nodes.len()];
        for id in order {
            let read = |i: usize| {
                values
                    .get(i)
                    .copied()
                    .flatten()
                    .ok_or_else(|| err("E_DAG_RANK", "read before producer"))
            };
            let val = match self.nodes[id].kind {
                Kind::Input(i, _) => *inputs
                    .get(i)
                    .ok_or_else(|| err("E_DAG_INPUT", "missing input"))?,
                Kind::Num(n) => Value::U64(n),
                Kind::Bool(b) => Value::Bool(b),
                Kind::Not(i) => match read(i)? {
                    Value::Bool(b) => Value::Bool(!b),
                    _ => return Err(err("E_TYPE", "not operand")),
                },
                Kind::Binary(op, a, b) => evaluate_binary(op, read(a)?, read(b)?)?,
            };
            if values[id].replace(val).is_some() {
                return Err(err("E_DAG_RANK", "duplicate producer"));
            }
        }
        values
            .get(self.output)
            .copied()
            .flatten()
            .ok_or_else(|| err("E_DAG_RANK", "missing output"))
    }

    fn display(&self) -> Result<String, Diagnostic> {
        use std::fmt::Write;
        let (order, levels) = self.plan()?;
        let mut widths = vec![0usize; levels.iter().copied().max().unwrap_or(0) + 1];
        for &level in &levels {
            widths[level] += 1;
        }
        let data_uses: usize = self.nodes.iter().map(|n| n.kind.data().len()).sum();
        let fault_edges = self.nodes.iter().filter(|n| n.effect.is_some()).count();
        let mut out = format!(
            "nodes={} output={} data_uses={} fault_edges={} levels={} max_level_width={}\nid\tlevel\ttype\toperation\tdata\tfault_predecessor\n",
            self.nodes.len(),
            self.output,
            data_uses,
            fault_edges,
            widths.len(),
            widths.iter().copied().max().unwrap_or(0)
        );
        for i in order {
            let node = &self.nodes[i];
            let data = node
                .kind
                .data()
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(",");
            let effect = node.effect.map_or("-".into(), |n| n.to_string());
            writeln!(
                out,
                "{i}\t{}\t{:?}\t{:?}\t{}\t{effect}",
                levels[i], node.ty, node.kind, data
            )
            .map_err(|_| err("E_DAG_IO", "cannot format plan"))?;
        }
        Ok(out)
    }
}
fn evaluate_binary(op: Op, a: Value, b: Value) -> Result<Value, Diagnostic> {
    use Value::{Bool, U64};
    let range = || err("E_ARITH", "overflow or underflow");
    let zero = || err("E_DIV_ZERO", "division or remainder by zero");
    match (op, a, b) {
        (Op::Add, U64(a), U64(b)) => a.checked_add(b).map(U64).ok_or_else(range),
        (Op::Sub, U64(a), U64(b)) => a.checked_sub(b).map(U64).ok_or_else(range),
        (Op::Mul, U64(a), U64(b)) => a.checked_mul(b).map(U64).ok_or_else(range),
        (Op::Div, U64(a), U64(b)) => a.checked_div(b).map(U64).ok_or_else(zero),
        (Op::Rem, U64(a), U64(b)) => a.checked_rem(b).map(U64).ok_or_else(zero),
        (Op::Lt, U64(a), U64(b)) => Ok(Bool(a < b)),
        (Op::Le, U64(a), U64(b)) => Ok(Bool(a <= b)),
        (Op::Gt, U64(a), U64(b)) => Ok(Bool(a > b)),
        (Op::Ge, U64(a), U64(b)) => Ok(Bool(a >= b)),
        (Op::Eq, a, b) => Ok(Bool(a == b)),
        (Op::Ne, a, b) => Ok(Bool(a != b)),
        _ => Err(err("E_TYPE", "invalid DAG operand")),
    }
}
fn types(params: &[Type]) -> String {
    format!(
        "[{}]",
        params
            .iter()
            .map(|&t| ty_name(t))
            .collect::<Vec<_>>()
            .join(", ")
    )
}
fn values(inputs: impl Iterator<Item = Value>) -> String {
    format!(
        "[{}]",
        inputs.map(formal_value).collect::<Vec<_>>().join(", ")
    )
}
/// Build the canonical LF Lean certificate header linking the embedded core,
/// runtime, and compiler-DAG models with the compiled graph definition.
///
/// Topic: compiler-DAG certificate generation
fn certificate(code: &Code, graph: &Graph, params: &[Type], result: Type) -> String {
    let core = core_expr_model();
    normalize_lf(&format!(
        "{core}\n{RUNTIME}\n{MODEL}\nnamespace NiyamDagGenerated\nopen Niyam NiyamCompilerDag\nset_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\ndef code : NiyamRuntime.Code := {}\ndef params : List Ty := {}\ndef resultTy : Ty := {}\ndef graph : Graph := {}\ntheorem graph_ok : compile params resultTy code = some graph ∧ audit params resultTy graph = true := ⟨rfl,rfl⟩\n#print axioms graph_ok\n",
        code.lean(),
        types(params),
        ty_name(result),
        graph.lean()
    ))
}
fn add_execution(
    text: &mut String,
    inputs: &[Value],
    result: &Result<Value, Diagnostic>,
) -> Result<(), Diagnostic> {
    let args = values(inputs.iter().copied());
    let stack = values(inputs.iter().rev().copied());
    let (stack_result, graph_result) = match result {
        Ok(v) => {
            let witness = formal_value(*v);
            (
                format!(".ok ({witness} :: {stack})"),
                format!(".ok {witness}"),
            )
        }
        Err(e) => {
            let fault = match e.code {
                "E_ARITH" => ".range",
                "E_DIV_ZERO" => ".divZero",
                _ => return Err(e.clone()),
            };
            (format!(".error {fault}"), format!(".error {fault}"))
        }
    };
    text.push_str(&format!("def args : List Value := {args}\ndef stackArgs : List Value := {stack}\ntheorem run_ok : NiyamRuntime.run code stackArgs = {stack_result} ∧ NiyamCompilerDag.run graph args = {graph_result} := ⟨rfl,rfl⟩\n#print axioms run_ok\n"));
    Ok(())
}

struct Prepared {
    program: niyam_core::CheckedProgram,
    params: Vec<Type>,
    result: Type,
    code: Code,
    graph: Graph,
}
fn prepare(source: &str) -> Result<Prepared, Diagnostic> {
    let program = niyam_core::check(niyam_syntax::parse(source)?, false)?;
    if program
        .functions()
        .iter()
        .any(|f| f.requires.is_some() || f.ensures.is_some())
    {
        return Err(err(
            "E_DAG_SCOPE",
            "contracts are not admitted by experimental DAG profile",
        ));
    }
    let main = program
        .functions()
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| err("E_MAIN", "missing main"))?;
    if main.params.len() > 16 {
        return Err(err("E_DAG_LIMIT", "maximum 16 main parameters"));
    }
    let params: Vec<_> = main.params.iter().map(|(_, _, t)| *t).collect();
    let result = main.result;
    let code = runtime::lower_dag(&program)?;
    let graph = lower(&code, &params, result)?;
    Ok(Prepared {
        program,
        params,
        result,
        code,
        graph,
    })
}
fn parse_inputs(params: &[Type], inputs: &[String]) -> Result<Vec<Value>, Diagnostic> {
    if params.len() != inputs.len() {
        return Err(err("E_DAG_INPUT", "wrong parameter count"));
    }
    params
        .iter()
        .zip(inputs)
        .map(|(&t, s)| match t {
            Type::U64 => s
                .parse::<u64>()
                .map(Value::U64)
                .map_err(|_| err("E_DAG_INPUT", "expected U64")),
            Type::Bool => match s.as_str() {
                "true" => Ok(Value::Bool(true)),
                "false" => Ok(Value::Bool(false)),
                _ => Err(err("E_DAG_INPUT", "expected true or false")),
            },
        })
        .collect()
}

/// Return a source-bound typed dependency plan only after pinned Lean accepts.
pub fn check_compiler_dag(source: &str) -> Result<String, Diagnostic> {
    let p = prepare(source)?;
    let mut text = certificate(&p.code, &p.graph, &p.params, p.result);
    text.push_str("end NiyamDagGenerated\n");
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&text, &lean, &[GRAPH_REPORT])?;
    p.graph.display()
}

/// Execute with checked arithmetic, compare the independent AST evaluator,
/// then ask Lean to replay the exact input and graph/stack outcome.
pub fn execute_compiler_dag(source: &str, args: &[String]) -> Result<Value, Diagnostic> {
    let p = prepare(source)?;
    let inputs = parse_inputs(&p.params, args)?;
    let actual = p.graph.eval(&inputs);
    let reference = niyam_eval::evaluate_main_with_args(&p.program, &inputs);
    let agree = match (&actual, &reference) {
        (Ok(a), Ok(b)) => a == b,
        (Err(a), Err(b)) => a.code == b.code,
        _ => false,
    };
    if !agree {
        return Err(err(
            "E_DAG_MISMATCH",
            "host DAG and source evaluator disagree",
        ));
    }
    let mut text = certificate(&p.code, &p.graph, &p.params, p.result);
    add_execution(&mut text, &inputs, &actual)?;
    text.push_str("end NiyamDagGenerated\n");
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_reports(&text, &lean, &[GRAPH_REPORT, RUN_REPORT])?;
    actual
}

#[cfg(test)]
mod tests {
    use super::*;
    const EXAMPLE: &str = include_str!("../../../examples/compiler_dag.nym");

    #[test]
    fn typed_plan_and_reference_agreement() {
        let p = prepare(EXAMPLE).unwrap();
        let (order, levels) = p.graph.plan().unwrap();
        assert_eq!(order.len(), p.graph.nodes.len());
        assert!(levels.iter().any(|&level| level > 1));
        assert!(p.graph.nodes.iter().any(|n| n.effect.is_some()));
        for a in [0, 1, 20, u64::MAX] {
            for b in [0, 2, 3] {
                let inputs = [Value::U64(a), Value::U64(b), Value::Bool(true)];
                let actual = p.graph.eval(&inputs);
                let reference = niyam_eval::evaluate_main_with_args(&p.program, &inputs);
                match (actual, reference) {
                    (Ok(a), Ok(b)) => assert_eq!(a, b),
                    (Err(a), Err(b)) => assert_eq!(a.code, b.code),
                    other => panic!("disagreement: {other:?}"),
                }
            }
        }
    }
    #[test]
    fn reject_non_eager_and_preserve_unused_failure() {
        for s in [
            "fn main() -> U64 { if true { 1 } else { 1 / 0 } }",
            "fn main() -> Bool { false && (1 / 0 == 0) }",
            "fn main(x: U64) -> U64 requires x <= 4 { x }",
        ] {
            assert!(prepare(s).is_err(), "{s}");
        }
        let p = prepare("fn main() -> U64 { let x = 1 / 0; let y = 0 - 1; 42 }").unwrap();
        assert_eq!(p.graph.eval(&[]).unwrap_err().code, "E_DIV_ZERO");
        let p = prepare("fn main() -> U64 { let x = 0 - 1; let y = 1 / 0; 42 }").unwrap();
        assert_eq!(p.graph.eval(&[]).unwrap_err().code, "E_ARITH");
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn exact_graph_and_execution_certificate_tamper() {
        let plan = check_compiler_dag(EXAMPLE).unwrap();
        assert!(plan.contains("fault_predecessor"));
        assert_eq!(
            execute_compiler_dag(EXAMPLE, &["2".into(), "3".into(), "true".into()]).unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            execute_compiler_dag(EXAMPLE, &[u64::MAX.to_string(), "3".into(), "true".into()])
                .unwrap_err()
                .code,
            "E_ARITH"
        );
        let p = prepare(EXAMPLE).unwrap();
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        let mut forged = p.graph.clone();
        let id = forged
            .nodes
            .iter()
            .position(|n| n.effect.is_some())
            .unwrap();
        forged.nodes[id].effect = None;
        let mut text = certificate(&p.code, &forged, &p.params, p.result);
        text.push_str("end NiyamDagGenerated\n");
        assert!(check_reports(&text, &lean, &[GRAPH_REPORT]).is_err());
        let mut forged = p.graph.clone();
        forged.nodes[0].ty = Type::Bool;
        let mut text = certificate(&p.code, &forged, &p.params, p.result);
        text.push_str("end NiyamDagGenerated\n");
        assert!(check_reports(&text, &lean, &[GRAPH_REPORT]).is_err());
    }
}
