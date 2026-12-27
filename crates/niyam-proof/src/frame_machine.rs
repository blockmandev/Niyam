//! M8.6: checked named leases, variable native frame and register spills.
use super::{AXIOM_REPORT, check_reports, check_text, env, err};
use niyam_syntax::{Diagnostic, Expr, ExprKind, Op, Type};
use std::collections::{HashMap, HashSet};

const MODEL: &str = include_str!("../../../proofs/FrameMachine.lean");
const DECIDE: &str = "(of_decide_eq_true rfl)";
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameOp {
    LoadA(u8),
    LoadC(u8),
    StoreA(u8),
    AddImmediate(u32),
    AddC,
    Literal(u32),
}
impl FrameOp {
    fn lean(self) -> String {
        match self {
            Self::LoadA(d) => format!("(.loadA {d})"),
            Self::LoadC(d) => format!("(.loadC {d})"),
            Self::StoreA(d) => format!("(.storeA {d})"),
            Self::AddImmediate(k) => format!("(.addImmediate {k})"),
            Self::AddC => ".addC".into(),
            Self::Literal(k) => format!("(.literal {k})"),
        }
    }
}
#[derive(Clone)]
struct Lease {
    id: usize,
    offset: u8,
    bound: u64,
    expr: String,
}
pub struct CheckedFrame {
    source: String,
    text: String,
    limit: u64,
    frame: u8,
    ops: Vec<FrameOp>,
}
impl CheckedFrame {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn limit(&self) -> u64 {
        self.limit
    }
    pub fn frame_bytes(&self) -> u8 {
        self.frame
    }
    pub fn ops(&self) -> &[FrameOp] {
        &self.ops
    }
    pub fn certify(&self, bytes: &[u8]) -> Result<String, Diagnostic> {
        if bytes.len() > 512 {
            return Err(scope());
        }
        let list = bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let f = self.frame;
        let l = self.limit;
        let text = format!(
            r#"{}
namespace NiyamGenerated
open NiyamFrameMachine
def frameBytes : List Nat := [{list}]
theorem exact_frame_decode : decodeCore frameBytes = some ({f},instructions) := rfl
theorem frame_machine_ok (n base : Nat) (hn : n≤{l}) (ha : base%8=0) (hw : base+{f}<wordLimit) :
    ∃ out exit, decodeCore frameBytes=some ({f},instructions) ∧
      allocate {f} (base+{f}) n=some ⟨base,base+{f},{f},⟨n,0,fun _=>none⟩⟩ ∧
      SafeTrace {f} base instructions ⟨n,0,fun _=>none⟩ out ∧
      release {f} ⟨base,base+{f},{f},out⟩=some exit ∧ exit.a=eval n expected ∧
      exit.rsp=base+{f} ∧ exit.live=false ∧ validFrame {f} ∧ base%8=0 ∧ base+{f}<wordLimit := by
  exact decoded_safe frameBytes {f} {l} n base instructions finalSym expected
    exact_frame_decode exact_symbolic exact_result hn {DECIDE} ha hw
#print axioms exact_frame_decode
#print axioms frame_machine_ok
end NiyamGenerated
"#,
            self.text
        );
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        check_reports(
            &text,
            &lean,
            &[
                AXIOM_REPORT,
                "'NiyamGenerated.exact_lease_plan' does not depend on any axioms",
                "'NiyamGenerated.exact_symbolic' does not depend on any axioms",
                "'NiyamGenerated.exact_result' does not depend on any axioms",
                "'NiyamGenerated.exact_frame_decode' does not depend on any axioms",
                "'NiyamGenerated.frame_machine_ok' does not depend on any axioms",
            ],
        )?;
        Ok(text)
    }
}
fn scope() -> Diagnostic {
    err(
        "E_FRAME_SCOPE",
        "expected unary U64 main, first local equals input, subsequent literal/read/add/move locals, return a live local",
    )
}
fn name(e: &Expr) -> Result<&str, Diagnostic> {
    match &e.kind {
        ExprKind::Name(n) => Ok(n),
        ExprKind::Call(f, args) if f == "borrow" => {
            let [a] = args.as_slice() else {
                return Err(scope());
            };
            if let ExprKind::Name(n) = &a.kind {
                Ok(n)
            } else {
                Err(scope())
            }
        }
        _ => Err(scope()),
    }
}
fn bound(e: &Expr, what: &str) -> Result<u64, Diagnostic> {
    if let ExprKind::Binary(Op::Le, a, b) = &e.kind
        && matches!(&a.kind,ExprKind::Name(n) if n==what)
        && let ExprKind::Number(k) = b.kind
    {
        return Ok(k);
    }
    Err(scope())
}
fn get<'a>(live: &'a HashMap<String, Lease>, n: &str) -> Result<&'a Lease, Diagnostic> {
    live.get(n)
        .ok_or_else(|| err("E_FRAME_LIFETIME", format!("local {n} is unknown or moved")))
}
fn prepare(source: &str) -> Result<CheckedFrame, Diagnostic> {
    let p = niyam_syntax::parse(source)?;
    let [f] = p.functions.as_slice() else {
        return Err(scope());
    };
    let [(param, _, Type::U64)] = f.params.as_slice() else {
        return Err(scope());
    };
    if f.name != "main" || f.result != Type::U64 || param == "result" {
        return Err(scope());
    }
    let limit = bound(f.requires.as_ref().ok_or_else(scope)?, param)?;
    let post = bound(f.ensures.as_ref().ok_or_else(scope)?, "result")?;
    let Some((first, _, expr)) = f.body.bindings.first() else {
        return Err(scope());
    };
    if !matches!(&expr.kind,ExprKind::Name(n) if n==param)
        || first == param
        || first == "result"
        || f.body.bindings.len() > 16
    {
        return Err(scope());
    }
    let mut live = HashMap::from([(
        first.clone(),
        Lease {
            id: 0,
            offset: 0,
            bound: limit,
            expr: ".input".into(),
        },
    )]);
    let mut used = HashSet::from([param.clone(), first.clone(), "result".to_owned()]);
    let mut slots = 1u8;
    let mut ops = vec![FrameOp::StoreA(0)];
    let mut bindings = Vec::new();
    for (id, (dst, _, e)) in f.body.bindings.iter().enumerate().skip(1) {
        if !used.insert(dst.clone()) {
            return Err(err(
                "E_FRAME_LIFETIME",
                "binding names must be unique, even after a move",
            ));
        }
        if let ExprKind::Call(fun, args) = &e.kind
            && fun == "move"
        {
            let [arg] = args.as_slice() else {
                return Err(scope());
            };
            let ExprKind::Name(old) = &arg.kind else {
                return Err(scope());
            };
            let mut lease = live
                .remove(old)
                .ok_or_else(|| err("E_FRAME_LIFETIME", "cannot move unknown or moved local"))?;
            bindings.push(format!("(.move {})", lease.id));
            lease.id = id;
            live.insert(dst.clone(), lease);
            continue;
        }
        if slots >= 8 {
            return Err(err("E_FRAME_LIMIT", "at most eight owned word slots"));
        }
        let (new_bound, ex, binding) = match &e.kind {
            ExprKind::Number(k) => {
                let k = u32::try_from(*k)
                    .map_err(|_| err("E_FRAME_IMMEDIATE", "literal must fit U32"))?;
                ops.push(FrameOp::Literal(k));
                (
                    u64::from(k),
                    format!("(.lit {k})"),
                    format!("(.literal {k})"),
                )
            }
            ExprKind::Binary(Op::Add, a, b) => {
                let x = get(&live, name(a)?)?;
                ops.push(FrameOp::LoadA(x.offset));
                if let ExprKind::Number(k) = b.kind {
                    let k = u32::try_from(k)
                        .ok()
                        .filter(|n| *n < 2147483648)
                        .ok_or_else(|| {
                            err(
                                "E_FRAME_IMMEDIATE",
                                "add literal must fit nonnegative signed32",
                            )
                        })?;
                    ops.push(FrameOp::AddImmediate(k));
                    (
                        x.bound
                            .checked_add(u64::from(k))
                            .ok_or_else(|| err("E_FRAME_ARITH", "addition may overflow"))?,
                        format!("(.add {} (.lit {k}))", x.expr),
                        format!("(.plus {} {k})", x.id),
                    )
                } else {
                    let y = get(&live, name(b)?)?;
                    ops.push(FrameOp::LoadC(y.offset));
                    ops.push(FrameOp::AddC);
                    (
                        x.bound
                            .checked_add(y.bound)
                            .ok_or_else(|| err("E_FRAME_ARITH", "addition may overflow"))?,
                        format!("(.add {} {})", x.expr, y.expr),
                        format!("(.sum {} {})", x.id, y.id),
                    )
                }
            }
            _ => {
                let x = get(&live, name(e)?)?;
                ops.push(FrameOp::LoadA(x.offset));
                (x.bound, x.expr.clone(), format!("(.copy {})", x.id))
            }
        };
        let offset = slots * 8;
        slots += 1;
        ops.push(FrameOp::StoreA(offset));
        live.insert(
            dst.clone(),
            Lease {
                id,
                offset,
                bound: new_bound,
                expr: ex,
            },
        );
        bindings.push(binding);
    }
    let out = get(&live, name(&f.body.result)?)?;
    if out.bound > post {
        return Err(err("E_FRAME_POST", "declared result bound is too narrow"));
    }
    ops.push(FrameOp::LoadA(out.offset));
    let frame = slots * 8;
    let bs = bindings.join(",");
    let instructions = ops.iter().map(|op| op.lean()).collect::<Vec<_>>().join(",");
    let (out_id, expected) = (out.id, &out.expr);
    let text = format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamFrameMachine
def bindings : List Binding := [{bs}]
def instructions : List Op := [{instructions}]
def expected : Expr := {expected}
theorem exact_lease_plan : validatePlan bindings {out_id}=some ({frame},instructions,expected) := rfl
def finalSym : Sym := (symRun {frame} {limit} instructions startSym).getD startSym
theorem exact_symbolic : symRun {frame} {limit} instructions startSym=some finalSym := rfl
theorem exact_result : finalSym.a=expected := rfl
theorem program_ok (n : Nat) (hn : n≤{limit}) : eval n expected≤{post} := by
  exact Nat.le_trans (eval_mono expected n {limit} hn) {DECIDE}
#print axioms exact_lease_plan
#print axioms exact_symbolic
#print axioms exact_result
#print axioms program_ok
end NiyamGenerated
"#
    );
    Ok(CheckedFrame {
        source: source.to_owned(),
        text,
        limit,
        frame,
        ops,
    })
}
pub fn check_frame(source: &str) -> Result<CheckedFrame, Diagnostic> {
    let p = prepare(source)?;
    let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
    check_text(&p.text, &lean)?;
    Ok(p)
}
#[cfg(test)]
mod tests {
    use super::*;
    const GOOD: &str = include_str!("../../../examples/frame_locals.nym");
    const WIDE: &str = include_str!("../../../examples/frame_boundary.nym");
    #[test]
    fn frame_scope_and_lifetimes() {
        assert_eq!(prepare(GOOD).unwrap().frame, 40);
        assert_eq!(prepare(WIDE).unwrap().frame, 32);
        for bad in [
            GOOD.replace("borrow(renamed)", "borrow(first)"),
            GOOD.replace("let extra = combined + 3", "let extra = move(first)"),
            GOOD.replace("let extra = combined + 3", "let second = combined + 3"),
            GOOD.replace("3000017", "1"),
            WIDE.replace("9223372036854775807", "9223372036854775808"),
        ] {
            assert!(prepare(&bad).is_err(), "{bad}");
        }
    }
    #[test]
    #[ignore = "requires pinned Lean"]
    fn frame_source_and_bad_lease_witness() {
        let p = check_frame(GOOD).unwrap();
        assert!(check_frame(WIDE).is_ok());
        // Independent decoder: exact minimal one-slot source, then corrupt an
        // aligned displacement, the clear-ECX prefix or the release size.
        let simple =
            "fn main(n: U64) -> U64 requires n <= 10 ensures result <= 10 { let a = n; a }";
        let q = check_frame(simple).unwrap();
        let bytes = [
            72, 131, 236, 8, 49, 201, 72, 137, 68, 36, 0, 72, 139, 68, 36, 0, 72, 131, 196, 8,
        ];
        assert!(q.certify(&bytes).is_ok());
        for pos in [3, 5, 10, 15, 19] {
            let mut forged = bytes;
            forged[pos] ^= 8;
            assert!(q.certify(&forged).is_err(), "mutated byte {pos}");
        }
        let bad = p.text.replace("(.sum 1 2)", "(.sum 1 0)");
        assert_ne!(bad, p.text);
        let lean = env::var_os("NIYAM_LEAN").unwrap_or_else(|| "lean".into());
        assert!(check_text(&bad, &lean).is_err());
    }
}
