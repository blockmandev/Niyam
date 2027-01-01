//! Symbolic proof state: interval bounds, relational facts, equality aliases,
//! contradiction detection, and predicate learning for universal helper proofs.
use niyam_eval::BigNat;
use niyam_syntax::Op;

use super::{
    BoolFact, Bounds, EqAlias, NumShape, PredShape, ProofState, RelFact, SymNum, big_one,
    spec_num_rel,
};

impl ProofState {
    /// Allocate a fresh local Lean hypothesis identifier with `prefix`.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("{prefix}{id}")
    }

    /// Look up the freshest bounds for `num` (incorporating any branch/precondition
    /// tightenings applied to its tracked variable slot).
    ///
    /// Topic: modular universal proof generation
    pub(super) fn refresh_num(&self, num: &SymNum) -> SymNum {
        let mut out = num.clone();
        if let NumShape::Slot(slot_id) = num.shape
            && let Some(slot) = self.slots.get(slot_id)
        {
            out.bounds = slot.bounds.clone();
        }
        out
    }

    /// Look up a statically known Boolean assignment for `term`.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn known_bool(&self, term: &str) -> Option<(bool, String)> {
        self.bool_facts
            .iter()
            .rev()
            .find(|f| f.term == term)
            .map(|f| (f.value, f.proof.clone()))
    }

    /// Tighten a tracked slot's lower bound if `new_lo` strictly improves it.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn tighten_lo(&mut self, slot_id: usize, new_lo: BigNat, proof: String) {
        if let Some(slot) = self.slots.get_mut(slot_id)
            && new_lo > slot.bounds.lo
        {
            slot.bounds.lo = new_lo;
            slot.bounds.lo_proof = proof;
        }
    }

    /// Tighten a tracked slot's upper bound if `new_hi` strictly improves it.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn tighten_hi(&mut self, slot_id: usize, new_hi: BigNat, proof: String) {
        if let Some(slot) = self.slots.get_mut(slot_id)
            && new_hi < slot.bounds.hi
        {
            slot.bounds.hi = new_hi;
            slot.bounds.hi_proof = proof;
        }
    }

    /// Check whether any tracked variable slot has an empty interval (`lo > hi`);
    /// called by `ProofState::contradiction_proof`.
    ///
    /// Topic: modular universal proof generation
    fn slot_contradiction(&self) -> Option<String> {
        for slot in &self.slots {
            if slot.bounds.lo > slot.bounds.hi {
                return Some(format!(
                    "Nat.not_le_of_gt (by decide : {} < {}) (Nat.le_trans ({}) ({}))",
                    slot.bounds.hi, slot.bounds.lo, slot.bounds.lo_proof, slot.bounds.hi_proof
                ));
            }
        }
        None
    }

    /// Check whether two recorded Boolean facts contradict each other on the same term;
    /// called by `ProofState::contradiction_proof`.
    ///
    /// Topic: modular universal proof generation
    fn bool_contradiction(&self) -> Option<String> {
        for (i, a) in self.bool_facts.iter().enumerate() {
            for b in &self.bool_facts[i + 1..] {
                if a.term == b.term && a.value != b.value {
                    let (t_proof, f_proof) = if a.value {
                        (&a.proof, &b.proof)
                    } else {
                        (&b.proof, &a.proof)
                    };
                    return Some(format!(
                        "Bool.noConfusion (({t_proof}).symm.trans ({f_proof}))"
                    ));
                }
            }
        }
        None
    }

    /// Check whether a single relational fact conflicts with another fact in `self.rel_facts`;
    /// called by `ProofState::rel_contradiction`.
    ///
    /// Topic: modular universal proof generation
    fn pair_rel_contradiction(&self, f: &RelFact) -> Option<String> {
        for g in &self.rel_facts {
            if f.op == Op::Lt && g.op == Op::Le && g.lhs == f.rhs && g.rhs == f.lhs {
                return Some(format!("Nat.not_lt_of_ge ({}) ({})", g.proof, f.proof));
            }
            if f.op == Op::Lt && g.op == Op::Eq && g.lhs == f.lhs && g.rhs == f.rhs {
                return Some(format!(
                    "Nat.lt_irrefl {} (({}) ▸ ({}))",
                    f.rhs, g.proof, f.proof
                ));
            }
            if f.op == Op::Ne && g.op == Op::Eq && g.lhs == f.lhs && g.rhs == f.rhs {
                return Some(format!("({}) ({})", f.proof, g.proof));
            }
        }
        None
    }

    /// Check whether recorded relational `Nat` facts imply `False`; called by
    /// `ProofState::contradiction_proof`.
    ///
    /// Topic: modular universal proof generation
    fn rel_contradiction(&self) -> Option<String> {
        for f in &self.rel_facts {
            if f.lhs == f.rhs && matches!(f.op, Op::Lt | Op::Gt) {
                return Some(format!("Nat.lt_irrefl {} ({})", f.lhs, f.proof));
            }
            if f.lhs == f.rhs && f.op == Op::Ne {
                return Some(format!("({}) rfl", f.proof));
            }
            if let Some(p) = self.pair_rel_contradiction(f) {
                return Some(p);
            }
        }
        None
    }

    /// Check whether the current path assumptions are provably contradictory and,
    /// if so, return a Lean proof term of `False`.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn contradiction_proof(&self) -> Option<String> {
        self.slot_contradiction()
            .or_else(|| self.bool_contradiction())
            .or_else(|| self.rel_contradiction())
    }

    /// Check recorded relational facts for direct evidence of `a ≤ b`; called by `prove_le`.
    ///
    /// Topic: modular universal proof generation
    fn prove_le_rel_facts(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        for f in &self.rel_facts {
            if f.lhs == a.term && f.rhs == b.term {
                match f.op {
                    Op::Le => return Some(f.proof.clone()),
                    Op::Lt => return Some(format!("Nat.le_of_lt ({})", f.proof)),
                    Op::Eq => return Some(format!("Nat.le_of_eq ({})", f.proof)),
                    _ => {}
                }
            }
            if f.lhs == b.term && f.rhs == a.term {
                match f.op {
                    Op::Ge => return Some(f.proof.clone()),
                    Op::Gt => return Some(format!("Nat.le_of_lt ({})", f.proof)),
                    Op::Eq => return Some(format!("Nat.le_of_eq ({}).symm", f.proof)),
                    _ => {}
                }
            }
        }
        None
    }

    /// Check structural `Nat` identities (`x / d ≤ x`, `x - y ≤ x`, `x ≤ x + k`);
    /// called by `prove_le` and `prove_le_direct`.
    ///
    /// Topic: modular universal proof generation
    fn prove_le_structural(a: &SymNum, b: &SymNum) -> Option<String> {
        if let NumShape::DivOf { num_term, den_term } = &a.shape
            && num_term == &b.term
        {
            return Some(format!("nat_div_le_self ({num_term}) ({den_term})"));
        }
        if let NumShape::SubOf { lhs_term, rhs_term } = &a.shape
            && lhs_term == &b.term
        {
            return Some(format!("Nat.sub_le ({lhs_term}) ({rhs_term})"));
        }
        if let NumShape::AddConst {
            base_term,
            offset,
            eq_proof,
            ..
        } = &b.shape
            && base_term == &a.term
        {
            let base_le = format!("Nat.le_add_right ({base_term}) {offset}");
            return Some(match eq_proof {
                Some(ep) => format!("Nat.le_trans ({base_le}) (Nat.le_of_eq ({ep}).symm)"),
                None => base_le,
            });
        }
        None
    }

    /// Try proving `a ≤ b` after one-step equality alias expansion on either side;
    /// called by `prove_le`.
    ///
    /// Topic: modular universal proof generation
    fn prove_le_via_alias(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        for al in &self.eq_aliases {
            if al.alias == a.term {
                let expanded = SymNum {
                    term: al.target.clone(),
                    bounds: a.bounds.clone(),
                    eval: String::new(),
                    shape: al.target_shape.clone(),
                };
                if let Some(p) = self.prove_le_direct(&expanded, b) {
                    return Some(format!("Nat.le_trans (Nat.le_of_eq ({})) ({p})", al.proof));
                }
            }
            if al.alias == b.term {
                let expanded = SymNum {
                    term: al.target.clone(),
                    bounds: b.bounds.clone(),
                    eval: String::new(),
                    shape: al.target_shape.clone(),
                };
                if let Some(p) = self.prove_le_direct(a, &expanded) {
                    return Some(format!(
                        "Nat.le_trans ({p}) (Nat.le_of_eq ({}).symm)",
                        al.proof
                    ));
                }
            }
        }
        None
    }

    /// Attempt to construct an axiom-free Lean proof of `a ≤ b` using intervals,
    /// structural identities, aliases, or recorded relational facts.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn prove_le(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        let a = self.refresh_num(a);
        let b = self.refresh_num(b);
        if a.term == b.term {
            return Some(format!("Nat.le_refl ({})", a.term));
        }
        if a.bounds.hi <= b.bounds.lo {
            return Some(format!(
                "Nat.le_trans ({}) (Nat.le_trans (by decide : {} ≤ {}) ({}))",
                a.bounds.hi_proof, a.bounds.hi, b.bounds.lo, b.bounds.lo_proof
            ));
        }
        if let Some(eq_p) = self.prove_eq(&a, &b) {
            return Some(format!("Nat.le_of_eq ({eq_p})"));
        }
        self.prove_le_rel_facts(&a, &b)
            .or_else(|| Self::prove_le_structural(&a, &b))
            .or_else(|| self.prove_le_via_alias(&a, &b))
    }

    /// Non-recursive helper for `prove_le_via_alias` after a single alias expansion.
    ///
    /// Topic: modular universal proof generation
    fn prove_le_direct(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        if a.term == b.term {
            return Some(format!("Nat.le_refl ({})", a.term));
        }
        if a.bounds.hi <= b.bounds.lo {
            return Some(format!(
                "Nat.le_trans ({}) (Nat.le_trans (by decide : {} ≤ {}) ({}))",
                a.bounds.hi_proof, a.bounds.hi, b.bounds.lo, b.bounds.lo_proof
            ));
        }
        Self::prove_le_structural(a, b).or_else(|| self.prove_le_rel_facts(a, b))
    }

    /// Attempt to construct an axiom-free Lean proof of `a < b`.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn prove_lt(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        let a = self.refresh_num(a);
        let b = self.refresh_num(b);
        if a.bounds.hi < b.bounds.lo {
            return Some(format!(
                "Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt ({}) (by decide : {} < {})) ({})",
                a.bounds.hi_proof, a.bounds.hi, b.bounds.lo, b.bounds.lo_proof
            ));
        }
        for f in &self.rel_facts {
            if f.lhs == a.term && f.rhs == b.term && f.op == Op::Lt {
                return Some(f.proof.clone());
            }
            if f.lhs == b.term && f.rhs == a.term && f.op == Op::Gt {
                return Some(f.proof.clone());
            }
        }
        if let NumShape::AddConst {
            base_term,
            offset,
            eq_proof,
            ..
        } = &b.shape
            && base_term == &a.term
            && !offset.is_zero()
        {
            let base_lt = format!(
                "Nat.lt_of_lt_of_le (Nat.lt_succ_self ({base_term})) (Nat.add_le_add_left (by decide : 1 ≤ {offset}) ({base_term}))"
            );
            return Some(match eq_proof {
                Some(ep) => format!("Nat.lt_of_lt_of_eq ({base_lt}) ({ep}).symm"),
                None => base_lt,
            });
        }
        None
    }

    /// Normalize a term via recorded `EqAlias` chains and `Nat.add_assoc` into
    /// `(canonical_base, offset, proof_term_eq_canonical)` when it is an additive
    /// constant shift; called by `prove_eq_normalized`.
    ///
    /// Topic: modular universal proof generation
    fn normalize_add_const(&self, n: &SymNum, depth: usize) -> Option<(String, BigNat, String)> {
        if depth > 8 {
            return None;
        }
        for al in &self.eq_aliases {
            if al.alias == n.term {
                let target_num = SymNum {
                    term: al.target.clone(),
                    bounds: n.bounds.clone(),
                    eval: String::new(),
                    shape: al.target_shape.clone(),
                };
                if let Some((base, off, tp)) = self.normalize_add_const(&target_num, depth + 1) {
                    return Some((base, off, format!("({}).trans ({tp})", al.proof)));
                }
                return Some((al.target.clone(), BigNat::zero(), al.proof.clone()));
            }
        }
        let NumShape::AddConst {
            base_term,
            offset,
            eq_proof,
            ..
        } = &n.shape
        else {
            return None;
        };
        let self_eq = eq_proof
            .clone()
            .unwrap_or_else(|| format!("(rfl : {} = ({} + {}))", n.term, base_term, offset));
        for al in &self.eq_aliases {
            if al.alias == *base_term {
                return self.compose_aliased_add(al, &n.bounds, offset, &self_eq, depth);
            }
        }
        Some((base_term.clone(), offset.clone(), self_eq))
    }

    /// Combine a `base_term` equality alias with an outer `+ offset` shift via
    /// `Nat.add_assoc`; called by `normalize_add_const`.
    ///
    /// Topic: modular universal proof generation
    fn compose_aliased_add(
        &self,
        al: &EqAlias,
        bounds: &Bounds,
        offset: &BigNat,
        self_eq: &str,
        depth: usize,
    ) -> Option<(String, BigNat, String)> {
        let inner_num = SymNum {
            term: al.target.clone(),
            bounds: bounds.clone(),
            eval: String::new(),
            shape: al.target_shape.clone(),
        };
        if let Some((root, off2, tp)) = self.normalize_add_const(&inner_num, depth + 1) {
            let total = off2.checked_add(offset)?;
            let step1 = format!(
                "({self_eq}).trans (congrArg (fun z => z + {offset}) (({}).trans ({tp})))",
                al.proof
            );
            if off2.is_zero() {
                return Some((root, total, step1));
            }
            let assoc = format!("Nat.add_assoc ({root}) {off2} {offset}");
            return Some((root, total, format!("({step1}).trans ({assoc})")));
        }
        let step = format!(
            "({self_eq}).trans (congrArg (fun z => z + {offset}) ({}))",
            al.proof
        );
        Some((al.target.clone(), offset.clone(), step))
    }

    /// Check recorded equality facts and alias pairs for direct equality `a = b`;
    /// called by `prove_eq`.
    ///
    /// Topic: modular universal proof generation
    fn prove_eq_direct(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        for f in &self.rel_facts {
            if f.op == Op::Eq && f.lhs == a.term && f.rhs == b.term {
                return Some(f.proof.clone());
            }
            if f.op == Op::Eq && f.lhs == b.term && f.rhs == a.term {
                return Some(format!("({}).symm", f.proof));
            }
        }
        for al in &self.eq_aliases {
            if al.alias == a.term && al.target == b.term {
                return Some(al.proof.clone());
            }
            if al.alias == b.term && al.target == a.term {
                return Some(format!("({}).symm", al.proof));
            }
        }
        None
    }

    /// Compare normalized additive-shift forms of `a` and `b` for equality;
    /// called by `prove_eq`.
    ///
    /// Topic: modular universal proof generation
    fn prove_eq_normalized(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        let na = self.normalize_add_const(a, 0);
        let nb = self.normalize_add_const(b, 0);
        match (na, nb) {
            (Some((ba, oa, pa)), Some((bb, ob, pb))) if ba == bb && oa == ob => {
                Some(format!("({pa}).trans ({pb}).symm"))
            }
            (Some((ba, oa, pa)), None) if ba == b.term && oa.is_zero() => Some(pa),
            (None, Some((bb, ob, pb))) if bb == a.term && ob.is_zero() => {
                Some(format!("({pb}).symm"))
            }
            _ => None,
        }
    }

    /// Attempt to construct an axiom-free Lean proof of `a = b`.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn prove_eq(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        let a = self.refresh_num(a);
        let b = self.refresh_num(b);
        if a.term == b.term {
            return Some(format!("(rfl : {} = {})", a.term, b.term));
        }
        if let Some(p) = self.prove_eq_direct(&a, &b) {
            return Some(p);
        }
        if let Some(p) = self.prove_eq_normalized(&a, &b) {
            return Some(p);
        }
        if a.bounds.hi == a.bounds.lo && b.bounds.hi == b.bounds.lo && a.bounds.lo == b.bounds.lo {
            let le1 = format!(
                "Nat.le_trans ({}) ({})",
                a.bounds.hi_proof, b.bounds.lo_proof
            );
            let le2 = format!(
                "Nat.le_trans ({}) ({})",
                b.bounds.hi_proof, a.bounds.lo_proof
            );
            return Some(format!("Nat.le_antisymm ({le1}) ({le2})"));
        }
        None
    }

    /// Attempt to construct an axiom-free Lean proof of `a ≠ b`.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn prove_ne(&self, a: &SymNum, b: &SymNum) -> Option<String> {
        let a = self.refresh_num(a);
        let b = self.refresh_num(b);
        if let Some(hlt) = self.prove_lt(&a, &b) {
            return Some(format!("Nat.ne_of_lt ({hlt})"));
        }
        if let Some(hgt) = self.prove_lt(&b, &a) {
            return Some(format!("Nat.ne_of_gt ({hgt})"));
        }
        for f in &self.rel_facts {
            if f.op == Op::Ne && f.lhs == a.term && f.rhs == b.term {
                return Some(f.proof.clone());
            }
            if f.op == Op::Ne && f.lhs == b.term && f.rhs == a.term {
                return Some(format!("Ne.symm ({})", f.proof));
            }
        }
        None
    }

    /// Prove `1 ≤ n` (nonzero divisor) from interval bounds or relational facts.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn prove_pos(&self, n: &SymNum) -> Option<String> {
        let n = self.refresh_num(n);
        if n.bounds.lo >= big_one() {
            return Some(format!(
                "Nat.le_trans (by decide : 1 ≤ {}) ({})",
                n.bounds.lo, n.bounds.lo_proof
            ));
        }
        let zero = SymNum {
            term: "0".into(),
            bounds: Bounds {
                lo: BigNat::zero(),
                hi: BigNat::zero(),
                lo_proof: "Nat.le_refl 0".into(),
                hi_proof: "Nat.le_refl 0".into(),
            },
            eval: String::new(),
            shape: NumShape::Const(BigNat::zero()),
        };
        if let Some(hne) = self.prove_ne(&n, &zero) {
            return Some(format!("nat_pos_of_ne_zero ({hne})"));
        }
        self.prove_lt(&zero, &n)
    }

    /// Learn a Boolean equality/inequality comparison against a literal `true`/`false`;
    /// called by `learn_pred`.
    ///
    /// Topic: modular universal proof generation
    fn learn_bool_eq(
        &mut self,
        op: Op,
        terms: (&str, &str),
        want_true: bool,
        h_eq: &str,
        emit: (&str, &mut String),
    ) {
        let (lhs_term, rhs_term) = terms;
        let (indent, out) = emit;
        if rhs_term != "true" && rhs_term != "false" {
            return;
        }
        let eq_holds = (op == Op::Eq && want_true) || (op == Op::Ne && !want_true);
        let rhs_val = rhs_term == "true";
        let lhs_val = if eq_holds { rhs_val } else { !rhs_val };
        let h = self.fresh("hbeq");
        let prop = if op == Op::Eq {
            format!("{lhs_term} = {rhs_term}")
        } else {
            format!("{lhs_term} ≠ {rhs_term}")
        };
        let raw = if want_true {
            format!("of_decide_eq_true ({h_eq})")
        } else {
            format!("of_decide_eq_false ({h_eq})")
        };
        let shown = if want_true {
            prop
        } else {
            format!("¬ ({prop})")
        };
        out.push_str(&format!("{indent}have {h} : {shown} := {raw}\n"));
        let hv = self.fresh("hbv");
        out.push_str(&format!(
            "{indent}have {hv} : {lhs_term} = {lhs_val} := by cases {lhs_term} <;> first | rfl | exact False.elim (by cases {h})\n"
        ));
        self.bool_facts.push(BoolFact {
            term: lhs_term.to_owned(),
            value: lhs_val,
            proof: hv,
        });
    }

    /// Invert a negated numeric comparison `¬ (lhs op rhs)` into a positive relation
    /// hypothesis and record it; called by `learn_num_cmp`.
    ///
    /// Topic: modular universal proof generation
    fn learn_negated_num_cmp(
        &mut self,
        op: Op,
        lhs: &SymNum,
        rhs: &SymNum,
        hnot: String,
        indent: &str,
        out: &mut String,
    ) {
        let h = self.fresh("hcmp");
        match op {
            Op::Lt => {
                out.push_str(&format!(
                    "{indent}have {h} : {} ≤ {} := nat_le_of_not_lt {hnot}\n",
                    rhs.term, lhs.term
                ));
                self.record_num_rel(Op::Le, rhs, lhs, h, indent, out);
            }
            Op::Le => {
                out.push_str(&format!(
                    "{indent}have {h} : {} < {} := nat_lt_of_not_le {hnot}\n",
                    rhs.term, lhs.term
                ));
                self.record_num_rel(Op::Lt, rhs, lhs, h, indent, out);
            }
            Op::Gt => {
                out.push_str(&format!(
                    "{indent}have {h} : {} ≤ {} := nat_le_of_not_lt {hnot}\n",
                    lhs.term, rhs.term
                ));
                self.record_num_rel(Op::Le, lhs, rhs, h, indent, out);
            }
            Op::Ge => {
                out.push_str(&format!(
                    "{indent}have {h} : {} < {} := nat_lt_of_not_le {hnot}\n",
                    lhs.term, rhs.term
                ));
                self.record_num_rel(Op::Lt, lhs, rhs, h, indent, out);
            }
            Op::Eq => self.record_num_rel(Op::Ne, lhs, rhs, hnot, indent, out),
            Op::Ne => {
                out.push_str(&format!(
                    "{indent}have {h} : {} = {} := Decidable.of_not_not {hnot}\n",
                    lhs.term, rhs.term
                ));
                self.record_num_rel(Op::Eq, lhs, rhs, h, indent, out);
            }
            _ => {}
        }
    }

    /// Learn a positive or negated numeric comparison hypothesis from `PredShape::NumCmp`;
    /// called by `learn_pred`.
    ///
    /// Topic: modular universal proof generation
    fn learn_num_cmp(
        &mut self,
        op: Op,
        operands: (&SymNum, &SymNum),
        want_true: bool,
        h_eq: &str,
        emit: (&str, &mut String),
    ) {
        let (lhs, rhs) = operands;
        let (indent, out) = emit;
        let Some((sym, _)) = spec_num_rel(op) else {
            return;
        };
        if want_true {
            let h = self.fresh("hcmp");
            out.push_str(&format!(
                "{indent}have {h} : {} {sym} {} := of_decide_eq_true ({h_eq})\n",
                lhs.term, rhs.term
            ));
            self.record_num_rel(op, lhs, rhs, h, indent, out);
        } else {
            let hnot = self.fresh("hncmp");
            out.push_str(&format!(
                "{indent}have {hnot} : ¬ ({} {sym} {}) := of_decide_eq_false ({h_eq})\n",
                lhs.term, rhs.term
            ));
            self.learn_negated_num_cmp(op, lhs, rhs, hnot, indent, out);
        }
    }

    /// Extract Lean `have` assumptions from a `PredShape` known to evaluate to
    /// `want_true` (justified by `h_eq : pred_term = want_true`), tightening bounds
    /// and recording relational/Boolean facts.
    ///
    /// Topic: modular universal proof generation
    pub(super) fn learn_pred(
        &mut self,
        pred: &PredShape,
        want_true: bool,
        h_eq: &str,
        indent: &str,
        out: &mut String,
    ) {
        match pred {
            PredShape::Const(b) if *b != want_true => {
                self.bool_facts.push(BoolFact {
                    term: "true".into(),
                    value: true,
                    proof: "rfl".into(),
                });
                self.bool_facts.push(BoolFact {
                    term: "true".into(),
                    value: false,
                    proof: if *b {
                        h_eq.to_owned()
                    } else {
                        format!("({h_eq}).symm")
                    },
                });
            }
            PredShape::Const(_) => {}
            PredShape::BoolTerm(term) => {
                let h = self.fresh("hb");
                out.push_str(&format!(
                    "{indent}have {h} : {term} = {want_true} := {h_eq}\n"
                ));
                self.bool_facts.push(BoolFact {
                    term: term.clone(),
                    value: want_true,
                    proof: h,
                });
            }
            PredShape::Not(inner) => {
                let lemma = if want_true {
                    "bool_not_true"
                } else {
                    "bool_not_false"
                };
                self.learn_pred(inner, !want_true, &format!("{lemma} ({h_eq})"), indent, out);
            }
            PredShape::And(l, r) if want_true => {
                self.learn_pred(l, true, &format!("and_left ({h_eq})"), indent, out);
                self.learn_pred(r, true, &format!("and_right ({h_eq})"), indent, out);
            }
            PredShape::Or(l, r) if !want_true => {
                self.learn_pred(l, false, &format!("or_left_false ({h_eq})"), indent, out);
                self.learn_pred(r, false, &format!("or_right_false ({h_eq})"), indent, out);
            }
            PredShape::And(_, _) | PredShape::Or(_, _) => {}
            PredShape::BoolEq {
                op,
                lhs_term,
                rhs_term,
            } => self.learn_bool_eq(*op, (lhs_term, rhs_term), want_true, h_eq, (indent, out)),
            PredShape::NumCmp { op, lhs, rhs } => {
                self.learn_num_cmp(*op, (lhs, rhs), want_true, h_eq, (indent, out));
            }
        }
    }

    /// Tighten a tracked variable slot when compared against a constant on either side;
    /// called by `record_num_rel`.
    ///
    /// Topic: modular universal proof generation
    fn apply_slot_const_pair(
        &mut self,
        norm_op: Op,
        a: &SymNum,
        b: &SymNum,
        h_proof: &str,
        indent: &str,
        out: &mut String,
    ) {
        if let (NumShape::Slot(slot_id), NumShape::Const(k)) = (&a.shape, &b.shape) {
            self.apply_slot_const(*slot_id, norm_op, k, h_proof, indent, out);
        } else if let (NumShape::Const(k), NumShape::Slot(slot_id)) = (&a.shape, &b.shape) {
            let flipped = match norm_op {
                Op::Lt => Op::Gt,
                Op::Le => Op::Ge,
                other => other,
            };
            let flipped_proof = if norm_op == Op::Eq {
                format!("({h_proof}).symm")
            } else if norm_op == Op::Ne {
                format!("Ne.symm ({h_proof})")
            } else {
                h_proof.to_owned()
            };
            self.apply_slot_const(*slot_id, flipped, k, &flipped_proof, indent, out);
        }
    }

    /// Tighten a tracked slot's upper bound when `(slot + offset) < K` or `<= K` is learned;
    /// called by `record_num_rel`.
    ///
    /// Topic: modular universal proof generation
    fn apply_shifted_slot_bound(
        &mut self,
        norm_op: Op,
        a: &SymNum,
        b: &SymNum,
        h_proof: &str,
        indent: &str,
        out: &mut String,
    ) {
        let (
            NumShape::AddConst {
                base_slot: Some(slot_id),
                base_term,
                offset,
                eq_proof: None,
            },
            NumShape::Const(k),
        ) = (&a.shape, &b.shape)
        else {
            return;
        };
        let target_hi = match norm_op {
            Op::Lt => k
                .checked_sub(&big_one())
                .and_then(|k1| k1.checked_sub(offset)),
            Op::Le | Op::Eq => k.checked_sub(offset),
            _ => None,
        };
        if let Some(bound_val) = target_hi {
            let h_le_sum = match norm_op {
                Op::Lt => format!("Nat.le_of_lt_succ ({h_proof})"),
                Op::Le => h_proof.to_owned(),
                Op::Eq => format!("Nat.le_of_eq ({h_proof})"),
                _ => return,
            };
            let h_tight = self.fresh("hshift");
            out.push_str(&format!(
                "{indent}have {h_tight} : {base_term} ≤ {bound_val} := by\n\
                 {indent}  have hsub := Nat.sub_le_sub_right ({h_le_sum}) {offset}\n\
                 {indent}  rw [nat_add_sub_cancel] at hsub\n\
                 {indent}  exact hsub\n"
            ));
            self.tighten_hi(*slot_id, bound_val, h_tight);
        } else if norm_op == Op::Lt && k.is_zero() {
            self.rel_facts.push(RelFact {
                lhs: "0".into(),
                op: Op::Lt,
                rhs: "0".into(),
                proof: format!("Nat.lt_of_le_of_lt (Nat.zero_le _) ({h_proof})"),
            });
        }
    }

    /// Record an equality alias `slot == other` and propagate `other`'s bounds onto `slot`;
    /// called by `record_num_rel`.
    ///
    /// Topic: modular universal proof generation
    fn record_eq_alias_for_slot(
        &mut self,
        slot_id: usize,
        alias_term: &str,
        other: &SymNum,
        eq_proof: String,
    ) {
        let fresh = self.refresh_num(other);
        self.eq_aliases.push(EqAlias {
            alias: alias_term.to_owned(),
            target: fresh.term.clone(),
            proof: eq_proof.clone(),
            target_shape: fresh.shape.clone(),
        });
        self.tighten_lo(
            slot_id,
            fresh.bounds.lo.clone(),
            format!(
                "Nat.le_trans ({}) (Nat.le_of_eq ({eq_proof}).symm)",
                fresh.bounds.lo_proof
            ),
        );
        self.tighten_hi(
            slot_id,
            fresh.bounds.hi.clone(),
            format!(
                "Nat.le_trans (Nat.le_of_eq ({eq_proof})) ({})",
                fresh.bounds.hi_proof
            ),
        );
    }

    /// Record a proven numeric relation `lhs op rhs` (`h_proof`), updating variable
    /// slot bounds, aliases, and relational facts.
    ///
    /// Topic: modular universal proof generation
    fn record_num_rel(
        &mut self,
        op: Op,
        lhs: &SymNum,
        rhs: &SymNum,
        h_proof: String,
        indent: &str,
        out: &mut String,
    ) {
        let (norm_op, a, b) = match op {
            Op::Gt => (Op::Lt, rhs, lhs),
            Op::Ge => (Op::Le, rhs, lhs),
            other => (other, lhs, rhs),
        };
        self.rel_facts.push(RelFact {
            lhs: a.term.clone(),
            op: norm_op,
            rhs: b.term.clone(),
            proof: h_proof.clone(),
        });
        self.apply_slot_const_pair(norm_op, a, b, &h_proof, indent, out);
        self.apply_shifted_slot_bound(norm_op, a, b, &h_proof, indent, out);
        if norm_op == Op::Eq {
            if let NumShape::Slot(slot_id) = a.shape {
                self.record_eq_alias_for_slot(slot_id, &a.term, b, h_proof);
            } else if let NumShape::Slot(slot_id) = b.shape {
                self.record_eq_alias_for_slot(slot_id, &b.term, a, format!("({h_proof}).symm"));
            }
        }
    }

    /// Tighten a tracked numeric slot against a constant literal comparison.
    ///
    /// Topic: modular universal proof generation
    fn apply_slot_const(
        &mut self,
        slot_id: usize,
        op: Op,
        k: &BigNat,
        h_proof: &str,
        indent: &str,
        out: &mut String,
    ) {
        match op {
            Op::Lt => {
                if let Some(hi) = k.checked_sub(&big_one()) {
                    self.tighten_hi(slot_id, hi, format!("Nat.le_of_lt_succ ({h_proof})"));
                } else {
                    self.rel_facts.push(RelFact {
                        lhs: "0".into(),
                        op: Op::Lt,
                        rhs: "0".into(),
                        proof: format!("Nat.lt_of_le_of_lt (Nat.zero_le _) ({h_proof})"),
                    });
                }
            }
            Op::Le => self.tighten_hi(slot_id, k.clone(), h_proof.to_owned()),
            Op::Gt => {
                if let Some(lo) = k.checked_add(&big_one()) {
                    self.tighten_lo(slot_id, lo, format!("Nat.succ_le_of_lt ({h_proof})"));
                }
            }
            Op::Ge => self.tighten_lo(slot_id, k.clone(), h_proof.to_owned()),
            Op::Eq => {
                self.tighten_lo(slot_id, k.clone(), format!("Nat.le_of_eq ({h_proof}).symm"));
                self.tighten_hi(slot_id, k.clone(), format!("Nat.le_of_eq ({h_proof})"));
            }
            Op::Ne if k.is_zero() => {
                let hpos = self.fresh("hpos");
                let term = self.slots[slot_id].term.clone();
                out.push_str(&format!(
                    "{indent}have {hpos} : 1 ≤ {term} := nat_pos_of_ne_zero ({h_proof})\n"
                ));
                self.tighten_lo(slot_id, big_one(), hpos);
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::universal::VarSlot;

    /// Build a `ProofState` containing one `U64` slot `x` in `[0, 100]`.
    ///
    /// Topic: tests
    fn state_with_slot() -> (ProofState, SymNum) {
        let bounds = Bounds {
            lo: BigNat::zero(),
            hi: BigNat::from_u64(100),
            lo_proof: "hlo".into(),
            hi_proof: "hhi".into(),
        };
        let x = SymNum {
            term: "x".into(),
            bounds: bounds.clone(),
            eval: "hx".into(),
            shape: NumShape::Slot(0),
        };
        let st = ProofState {
            venv_name: "venv0".into(),
            env: Vec::new(),
            param_senv: Vec::new(),
            slots: vec![VarSlot {
                term: "x".into(),
                bounds,
            }],
            rel_facts: Vec::new(),
            eq_aliases: Vec::new(),
            bool_facts: Vec::new(),
            next_id: 0,
            splits_remaining: 4,
        };
        (st, x)
    }

    /// Construct a constant `SymNum` with singleton interval `[v, v]`.
    ///
    /// Topic: tests
    fn sym_const(v: u64) -> SymNum {
        let bn = BigNat::from_u64(v);
        SymNum {
            term: v.to_string(),
            bounds: Bounds {
                lo: bn.clone(),
                hi: bn.clone(),
                lo_proof: format!("Nat.le_refl {v}"),
                hi_proof: format!("Nat.le_refl {v}"),
            },
            eval: String::new(),
            shape: NumShape::Const(bn),
        }
    }

    /// Verify slot tightening, shifted-upper-bound learning, and `prove_le`,
    /// `prove_lt`, `prove_eq`, `prove_ne`, and `prove_pos`.
    ///
    /// Topic: tests
    #[test]
    fn tightening_learning_and_relation_provers() {
        let (mut st, x) = state_with_slot();
        assert_eq!(st.fresh("h"), "h0");
        assert_eq!(st.fresh("h"), "h1");
        let mut out = String::new();
        let x_plus_1 = SymNum {
            term: "(x + 1)".into(),
            bounds: Bounds {
                lo: BigNat::from_u64(1),
                hi: BigNat::from_u64(101),
                lo_proof: "p1".into(),
                hi_proof: "p2".into(),
            },
            eval: String::new(),
            shape: NumShape::AddConst {
                base_slot: Some(0),
                base_term: "x".into(),
                offset: BigNat::from_u64(1),
                eq_proof: None,
            },
        };
        let pred = PredShape::NumCmp {
            op: Op::Lt,
            lhs: Box::new(x_plus_1),
            rhs: Box::new(sym_const(10)),
        };
        st.learn_pred(&pred, true, "h_eq", "  ", &mut out);
        assert_eq!(st.refresh_num(&x).bounds.hi, BigNat::from_u64(8));
        assert!(out.contains("nat_add_sub_cancel"));

        st.tighten_lo(0, BigNat::from_u64(8), "hlo8".into());
        assert!(st.prove_pos(&x).is_some());
        assert!(st.prove_eq(&x, &sym_const(8)).is_some());
        assert!(st.prove_le(&x, &sym_const(10)).is_some());
        assert!(st.prove_lt(&x, &sym_const(9)).is_some());
        assert!(st.prove_ne(&x, &sym_const(0)).is_some());
        assert!(st.contradiction_proof().is_none());
    }

    /// Verify slot, Boolean, and relational contradiction detection returns
    /// explicit Lean `False` proof terms.
    ///
    /// Topic: tests
    #[test]
    fn contradiction_detectors_report_slot_bool_and_rel_conflicts() {
        let (mut st, x) = state_with_slot();
        st.tighten_lo(0, BigNat::from_u64(10), "hlo10".into());
        st.tighten_hi(0, BigNat::from_u64(5), "hhi5".into());
        assert!(
            st.contradiction_proof()
                .unwrap()
                .contains("Nat.not_le_of_gt")
        );

        let (mut bst, _) = state_with_slot();
        let mut out = String::new();
        bst.learn_pred(&PredShape::BoolTerm("p".into()), true, "ht", "  ", &mut out);
        bst.learn_pred(
            &PredShape::BoolTerm("p".into()),
            false,
            "hf",
            "  ",
            &mut out,
        );
        assert!(
            bst.contradiction_proof()
                .unwrap()
                .contains("Bool.noConfusion")
        );

        let (mut rst, _) = state_with_slot();
        rst.rel_facts.push(RelFact {
            lhs: x.term.clone(),
            op: Op::Ne,
            rhs: x.term,
            proof: "hne".into(),
        });
        assert!(rst.contradiction_proof().unwrap().contains("rfl"));
    }
}
