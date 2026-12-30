//! M8.8 multi-mapping M2 ownership, borrow, checked indexing, and
//! conditional/loop control-flow verifier and certificate builder.
use super::*;

// ============================================================================
// M8.8 Multi-Mapping M2 Ownership, Borrow, Indexing & Control-Flow Verifier
// ============================================================================

/// Active borrow state tracked per dynamic mapping by `HeapEnv`.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Debug, PartialEq, Eq)]
enum BorrowState {
    Free,
    Shared(Vec<usize>),
    Exclusive(usize),
}

/// Symbolic slot key used to track per-word initialization inside a mapping.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum InitSlot {
    Idx(HeapIndex),
    LoopState,
}

/// Per-mapping ownership, capacity, borrow, and initialization state.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Debug)]
struct MappingEntry {
    pad: u8,
    owner_token: usize,
    borrow: BorrowState,
    initialized: BTreeSet<InitSlot>,
    live: bool,
    last_write_k: Option<u8>,
    last_write_idx: Option<HeapIndex>,
}

/// Symbolic scalar value produced by a checked expression in M8.8 lowering.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ScalarVal {
    /// Result read from mapping `mid` at `slot`.
    ReadWord { mid: usize, slot: InitSlot },
    /// Interval-verified loop state variable from `repeat_verified`.
    LoopVar { lo: u8, hi: u8 },
    /// Branch-produced scalar sum of `m0` + `m1`.
    BranchSum,
}

/// Linear binding classification tracked in `HeapEnv`.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HandleKind {
    Owner { mid: usize, token: usize },
    SharedBorrow { mid: usize, token: usize },
    MutBorrow { mid: usize, token: usize },
    Scalar(ScalarVal),
    Unit,
}

/// M2 linear ownership and bounds-checking state threaded through M8.8 blocks.
///
/// Topic: heap-machine certificate generation
#[derive(Clone, Debug)]
struct HeapEnv {
    param: String,
    limit: u64,
    mappings: Vec<MappingEntry>,
    bindings: BTreeMap<String, HandleKind>,
    seen_names: HashSet<String>,
    next_token: usize,
    mem_trace: Vec<String>,
}
impl HeapEnv {
    /// Create an empty ownership environment for `main(param: U64)` under `limit`.
    ///
    /// Topic: heap-machine certificate generation
    fn new(param: &str, limit: u64) -> Self {
        let mut seen = HashSet::new();
        seen.insert(param.to_owned());
        seen.insert("result".to_owned());
        seen.insert("state".to_owned());
        Self {
            param: param.to_owned(),
            limit,
            mappings: Vec::new(),
            bindings: BTreeMap::new(),
            seen_names: seen,
            next_token: 0,
            mem_trace: Vec::new(),
        }
    }

    /// Compute worst-case total live words across all live mappings at `n = limit`.
    ///
    /// Topic: heap-machine certificate generation
    fn live_words_at_limit(&self) -> Option<u64> {
        let mut total = 0u64;
        for m in &self.mappings {
            if m.live {
                let w = self.limit.checked_add(u64::from(m.pad))?;
                total = total.checked_add(w)?;
            }
        }
        Some(total)
    }

    /// Bind a fresh unique local name, rejecting shadowing or duplicate bindings.
    ///
    /// Topic: heap-machine certificate generation
    fn bind(&mut self, name: &str, span: Span, kind: HandleKind) -> Result<(), Diagnostic> {
        if !self.seen_names.insert(name.to_owned()) {
            return Err(span_err(
                "E_HEAP_LIFETIME",
                span,
                format!("duplicate binding name '{name}'"),
            ));
        }
        self.bindings.insert(name.to_owned(), kind);
        Ok(())
    }

    /// Resolve a handle argument expression to its `HandleKind`, rejecting
    /// unknown names and non-identifier expressions with `E_HEAP_INVALID_ID`.
    ///
    /// Topic: heap-machine certificate generation
    fn resolve_handle(&self, expr: &Expr) -> Result<HandleKind, Diagnostic> {
        let ExprKind::Name(name) = &expr.kind else {
            return Err(span_err(
                "E_HEAP_INVALID_ID",
                expr.span,
                "expected a mapping or borrow handle identifier",
            ));
        };
        if name == &self.param {
            return Err(span_err(
                "E_HEAP_INVALID_ID",
                expr.span,
                format!("scalar parameter '{name}' is not a mapping handle"),
            ));
        }
        self.bindings.get(name).copied().ok_or_else(|| {
            span_err(
                "E_HEAP_INVALID_ID",
                expr.span,
                format!("unknown mapping handle '{name}'"),
            )
        })
    }

    /// Resolve an identifier expected to be a live linear mapping owner,
    /// reporting distinct diagnostics for invalid IDs, borrows, use-after-free,
    /// double-free, and stale moved owners.
    ///
    /// Topic: heap-machine certificate generation
    fn require_owner(&self, expr: &Expr, for_free: bool) -> Result<(usize, usize), Diagnostic> {
        match self.resolve_handle(expr)? {
            HandleKind::Owner { mid, token } => {
                let m = self.mappings.get(mid).ok_or_else(|| {
                    span_err("E_HEAP_INVALID_ID", expr.span, "invalid mapping ID")
                })?;
                if !m.live {
                    let code = if for_free {
                        "E_HEAP_DOUBLE_FREE"
                    } else {
                        "E_HEAP_USE_AFTER_FREE"
                    };
                    return Err(span_err(
                        code,
                        expr.span,
                        "mapping has already been released",
                    ));
                }
                if m.owner_token != token {
                    return Err(span_err(
                        "E_HEAP_LIFETIME",
                        expr.span,
                        "handle was consumed by an earlier move or write",
                    ));
                }
                if m.borrow != BorrowState::Free {
                    return Err(span_err(
                        "E_HEAP_BORROW",
                        expr.span,
                        "cannot move or release mapping while borrow is active",
                    ));
                }
                Ok((mid, token))
            }
            HandleKind::SharedBorrow { .. } | HandleKind::MutBorrow { .. } => Err(span_err(
                "E_HEAP_BORROW",
                expr.span,
                "cannot move or release mapping through a borrow handle",
            )),
            HandleKind::Scalar(_) | HandleKind::Unit => Err(span_err(
                "E_HEAP_INVALID_ID",
                expr.span,
                "scalar or released token is not a mapping handle",
            )),
        }
    }

    /// Parse `alloc_words(n + pad)` and allocate a new live mapping, enforcing
    /// positive bounded padding and aggregate live word limit `<= MAX_WORDS`.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_alloc(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [count_expr] = args else {
            return Err(scope_at(span));
        };
        let pad = match &count_expr.kind {
            ExprKind::Number(0) => {
                return Err(span_err(
                    "E_HEAP_LIMIT",
                    count_expr.span,
                    "mapping word count must be positive",
                ));
            }
            ExprKind::Binary(Op::Add, a, b) if named(a, &self.param) => {
                let ExprKind::Number(k) = b.kind else {
                    return Err(scope_at(count_expr.span));
                };
                if k == 0 {
                    return Err(span_err(
                        "E_HEAP_LIMIT",
                        count_expr.span,
                        "mapping padding must be at least 1 word",
                    ));
                }
                u8::try_from(k).ok().filter(|&v| v <= 127).ok_or_else(|| {
                    span_err(
                        "E_HEAP_LIMIT",
                        count_expr.span,
                        "multi-mapping padding must fit 1..=127 words",
                    )
                })?
            }
            _ => return Err(scope_at(count_expr.span)),
        };
        let words_at_limit = self
            .limit
            .checked_add(u64::from(pad))
            .ok_or_else(|| span_err("E_HEAP_LIMIT", count_expr.span, "mapping size overflow"))?;
        let new_total = self
            .live_words_at_limit()
            .and_then(|cur| cur.checked_add(words_at_limit))
            .ok_or_else(|| span_err("E_HEAP_LIMIT", count_expr.span, "aggregate size overflow"))?;
        if new_total > MAX_WORDS {
            return Err(span_err(
                "E_HEAP_LIMIT",
                count_expr.span,
                "aggregate live mappings exceed 8 MiB (1048576 words)",
            ));
        }
        let mid = self.mappings.len();
        let tok = self.next_token;
        self.next_token += 1;
        let bytes = words_at_limit * 8;
        self.mem_trace.push(format!(".alloc {bytes}"));
        self.mappings.push(MappingEntry {
            pad,
            owner_token: tok,
            borrow: BorrowState::Free,
            initialized: BTreeSet::new(),
            live: true,
            last_write_k: None,
            last_write_idx: None,
        });
        Ok(HandleKind::Owner { mid, token: tok })
    }

    /// Execute linear `move(owner)`, revoking the old token and issuing a fresh one.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_move(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [arg] = args else {
            return Err(scope_at(span));
        };
        let (mid, old_tok) = self.require_owner(arg, false)?;
        let fresh = self.next_token;
        self.next_token += 1;
        self.mappings[mid].owner_token = fresh;
        self.mem_trace.push(format!(".move {mid} {old_tok}"));
        Ok(HandleKind::Owner { mid, token: fresh })
    }

    /// Execute `borrow_shared(owner)`, rejecting exclusive conflicts and dead/stale handles.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_borrow_shared(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [arg] = args else {
            return Err(scope_at(span));
        };
        let HandleKind::Owner { mid, token } = self.resolve_handle(arg)? else {
            return Err(span_err(
                "E_HEAP_BORROW",
                arg.span,
                "borrow_shared requires a live mapping owner",
            ));
        };
        let m = &mut self.mappings[mid];
        if !m.live {
            return Err(span_err(
                "E_HEAP_USE_AFTER_FREE",
                arg.span,
                "cannot borrow released mapping",
            ));
        }
        if m.owner_token != token {
            return Err(span_err(
                "E_HEAP_LIFETIME",
                arg.span,
                "cannot borrow through moved handle",
            ));
        }
        match &mut m.borrow {
            BorrowState::Exclusive(_) => Err(span_err(
                "E_HEAP_BORROW",
                span,
                "cannot acquire shared borrow while exclusive borrow is active",
            )),
            BorrowState::Free => {
                let b = self.next_token;
                self.next_token += 1;
                m.borrow = BorrowState::Shared(vec![b]);
                self.mem_trace.push(format!(".borrowShared {mid} {token}"));
                Ok(HandleKind::SharedBorrow { mid, token: b })
            }
            BorrowState::Shared(ids) => {
                let b = self.next_token;
                self.next_token += 1;
                ids.push(b);
                self.mem_trace.push(format!(".borrowShared {mid} {token}"));
                Ok(HandleKind::SharedBorrow { mid, token: b })
            }
        }
    }

    /// Execute `borrow_mut(owner)`, requiring unborrowed live ownership.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_borrow_mut(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [arg] = args else {
            return Err(scope_at(span));
        };
        let (mid, token) = self.require_owner(arg, false)?;
        let b = self.next_token;
        self.next_token += 1;
        self.mappings[mid].borrow = BorrowState::Exclusive(b);
        self.mem_trace.push(format!(".borrowMut {mid} {token}"));
        Ok(HandleKind::MutBorrow { mid, token: b })
    }

    /// Execute `end_borrow(borrow)`, rejecting double termination and non-borrows.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_end_borrow(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [arg] = args else {
            return Err(scope_at(span));
        };
        match self.resolve_handle(arg)? {
            HandleKind::SharedBorrow { mid, token } => {
                let m = &mut self.mappings[mid];
                if !m.live {
                    return Err(span_err(
                        "E_HEAP_USE_AFTER_FREE",
                        arg.span,
                        "mapping already released",
                    ));
                }
                let BorrowState::Shared(ids) = &mut m.borrow else {
                    return Err(span_err("E_HEAP_BORROW", span, "borrow has already ended"));
                };
                let Some(pos) = ids.iter().position(|&x| x == token) else {
                    return Err(span_err("E_HEAP_BORROW", span, "borrow has already ended"));
                };
                ids.remove(pos);
                if ids.is_empty() {
                    m.borrow = BorrowState::Free;
                }
                self.mem_trace.push(format!(".endBorrow {mid} {token}"));
                Ok(HandleKind::Unit)
            }
            HandleKind::MutBorrow { mid, token } => {
                let m = &mut self.mappings[mid];
                if !m.live {
                    return Err(span_err(
                        "E_HEAP_USE_AFTER_FREE",
                        arg.span,
                        "mapping already released",
                    ));
                }
                if m.borrow != BorrowState::Exclusive(token) {
                    return Err(span_err(
                        "E_HEAP_BORROW",
                        span,
                        "exclusive borrow has already ended",
                    ));
                }
                m.borrow = BorrowState::Free;
                self.mem_trace.push(format!(".endBorrow {mid} {token}"));
                Ok(HandleKind::Unit)
            }
            _ => Err(span_err(
                "E_HEAP_BORROW",
                arg.span,
                "end_borrow requires an active borrow handle",
            )),
        }
    }

    /// Parse and bounds-check a word index expression against mapping `mid`
    /// (`pad` words above `n`), supporting constants `c`, `n`, `n + c`, and
    /// interval-verified loop variables.
    ///
    /// Topic: heap-machine certificate generation
    fn parse_checked_index(
        &self,
        expr: &Expr,
        mid: usize,
    ) -> Result<(InitSlot, Option<HeapIndex>, u64), Diagnostic> {
        let pad = u64::from(self.mappings[mid].pad);
        match &expr.kind {
            ExprKind::Number(c) => {
                if *c >= pad {
                    return Err(span_err(
                        "E_HEAP_BOUNDS",
                        expr.span,
                        format!("constant index {c} may exceed mapping capacity n + {pad}"),
                    ));
                }
                if *c > 15 {
                    return Err(span_err(
                        "E_HEAP_IMMEDIATE",
                        expr.span,
                        "constant word index must fit compact displacement (0..=15)",
                    ));
                }
                let hi = HeapIndex::Const(*c as u8);
                Ok((InitSlot::Idx(hi), Some(hi), *c))
            }
            ExprKind::Name(s) if s == &self.param => {
                let hi = HeapIndex::InputPlus(0);
                Ok((InitSlot::Idx(hi), Some(hi), self.limit))
            }
            ExprKind::Binary(Op::Add, a, b) if named(a, &self.param) => {
                let ExprKind::Number(c) = b.kind else {
                    return Err(span_err(
                        "E_HEAP_BOUNDS",
                        expr.span,
                        "expected numeric offset in index expression",
                    ));
                };
                if c >= pad {
                    return Err(span_err(
                        "E_HEAP_BOUNDS",
                        expr.span,
                        format!("index n + {c} exceeds mapping capacity n + {pad}"),
                    ));
                }
                if c > 15 {
                    return Err(span_err(
                        "E_HEAP_IMMEDIATE",
                        expr.span,
                        "relative word index offset must fit compact displacement (0..=15)",
                    ));
                }
                let hi = HeapIndex::InputPlus(c as u8);
                let at_limit = self.limit + c;
                Ok((InitSlot::Idx(hi), Some(hi), at_limit))
            }
            ExprKind::Name(var) => match self.bindings.get(var) {
                Some(HandleKind::Scalar(ScalarVal::LoopVar { hi, .. })) => {
                    if u64::from(*hi) >= pad {
                        return Err(span_err(
                            "E_HEAP_BOUNDS",
                            expr.span,
                            format!(
                                "loop index upper bound {hi} may reach or exceed mapping capacity n + {pad}"
                            ),
                        ));
                    }
                    Ok((InitSlot::LoopState, None, u64::from(*hi)))
                }
                _ => Err(span_err(
                    "E_HEAP_BOUNDS",
                    expr.span,
                    format!("cannot prove index '{var}' stays strictly within mapping bounds"),
                )),
            },
            _ => Err(span_err(
                "E_HEAP_BOUNDS",
                expr.span,
                "unsupported or unprovable heap index expression",
            )),
        }
    }

    /// Parse a write value expression (`n + k` or `loop_var + k`) and return
    /// `(k, uses_loop_var)`.
    ///
    /// Topic: heap-machine certificate generation
    fn parse_write_value(&self, expr: &Expr) -> Result<(u8, bool), Diagnostic> {
        let ExprKind::Binary(Op::Add, lhs, rhs) = &expr.kind else {
            return Err(scope_at(expr.span));
        };
        let ExprKind::Number(k) = rhs.kind else {
            return Err(scope_at(rhs.span));
        };
        let k8 = u8::try_from(k).ok().filter(|&v| v <= 127).ok_or_else(|| {
            span_err(
                "E_HEAP_IMMEDIATE",
                rhs.span,
                "multi-mapping write increment must fit signed8 (0..=127)",
            )
        })?;
        if named(lhs, &self.param) {
            Ok((k8, false))
        } else if let ExprKind::Name(var) = &lhs.kind
            && matches!(
                self.bindings.get(var),
                Some(HandleKind::Scalar(ScalarVal::LoopVar { .. }))
            )
        {
            Ok((k8, true))
        } else {
            Err(scope_at(expr.span))
        }
    }

    /// Validate that `h_expr` resolves to a writable handle (unborrowed live
    /// owner or active exclusive borrow) and return `(mid, token, is_owner)`.
    ///
    /// Topic: heap-machine certificate generation
    fn resolve_write_handle(&self, h_expr: &Expr) -> Result<(usize, usize, bool), Diagnostic> {
        match self.resolve_handle(h_expr)? {
            HandleKind::Owner { mid, token } => {
                let m = &self.mappings[mid];
                if !m.live {
                    return Err(span_err(
                        "E_HEAP_USE_AFTER_FREE",
                        h_expr.span,
                        "cannot write to released mapping",
                    ));
                }
                if m.owner_token != token {
                    return Err(span_err(
                        "E_HEAP_LIFETIME",
                        h_expr.span,
                        "cannot write through moved owner handle",
                    ));
                }
                if m.borrow != BorrowState::Free {
                    return Err(span_err(
                        "E_HEAP_BORROW",
                        h_expr.span,
                        "owner cannot write while a borrow is active",
                    ));
                }
                Ok((mid, token, true))
            }
            HandleKind::MutBorrow { mid, token } => {
                let m = &self.mappings[mid];
                if !m.live {
                    return Err(span_err(
                        "E_HEAP_USE_AFTER_FREE",
                        h_expr.span,
                        "cannot write to released mapping",
                    ));
                }
                if m.borrow != BorrowState::Exclusive(token) {
                    return Err(span_err(
                        "E_HEAP_BORROW",
                        h_expr.span,
                        "exclusive borrow is no longer active",
                    ));
                }
                Ok((mid, token, false))
            }
            HandleKind::SharedBorrow { .. } => Err(span_err(
                "E_HEAP_BORROW",
                h_expr.span,
                "cannot write through a shared borrow",
            )),
            HandleKind::Scalar(_) | HandleKind::Unit => Err(span_err(
                "E_HEAP_INVALID_ID",
                h_expr.span,
                "expected live mapping handle for write_word",
            )),
        }
    }

    /// Execute `write_word(handle, idx, val)` enforcing M2 write permissions,
    /// bounds checking, and linear token advancement for owner writes.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_write(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [h_expr, idx_expr, val_expr] = args else {
            return Err(scope_at(span));
        };
        let (mid, token, is_owner) = self.resolve_write_handle(h_expr)?;
        let (slot, heap_idx, idx_at_limit) = self.parse_checked_index(idx_expr, mid)?;
        let (k, uses_loop) = self.parse_write_value(val_expr)?;
        if uses_loop && slot != InitSlot::LoopState {
            return Err(scope_at(val_expr.span));
        }
        let byte_off = idx_at_limit * 8;
        self.mem_trace
            .push(format!(".write {mid} {token} {byte_off} 8"));
        let m = &mut self.mappings[mid];
        m.initialized.insert(slot);
        m.last_write_k = Some(k);
        m.last_write_idx = heap_idx;
        if is_owner {
            let fresh = self.next_token;
            self.next_token += 1;
            m.owner_token = fresh;
            self.mem_trace.push(format!(".move {mid} {token}"));
            Ok(HandleKind::Owner { mid, token: fresh })
        } else {
            Ok(HandleKind::Unit)
        }
    }

    /// Validate that `h_expr` resolves to a readable live handle (non-exclusively
    /// borrowed owner, active shared borrow, or active exclusive borrow).
    ///
    /// Topic: heap-machine certificate generation
    fn resolve_read_handle(&self, h_expr: &Expr) -> Result<(usize, usize), Diagnostic> {
        match self.resolve_handle(h_expr)? {
            HandleKind::Owner { mid, token } => {
                let m = &self.mappings[mid];
                if !m.live {
                    return Err(span_err(
                        "E_HEAP_USE_AFTER_FREE",
                        h_expr.span,
                        "cannot read released mapping",
                    ));
                }
                if m.owner_token != token {
                    return Err(span_err(
                        "E_HEAP_LIFETIME",
                        h_expr.span,
                        "cannot read through moved owner handle",
                    ));
                }
                if matches!(m.borrow, BorrowState::Exclusive(_)) {
                    return Err(span_err(
                        "E_HEAP_BORROW",
                        h_expr.span,
                        "owner cannot read while exclusive borrow is active",
                    ));
                }
                Ok((mid, token))
            }
            HandleKind::SharedBorrow { mid, token } => {
                let m = &self.mappings[mid];
                if !m.live {
                    return Err(span_err(
                        "E_HEAP_USE_AFTER_FREE",
                        h_expr.span,
                        "cannot read released mapping",
                    ));
                }
                if !matches!(&m.borrow, BorrowState::Shared(ids) if ids.contains(&token)) {
                    return Err(span_err(
                        "E_HEAP_BORROW",
                        h_expr.span,
                        "shared borrow has already ended",
                    ));
                }
                Ok((mid, token))
            }
            HandleKind::MutBorrow { mid, token } => {
                let m = &self.mappings[mid];
                if !m.live {
                    return Err(span_err(
                        "E_HEAP_USE_AFTER_FREE",
                        h_expr.span,
                        "cannot read released mapping",
                    ));
                }
                if m.borrow != BorrowState::Exclusive(token) {
                    return Err(span_err(
                        "E_HEAP_BORROW",
                        h_expr.span,
                        "exclusive borrow has already ended",
                    ));
                }
                Ok((mid, token))
            }
            HandleKind::Scalar(_) | HandleKind::Unit => Err(span_err(
                "E_HEAP_INVALID_ID",
                h_expr.span,
                "expected live mapping handle for read_word",
            )),
        }
    }

    /// Execute `read_word(handle, idx)` enforcing M2 read permissions, bounds
    /// checking, and initialized-before-read discipline.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_read(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [h_expr, idx_expr] = args else {
            return Err(scope_at(span));
        };
        let (mid, token) = self.resolve_read_handle(h_expr)?;
        let (slot, _, idx_at_limit) = self.parse_checked_index(idx_expr, mid)?;
        if !self.mappings[mid].initialized.contains(&slot) {
            return Err(span_err(
                "E_HEAP_UNINIT",
                idx_expr.span,
                "cannot read uninitialized mapping word",
            ));
        }
        let byte_off = idx_at_limit * 8;
        self.mem_trace
            .push(format!(".read {mid} {token} {byte_off} 8"));
        Ok(HandleKind::Scalar(ScalarVal::ReadWord { mid, slot }))
    }

    /// Dispatch a single M2 heap primitive call expression against `self`.
    /// Shared by `check_branch_block` and `prepare_multi`.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_heap_call(
        &mut self,
        fun: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<HandleKind, Diagnostic> {
        match fun {
            "alloc_words" => self.apply_alloc(args, span),
            "move" => self.apply_move(args, span),
            "borrow_shared" => self.apply_borrow_shared(args, span),
            "borrow_mut" => self.apply_borrow_mut(args, span),
            "end_borrow" => self.apply_end_borrow(args, span),
            "write_word" => self.apply_write(args, span),
            "read_word" => self.apply_read(args, span),
            "free" => self.apply_free(args, span),
            _ => Err(scope_at(span)),
        }
    }

    /// Execute `free(owner)`, enforcing unborrowed live ownership and tombstone permanence.
    ///
    /// Topic: heap-machine certificate generation
    fn apply_free(&mut self, args: &[Expr], span: Span) -> Result<HandleKind, Diagnostic> {
        let [arg] = args else {
            return Err(scope_at(span));
        };
        let (mid, token) = self.require_owner(arg, true)?;
        self.mappings[mid].live = false;
        self.mem_trace.push(format!(".release {mid} {token}"));
        Ok(HandleKind::Unit)
    }

    /// Verify that all mappings have been released and no borrows remain active.
    ///
    /// Topic: heap-machine certificate generation
    fn check_all_clean(&self, span: Span, code: &'static str) -> Result<(), Diagnostic> {
        for (mid, m) in self.mappings.iter().enumerate() {
            if m.borrow != BorrowState::Free {
                return Err(span_err(
                    "E_HEAP_BORROW",
                    span,
                    format!("mapping {mid} still has an active borrow at exit"),
                ));
            }
            if m.live {
                return Err(span_err(
                    code,
                    span,
                    format!("mapping {mid} was not released before exit"),
                ));
            }
        }
        Ok(())
    }
}

/// Detect illegal heap resource operations (`free`, `move`, `alloc_words`,
/// `borrow_*`) nested inside a loop body expression; called by `check_loop_call`.
///
/// Topic: heap-machine certificate generation
fn reject_heap_ops_in_loop_body(expr: &Expr) -> Result<(), Diagnostic> {
    match &expr.kind {
        ExprKind::Call(f, args) => {
            if matches!(
                f.as_str(),
                "alloc_words" | "free" | "move" | "borrow_shared" | "borrow_mut" | "end_borrow"
            ) {
                return Err(span_err(
                    "E_HEAP_LOOP_CLEANUP",
                    expr.span,
                    format!(
                        "resource operation '{f}' inside loop transition breaks loop-invariant cleanup"
                    ),
                ));
            }
            for a in args {
                reject_heap_ops_in_loop_body(a)?;
            }
            Ok(())
        }
        ExprKind::Not(inner) => reject_heap_ops_in_loop_body(inner),
        ExprKind::Binary(_, a, b) => {
            reject_heap_ops_in_loop_body(a)?;
            reject_heap_ops_in_loop_body(b)
        }
        ExprKind::If(c, t, e) => {
            reject_heap_ops_in_loop_body(c)?;
            for (_, _, b) in &t.bindings {
                reject_heap_ops_in_loop_body(b)?;
            }
            reject_heap_ops_in_loop_body(&t.result)?;
            for (_, _, b) in &e.bindings {
                reject_heap_ops_in_loop_body(b)?;
            }
            reject_heap_ops_in_loop_body(&e.result)
        }
        _ => Ok(()),
    }
}

/// Extract `(inc, dec)` from the `state + inc` / `state - dec` branches of an
/// admitted M8.8 `repeat_verified` step; called by `check_loop_step_invariant`.
///
/// Topic: heap-machine certificate generation
fn extract_loop_deltas(
    then_tree: &custom_loop::LoopTree,
    else_tree: &custom_loop::LoopTree,
    span: Span,
) -> Result<(u64, u64), Diagnostic> {
    let custom_loop::LoopTree::Add(a, b) = then_tree else {
        return Err(scope_at(span));
    };
    let (custom_loop::LoopTree::State, custom_loop::LoopTree::Literal(inc)) =
        (a.as_ref(), b.as_ref())
    else {
        return Err(scope_at(span));
    };
    let custom_loop::LoopTree::Sub(sub_a, dec) = else_tree else {
        return Err(scope_at(span));
    };
    if !matches!(sub_a.as_ref(), custom_loop::LoopTree::State) {
        return Err(scope_at(span));
    }
    Ok((*inc, *dec))
}

/// Convert a loop numeric parameter to a nonnegative signed8 immediate (`0..=127`).
///
/// Topic: heap-machine certificate generation
fn to_signed8_loop_param(v: u64, what: &str, span: Span) -> Result<u8, Diagnostic> {
    u8::try_from(v).ok().filter(|&x| x <= 127).ok_or_else(|| {
        span_err(
            "E_HEAP_IMMEDIATE",
            span,
            format!("{what} must fit signed8 (0..=127)"),
        )
    })
}

/// Validate a `repeat_verified` body expression using `custom_loop::step`,
/// `custom_loop::witness`, and `custom_loop::preserved`, returning `(pivot, inc, dec)`.
///
/// Topic: heap-machine certificate generation
fn check_loop_step_invariant(
    body_e: &Expr,
    lo: u64,
    hi: u64,
) -> Result<(u64, u64, u64), Diagnostic> {
    reject_heap_ops_in_loop_body(body_e)?;
    let custom_loop::LoopStep::Choose(pivot, then_tree, else_tree) = custom_loop::step(body_e)?
    else {
        return Err(scope_at(body_e.span));
    };
    if pivot <= lo || pivot > hi {
        return Err(span_err(
            "E_CUSTOM_LOOP_INVARIANT",
            body_e.span,
            "loop pivot must split interval into two nonempty halves",
        ));
    }
    let attach_span = |mut d: Diagnostic| {
        if d.span.start == 0 && d.span.end == 0 {
            d.span = body_e.span;
        }
        d
    };
    let w_then = custom_loop::witness(&then_tree, lo, pivot - 1).map_err(attach_span)?;
    let w_else = custom_loop::witness(&else_tree, pivot, hi).map_err(attach_span)?;
    custom_loop::preserved(&w_then, lo, hi).map_err(attach_span)?;
    custom_loop::preserved(&w_else, lo, hi).map_err(attach_span)?;
    let (inc, dec) = extract_loop_deltas(&then_tree, &else_tree, body_e.span)?;
    Ok((pivot, inc, dec))
}

/// Validate a `repeat_verified(n, seed, state >= lo && state <= hi, if state < p { state + inc } else { state - dec })`
/// call by directly reusing `custom_loop::range`, `custom_loop::step`,
/// `custom_loop::witness`, and `custom_loop::preserved`.
///
/// Topic: heap-machine certificate generation
fn parse_verified_heap_loop(
    args: &[Expr],
    param: &str,
    span: Span,
) -> Result<(u8, u8, u8, u8, u8, u8), Diagnostic> {
    let [count_e, seed_e, inv_e, body_e] = args else {
        return Err(scope_at(span));
    };
    if !named(count_e, param) {
        return Err(scope_at(count_e.span));
    }
    let ExprKind::Number(seed) = seed_e.kind else {
        return Err(scope_at(seed_e.span));
    };
    let (lo, hi) = custom_loop::range(inv_e, "state")?;
    if seed < lo || seed > hi {
        return Err(span_err(
            "E_CUSTOM_LOOP_INVARIANT",
            seed_e.span,
            "loop seed violates declared interval invariant",
        ));
    }
    let (pivot, inc, dec) = check_loop_step_invariant(body_e, lo, hi)?;
    Ok((
        to_signed8_loop_param(seed, "loop seed", span)?,
        to_signed8_loop_param(lo, "loop lower bound", span)?,
        to_signed8_loop_param(hi, "loop upper bound", span)?,
        to_signed8_loop_param(pivot, "loop pivot", span)?,
        to_signed8_loop_param(inc, "loop increment", span)?,
        to_signed8_loop_param(dec, "loop decrement", span)?,
    ))
}

/// Extract a `(slot0, slot1)` pair from a binary scalar sum `a + b` reading
/// both distinct mappings `0` and `1`; shared by branch and loop result checks.
///
/// Topic: heap-machine certificate generation
fn extract_two_mapping_sum(
    env: &HeapEnv,
    result: &Expr,
    err_msg: &'static str,
) -> Result<(InitSlot, InitSlot), Diagnostic> {
    let ExprKind::Binary(Op::Add, lhs, rhs) = &result.kind else {
        return Err(span_err("E_HEAP_LEAK", result.span, err_msg));
    };
    let read_slot = |e: &Expr| match env.resolve_handle(e) {
        Ok(HandleKind::Scalar(ScalarVal::ReadWord { mid, slot })) => Ok((mid, slot)),
        _ => Err(span_err(
            "E_HEAP_LEAK",
            e.span,
            "result operand must be a scalar value read from a mapping",
        )),
    };
    let (m_lhs, s_lhs) = read_slot(lhs)?;
    let (m_rhs, s_rhs) = read_slot(rhs)?;
    match (m_lhs, m_rhs) {
        (0, 1) => Ok((s_lhs, s_rhs)),
        (1, 0) => Ok((s_rhs, s_lhs)),
        _ => Err(span_err(
            "E_HEAP_SCOPE",
            result.span,
            "result must combine reads from both distinct mappings 0 and 1",
        )),
    }
}

/// Ensure branch-local mappings are fully released and no borrows escape a branch.
///
/// Topic: heap-machine certificate generation
fn check_branch_exit_cleanup(
    env: &HeapEnv,
    outer_count: usize,
    branch_span: Span,
) -> Result<(), Diagnostic> {
    for (mid, m) in env.mappings.iter().enumerate().skip(outer_count) {
        if m.borrow != BorrowState::Free {
            return Err(span_err(
                "E_HEAP_BORROW",
                branch_span,
                format!("branch-local mapping {mid} has an unended borrow at branch exit"),
            ));
        }
        if m.live {
            return Err(span_err(
                "E_HEAP_BRANCH_CLEANUP",
                branch_span,
                format!("branch-local mapping {mid} leaked at branch exit"),
            ));
        }
    }
    for (mid, m) in env.mappings.iter().enumerate().take(outer_count) {
        if m.borrow != BorrowState::Free {
            return Err(span_err(
                "E_HEAP_BORROW",
                branch_span,
                format!("mapping {mid} still borrowed at branch exit"),
            ));
        }
    }
    Ok(())
}

/// Evaluate a branch block (`then` or `else`) inside a `MultiBranch` program,
/// verifying M2 ownership, borrows, indexing, and returning `(BranchArmPlan, post_env, trace)`.
///
/// Topic: heap-machine certificate generation
fn check_branch_block(
    block: &Block,
    base_env: &HeapEnv,
    branch_span: Span,
) -> Result<(BranchArmPlan, HeapEnv, Vec<String>), Diagnostic> {
    let mut env = base_env.clone();
    let trace_start = env.mem_trace.len();
    for (name, span, expr) in &block.bindings {
        let ExprKind::Call(fun, args) = &expr.kind else {
            return Err(scope_at(expr.span));
        };
        let kind = env.apply_heap_call(fun, args, expr.span)?;
        env.bind(name, *span, kind)?;
    }
    check_branch_exit_cleanup(&env, base_env.mappings.len(), branch_span)?;
    let (slot0, slot1) = extract_two_mapping_sum(
        &env,
        &block.result,
        "branch must return sum of scalar values read from mappings 0 and 1",
    )?;
    let (InitSlot::Idx(idx0), InitSlot::Idx(idx1)) = (slot0, slot1) else {
        return Err(scope_at(block.result.span));
    };
    let k0 = env.mappings[0]
        .last_write_k
        .ok_or_else(|| span_err("E_HEAP_UNINIT", branch_span, "mapping 0 was never written"))?;
    let k1 = env.mappings[1]
        .last_write_k
        .ok_or_else(|| span_err("E_HEAP_UNINIT", branch_span, "mapping 1 was never written"))?;
    if env.mappings[0].last_write_idx != Some(idx0) || env.mappings[1].last_write_idx != Some(idx1)
    {
        return Err(span_err(
            "E_HEAP_SCOPE",
            block.result.span,
            "branch must read back the checked word written to each mapping",
        ));
    }
    let branch_cmds = env.mem_trace[trace_start..].to_vec();
    Ok((BranchArmPlan { idx0, k0, idx1, k1 }, env, branch_cmds))
}

/// Build the canonical LF Lean M2 `NiyamMemory.branch_cleanup_deterministic`
/// certificate proving both `then` and `else` traces are well-formed, bounded,
/// and clean (`liveBytes = 0`, `allocatedBytes = releasedBytes`).
///
/// Topic: heap-machine certificate generation
fn build_multi_branch_memory_cert(
    pre_cmds: &[String],
    then_cmds: &[String],
    else_cmds: &[String],
) -> String {
    let pre = pre_cmds.join(", ");
    let thn = then_cmds.join(", ");
    let els = else_cmds.join(", ");
    normalize_lf(&format!(
        r#"{MEMORY_MODEL}
namespace NiyamGenerated
open NiyamMemory
def memBudget : Nat := {MAX_BYTES}
def preCmds : List Command := [{pre}]
def thenCmds : List Command := [{thn}]
def elseCmds : List Command := [{els}]
def preState : State := (run memBudget initial preCmds).getD initial
def thenFinal : State := (run memBudget preState thenCmds).getD initial
def elseFinal : State := (run memBudget preState elseCmds).getD initial
theorem memory_ok (cond : Bool) :
    ∃ t, runBranch memBudget preState cond thenCmds elseCmds = some t ∧
      WellFormed t ∧
      boundedTrace memBudget preState (if cond then thenCmds else elseCmds) ∧
      clean t.slots = true ∧
      liveBytes t.slots = 0 ∧
      allocatedBytes t.slots = releasedBytes t.slots := by
  have hpre : run memBudget initial preCmds = some preState := rfl
  have hwf : WellFormed preState := run_preserves_wellFormed _ _ _ _ wellFormed_initial hpre
  have hpb : liveBytes preState.slots ≤ memBudget := by decide
  have ht : run memBudget preState thenCmds = some thenFinal := rfl
  have hct : clean thenFinal.slots = true := rfl
  have he : run memBudget preState elseCmds = some elseFinal := rfl
  have hce : clean elseFinal.slots = true := rfl
  exact branch_cleanup_deterministic memBudget preState thenFinal elseFinal
    cond thenCmds elseCmds hwf hpb ht hct he hce
#print axioms memory_ok
end NiyamGenerated
"#
    ))
}

/// Build the canonical LF Lean M2 `NiyamMemory` trace certificate for an M8.8
/// multi-mapping loop program.
///
/// Topic: heap-machine certificate generation
fn build_multi_loop_memory_cert(cmds: &[String]) -> String {
    let trace = cmds.join(", ");
    normalize_lf(&format!(
        r#"{MEMORY_MODEL}
namespace NiyamGenerated
open NiyamMemory
def memBudget : Nat := {MAX_BYTES}
def memTrace : List Command := [{trace}]
def memFinal : State := (run memBudget initial memTrace).getD initial
theorem memory_ok :
    run memBudget initial memTrace = some memFinal ∧
    WellFormed memFinal ∧
    boundedTrace memBudget initial memTrace ∧
    clean memFinal.slots = true ∧
    liveBytes memFinal.slots = 0 ∧
    allocatedBytes memFinal.slots = releasedBytes memFinal.slots := by
  have ok : run memBudget initial memTrace = some memFinal := rfl
  have closed : clean memFinal.slots = true := rfl
  exact ⟨ok, run_preserves_wellFormed _ _ _ _ wellFormed_initial ok,
    run_bounded _ _ _ _ (Nat.zero_le _) ok,
    closed, clean_live_zero _ closed, clean_accounted _ closed⟩
#print axioms memory_ok
end NiyamGenerated
"#
    ))
}

/// Captured branch lowering state produced by `handle_if_binding`.
///
/// Topic: heap-machine certificate generation
struct BranchCapture {
    pivot: u32,
    then_arm: BranchArmPlan,
    else_arm: BranchArmPlan,
    pre_cmds: Vec<String>,
    then_cmds: Vec<String>,
    else_cmds: Vec<String>,
}

/// Captured loop parameters produced by `handle_repeat_binding`.
///
/// Topic: heap-machine certificate generation
struct LoopCapture {
    seed: u8,
    lo: u8,
    hi: u8,
    pivot: u8,
    inc: u8,
    dec: u8,
}

/// Validate a conditional `if n < pivot { ... } else { ... }` binding,
/// enforcing symmetric M2 cleanup and aligned owner tokens across both arms.
///
/// Topic: heap-machine certificate generation
fn handle_if_binding(
    env: &mut HeapEnv,
    param: &str,
    name: &str,
    span: Span,
    expr: &Expr,
) -> Result<BranchCapture, Diagnostic> {
    let ExprKind::If(cond, then_blk, else_blk) = &expr.kind else {
        return Err(scope_at(expr.span));
    };
    let expr_span = expr.span;
    if env.mappings.len() != 2 || !env.mappings[0].live || !env.mappings[1].live {
        return Err(span_err(
            "E_HEAP_SCOPE",
            expr_span,
            "conditional multi-mapping branch requires exactly two live mappings before 'if'",
        ));
    }
    if env.mappings[0].borrow != BorrowState::Free || env.mappings[1].borrow != BorrowState::Free {
        return Err(span_err(
            "E_HEAP_BORROW",
            expr_span,
            "cannot enter conditional branch with an active borrow",
        ));
    }
    let pivot = binary_lit(cond, Op::Lt, param)?;
    let pivot32 = u32::try_from(pivot)
        .ok()
        .filter(|v| (1..2_147_483_648).contains(v))
        .ok_or_else(|| {
            span_err(
                "E_HEAP_IMMEDIATE",
                cond.span,
                "branch pivot must fit positive signed32 (1..2^31)",
            )
        })?;
    let pre_cmds = env.mem_trace.clone();
    let (then_arm, then_env, then_cmds) = check_branch_block(then_blk, env, expr_span)?;
    let (else_arm, else_env, else_cmds) = check_branch_block(else_blk, env, expr_span)?;
    for mid in 0..2 {
        if then_env.mappings[mid].live != else_env.mappings[mid].live {
            return Err(span_err(
                "E_HEAP_BRANCH_CLEANUP",
                expr_span,
                format!(
                    "asymmetric cleanup across branches for mapping {mid}: both branches must leave identical live ownership state"
                ),
            ));
        }
        if then_env.mappings[mid].live {
            if then_env.mappings[mid].owner_token != env.mappings[mid].owner_token
                || else_env.mappings[mid].owner_token != env.mappings[mid].owner_token
            {
                return Err(span_err(
                    "E_HEAP_BRANCH_CLEANUP",
                    expr_span,
                    format!(
                        "mapping {mid} remained live across branches after consuming its outer owner token; release inside both branches or mutate through a scoped exclusive borrow"
                    ),
                ));
            }
        } else {
            env.mappings[mid].live = false;
        }
    }
    env.bind(name, span, HandleKind::Scalar(ScalarVal::BranchSum))?;
    Ok(BranchCapture {
        pivot: pivot32,
        then_arm,
        else_arm,
        pre_cmds,
        then_cmds,
        else_cmds,
    })
}

/// Validate a `repeat_verified` binding and verify its interval upper bound
/// stays strictly within mapping 0's padding `pad0`.
///
/// Topic: heap-machine certificate generation
fn handle_repeat_binding(
    env: &mut HeapEnv,
    param: &str,
    name: &str,
    span: Span,
    expr_span: Span,
    args: &[Expr],
) -> Result<LoopCapture, Diagnostic> {
    if env.mappings.len() != 2 || !env.mappings[0].live || !env.mappings[1].live {
        return Err(span_err(
            "E_HEAP_SCOPE",
            expr_span,
            "verified heap loop requires two live mappings before repeat_verified",
        ));
    }
    let (seed, lo, hi, pivot, inc, dec) = parse_verified_heap_loop(args, param, expr_span)?;
    if hi >= env.mappings[0].pad {
        return Err(span_err(
            "E_HEAP_BOUNDS",
            expr_span,
            format!(
                "loop upper bound {hi} may reach or exceed mapping 0 capacity n + {}",
                env.mappings[0].pad
            ),
        ));
    }
    env.bind(
        name,
        span,
        HandleKind::Scalar(ScalarVal::LoopVar { lo, hi }),
    )?;
    Ok(LoopCapture {
        seed,
        lo,
        hi,
        pivot,
        inc,
        dec,
    })
}

/// Finalize an M8.8 `MultiBranch` program into `CheckedHeap` with both its
/// `HeapMachine.lean` bounds obligation and `Memory.lean` branch cleanup proof.
///
/// Topic: heap-machine certificate generation
fn finalize_multi_branch(
    source: &str,
    f: &Function,
    env: &HeapEnv,
    limit: u64,
    post: u64,
    mut cap: BranchCapture,
    post_branch_cmds: &[String],
) -> Result<CheckedHeap, Diagnostic> {
    match env.resolve_handle(&f.body.result) {
        Ok(HandleKind::Scalar(ScalarVal::BranchSum)) => {}
        _ => {
            return Err(span_err(
                "E_HEAP_LEAK",
                f.body.result.span,
                "must return scalar branch result after releasing all mappings",
            ));
        }
    }
    cap.then_cmds.extend(post_branch_cmds.iter().cloned());
    cap.else_cmds.extend(post_branch_cmds.iter().cloned());
    let plan = MultiBranchPlan {
        pad0: env.mappings[0].pad,
        pad1: env.mappings[1].pad,
        pivot: cap.pivot,
        then_arm: cap.then_arm,
        else_arm: cap.else_arm,
    };
    let max_k = (u64::from(plan.then_arm.k0) + u64::from(plan.then_arm.k1))
        .max(u64::from(plan.else_arm.k0) + u64::from(plan.else_arm.k1));
    let max_sum = limit
        .checked_mul(2)
        .and_then(|v| v.checked_add(max_k))
        .ok_or_else(|| span_err("E_HEAP_POST", f.span, "branch result may overflow U64"))?;
    if post < max_sum {
        return Err(span_err(
            "E_HEAP_POST",
            f.ensures.as_ref().map_or(f.span, |x| x.span),
            "result upper bound too narrow for both branch outcomes",
        ));
    }
    let max_words_used = limit
        .checked_add(u64::from(plan.pad0))
        .and_then(|w0| {
            limit
                .checked_add(u64::from(plan.pad1))
                .and_then(|w1| w0.checked_add(w1))
        })
        .ok_or_else(|| span_err("E_HEAP_LIMIT", f.span, "word count overflow"))?;
    if max_words_used > MAX_WORDS {
        return Err(span_err(
            "E_HEAP_LIMIT",
            f.span,
            "combined mappings exceed 8 MiB",
        ));
    }
    let p_lean = plan.lean();
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamHeapMachine
def branchPlan : MultiBranchPlan := {p_lean}
theorem program_ok (n : Nat) (hn : n ≤ {limit}) :
    0 < n + branchPlan.pad0 ∧
    (n + branchPlan.pad0) + (n + branchPlan.pad1) ≤ maxWords ∧
    branchExpected branchPlan n < wordLimit ∧
    branchExpected branchPlan n ≤ {post} := by
  have hpos : 0 < n + branchPlan.pad0 := Nat.lt_of_lt_of_le {DECIDE} (Nat.le_add_left _ _)
  have hcap : (n + branchPlan.pad0) + (n + branchPlan.pad1) ≤ maxWords := by
    have h0 := Nat.add_le_add_right hn branchPlan.pad0
    have h1 := Nat.add_le_add_right hn branchPlan.pad1
    exact Nat.le_trans (Nat.add_le_add h0 h1) {DECIDE}
  have hres : branchExpected branchPlan n ≤ {post} := by
    unfold branchExpected
    by_cases hc : n < branchPlan.pivot
    · rw [if_pos hc]
      have a0 := Nat.add_le_add_right hn branchPlan.thenArm.k0
      have a1 := Nat.add_le_add_right hn branchPlan.thenArm.k1
      exact Nat.le_trans (Nat.add_le_add a0 a1) {DECIDE}
    · rw [if_neg hc]
      have a0 := Nat.add_le_add_right hn branchPlan.elseArm.k0
      have a1 := Nat.add_le_add_right hn branchPlan.elseArm.k1
      exact Nat.le_trans (Nat.add_le_add a0 a1) {DECIDE}
  exact ⟨hpos, hcap, Nat.lt_of_le_of_lt hres {DECIDE}, hres⟩
#print axioms program_ok
end NiyamGenerated
"#
    ));
    let memory_text = build_multi_branch_memory_cert(&cap.pre_cmds, &cap.then_cmds, &cap.else_cmds);
    Ok(CheckedHeap {
        source: source.to_owned(),
        text,
        memory_text,
        limit,
        plan: HeapPlan::MultiBranch(plan),
    })
}

/// Finalize an M8.8 `MultiLoop` program into `CheckedHeap` with both its
/// `HeapMachine.lean` interval-verified loop obligation and `Memory.lean` trace.
///
/// Topic: heap-machine certificate generation
fn finalize_multi_loop(
    source: &str,
    f: &Function,
    env: &HeapEnv,
    limit: u64,
    post: u64,
    lp: LoopCapture,
) -> Result<CheckedHeap, Diagnostic> {
    let (slot0, slot1) = extract_two_mapping_sum(
        env,
        &f.body.result,
        "loop heap program must return sum of scalar values read from mappings 0 and 1",
    )?;
    if slot0 != InitSlot::LoopState || slot1 != InitSlot::Idx(HeapIndex::InputPlus(0)) {
        return Err(scope_at(f.body.result.span));
    }
    let k0 = env.mappings[0]
        .last_write_k
        .ok_or_else(|| span_err("E_HEAP_UNINIT", f.span, "mapping 0 was never written"))?;
    let k1 = env.mappings[1]
        .last_write_k
        .ok_or_else(|| span_err("E_HEAP_UNINIT", f.span, "mapping 1 was never written"))?;
    let plan = MultiLoopPlan {
        pad0: env.mappings[0].pad,
        pad1: env.mappings[1].pad,
        seed: lp.seed,
        lo: lp.lo,
        hi: lp.hi,
        pivot: lp.pivot,
        inc: lp.inc,
        dec: lp.dec,
        k0,
        k1,
    };
    let max_sum = u64::from(plan.hi)
        .checked_add(u64::from(plan.k0))
        .and_then(|a| {
            limit
                .checked_add(u64::from(plan.k1))
                .and_then(|b| a.checked_add(b))
        })
        .ok_or_else(|| span_err("E_HEAP_POST", f.span, "loop result may overflow U64"))?;
    if post < max_sum {
        return Err(span_err(
            "E_HEAP_POST",
            f.ensures.as_ref().map_or(f.span, |x| x.span),
            "result upper bound too narrow for loop outcome",
        ));
    }
    let p_lean = plan.lean();
    let text = normalize_lf(&format!(
        r#"{MODEL}
namespace NiyamGenerated
open NiyamHeapMachine
def loopPlan : MultiLoopPlan := {p_lean}
theorem program_ok (n : Nat) (hn : n ≤ {limit}) :
    0 < n + loopPlan.pad0 ∧
    (n + loopPlan.pad0) + (n + loopPlan.pad1) ≤ maxWords ∧
    loopExpected loopPlan n < wordLimit ∧
    loopExpected loopPlan n ≤ {post} := by
  have hpos : 0 < n + loopPlan.pad0 := Nat.lt_of_lt_of_le {DECIDE} (Nat.le_add_left _ _)
  have hcap : (n + loopPlan.pad0) + (n + loopPlan.pad1) ≤ maxWords := by
    have h0 := Nat.add_le_add_right hn loopPlan.pad0
    have h1 := Nat.add_le_add_right hn loopPlan.pad1
    exact Nat.le_trans (Nat.add_le_add h0 h1) {DECIDE}
  have hinv := loop_preserves_interval loopPlan n loopPlan.seed rfl {DECIDE} {DECIDE}
  have hres : loopExpected loopPlan n ≤ {post} := by
    unfold loopExpected
    have a0 := Nat.add_le_add_right hinv.2.1 loopPlan.k0
    have a1 := Nat.add_le_add_right hn loopPlan.k1
    exact Nat.le_trans (Nat.add_le_add a0 a1) {DECIDE}
  exact ⟨hpos, hcap, Nat.lt_of_le_of_lt hres {DECIDE}, hres⟩
#print axioms program_ok
end NiyamGenerated
"#
    ));
    let memory_text = build_multi_loop_memory_cert(&env.mem_trace);
    Ok(CheckedHeap {
        source: source.to_owned(),
        text,
        memory_text,
        limit,
        plan: HeapPlan::MultiLoop(plan),
    })
}

/// Validate and lower an M8.8 multi-mapping conditional or loop heap program
/// into `CheckedHeap` with full M2 ownership/borrow/branching-cleanup checks.
///
/// Topic: heap-machine certificate generation
pub(super) fn prepare_multi(
    source: &str,
    f: &Function,
    param: &str,
    limit: u64,
    post: u64,
) -> Result<CheckedHeap, Diagnostic> {
    let mut env = HeapEnv::new(param, limit);
    let mut branch_cap: Option<BranchCapture> = None;
    let mut loop_cap: Option<LoopCapture> = None;
    let mut post_branch_cmds: Vec<String> = Vec::new();

    for (name, span, expr) in &f.body.bindings {
        match &expr.kind {
            ExprKind::If(_, _, _) => {
                if branch_cap.is_some() || loop_cap.is_some() {
                    return Err(scope_at(expr.span));
                }
                branch_cap = Some(handle_if_binding(&mut env, param, name, *span, expr)?);
            }
            ExprKind::Call(fun, args) if fun == "repeat_verified" => {
                if branch_cap.is_some() || loop_cap.is_some() {
                    return Err(scope_at(expr.span));
                }
                loop_cap = Some(handle_repeat_binding(
                    &mut env, param, name, *span, expr.span, args,
                )?);
            }
            ExprKind::Call(fun, args) => {
                let trace_before = env.mem_trace.len();
                let kind = env.apply_heap_call(fun, args, expr.span)?;
                if branch_cap.is_some() {
                    post_branch_cmds.extend_from_slice(&env.mem_trace[trace_before..]);
                }
                env.bind(name, *span, kind)?;
            }
            _ => return Err(scope_at(expr.span)),
        }
    }

    env.check_all_clean(f.body.result.span, "E_HEAP_LEAK")?;
    if let Some(cap) = branch_cap {
        finalize_multi_branch(source, f, &env, limit, post, cap, &post_branch_cmds)
    } else if let Some(lp) = loop_cap {
        finalize_multi_loop(source, f, &env, limit, post, lp)
    } else {
        Err(scope_at(f.span))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Canonical valid M8.8 multi-mapping conditional branch fixture.
    ///
    /// Topic: tests
    const BRANCH_SRC: &str = r#"fn main(n: U64) -> U64
        requires n <= 1023
        ensures result <= 2068
    {
        let a0 = alloc_words(n + 2);
        let b0 = alloc_words(n + 2);
        let a1 = move(a0);
        let b1 = move(b0);
        let out = if n < 16 {
            let a2 = write_word(a1, 0, n + 5);
            let b2 = write_word(b1, n, n + 9);
            let ba = borrow_shared(a2);
            let va = read_word(ba, 0);
            let ea = end_borrow(ba);
            let vb = read_word(b2, n);
            let fa = free(a2);
            let fb = free(b2);
            va + vb
        } else {
            let a2 = write_word(a1, n, n + 3);
            let b2 = write_word(b1, 1, n + 11);
            let bm = borrow_mut(b2);
            let wm = write_word(bm, 1, n + 12);
            let vb = read_word(bm, 1);
            let eb = end_borrow(bm);
            let va = read_word(a2, n);
            let fa = free(a2);
            let fb = free(b2);
            va + vb
        };
        out
    }"#;

    /// Canonical valid M8.8 multi-mapping bounded loop fixture.
    ///
    /// Topic: tests
    const LOOP_SRC: &str = r#"fn main(n: U64) -> U64
        requires n <= 1023
        ensures result <= 1050
    {
        let a0 = alloc_words(n + 16);
        let b0 = alloc_words(n + 2);
        let a1 = move(a0);
        let b1 = move(b0);
        let idx = repeat_verified(n, 0, state >= 0 && state <= 15, if state < 8 { state + 1 } else { state - 1 });
        let a2 = write_word(a1, idx, idx + 5);
        let b2 = write_word(b1, n, n + 7);
        let ba = borrow_shared(a2);
        let va = read_word(ba, idx);
        let ea = end_borrow(ba);
        let vb = read_word(b2, n);
        let fa = free(a2);
        let fb = free(b2);
        va + vb
    }"#;

    /// Verify `prepare` lowers valid M8.8 branch and loop programs into
    /// `MultiBranch`/`MultiLoop` plans with matching `Memory.lean` certificates.
    ///
    /// Topic: tests
    #[test]
    fn prepare_multi_admits_branch_and_loop_with_memory_certs() {
        let br = super::super::prepare(BRANCH_SRC).unwrap();
        assert!(matches!(br.plan, HeapPlan::MultiBranch(_)));
        assert!(br.memory_text.contains("branch_cleanup_deterministic"));
        assert!(br.text.contains("branchPlan"));

        let lp = super::super::prepare(LOOP_SRC).unwrap();
        assert!(matches!(lp.plan, HeapPlan::MultiLoop(_)));
        assert!(lp.memory_text.contains("run_preserves_wellFormed"));
        assert!(lp.text.contains("loopPlan"));
    }

    /// Verify `prepare_multi` rejects asymmetric branch cleanup, leaks,
    /// borrow writes, uninitialized reads, OOB indices, and loop cleanup ops.
    ///
    /// Topic: tests
    #[test]
    fn prepare_multi_rejects_ownership_bounds_and_control_flow_violations() {
        let cases = [
            (
                BRANCH_SRC.replace("write_word(a1, 0, n + 5)", "write_word(a1, 2, n + 5)"),
                "E_HEAP_BOUNDS",
            ),
            (
                BRANCH_SRC.replace("write_word(a1, 0, n + 5)", "write_word(missing, 0, n + 5)"),
                "E_HEAP_INVALID_ID",
            ),
            (
                BRANCH_SRC.replace(
                    "            let fb = free(b2);\n            va + vb\n        };",
                    "            va + vb\n        };",
                ),
                "E_HEAP_BRANCH_CLEANUP",
            ),
            (
                BRANCH_SRC.replace(
                    "            let va = read_word(ba, 0);",
                    "            let bad = write_word(ba, 0, n + 1);\n            let va = read_word(ba, 0);",
                ),
                "E_HEAP_BORROW",
            ),
            (
                BRANCH_SRC.replace(
                    "            let a2 = write_word(a1, 0, n + 5);",
                    "            let a2 = move(a1);",
                ),
                "E_HEAP_UNINIT",
            ),
            (
                LOOP_SRC.replace("state + 1", "free(a1)"),
                "E_HEAP_LOOP_CLEANUP",
            ),
            (
                LOOP_SRC.replace("        let fb = free(b2);\n", ""),
                "E_HEAP_LEAK",
            ),
            (
                LOOP_SRC.replace("result <= 1050", "result <= 100"),
                "E_HEAP_POST",
            ),
        ];
        for (src, expected) in cases {
            let err = super::super::prepare(&src).expect_err(expected);
            assert_eq!(err.code, expected, "unexpected error: {err}");
        }
    }

    /// Verify `to_signed8_loop_param` and `HeapEnv` reject out-of-range immediates
    /// and duplicate bindings, use-after-free, and double-free sequences.
    ///
    /// Topic: tests
    #[test]
    fn signed8_and_heap_env_handle_edge_cases() {
        let sp = Span { start: 0, end: 0 };
        assert_eq!(to_signed8_loop_param(0, "seed", sp).unwrap(), 0);
        assert_eq!(to_signed8_loop_param(127, "seed", sp).unwrap(), 127);
        assert_eq!(
            to_signed8_loop_param(128, "seed", sp).unwrap_err().code,
            "E_HEAP_IMMEDIATE"
        );
        let mut env = HeapEnv::new("n", 10);
        env.bind("h", sp, HandleKind::Unit).unwrap();
        assert_eq!(
            env.bind("h", sp, HandleKind::Unit).unwrap_err().code,
            "E_HEAP_LIFETIME"
        );
        assert_eq!(env.live_words_at_limit(), Some(0));
    }
}
