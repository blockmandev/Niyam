//! Experimental host execution foundation. No external scheduler or crates.
//! This is not yet a native Niyam source/ELF compilation profile.
use std::{
    collections::VecDeque,
    sync::atomic::{AtomicU64, Ordering},
    thread,
};

const MAX_NODES: usize = 100_000;
const MAX_EDGES: usize = 500_000;
const MAX_WORKERS: usize = 64;
const MAX_ROOT: u64 = u32::MAX as u64;
type Result<T> = std::result::Result<T, &'static str>;

#[derive(Debug)]
pub(crate) struct Graph {
    // IDs are dense 0..nodes. The file's edge order is part of the plan.
    weights: Vec<u64>,
    successors: Vec<Vec<usize>>,
    edges: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Plan {
    pub order: Vec<usize>,
    pub levels: Vec<usize>,
    pub values: Vec<u64>,
}

impl Graph {
    // Format: nodes <count>, then exactly count node <id> <initial value>
    // and any number of edge <from> <to> lines. Blank/comment lines allowed.
    pub(crate) fn parse(source: &str) -> Result<Self> {
        let mut lines = source.lines().filter_map(|line| {
            let line = line.split('#').next()?.trim();
            (!line.is_empty()).then_some(line)
        });
        let header = lines.next().ok_or("E_DAG: missing header")?;
        let count = header
            .strip_prefix("nodes ")
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n > 0 && n <= MAX_NODES)
            .ok_or("E_DAG: invalid node budget")?;
        let mut weights = vec![None; count];
        let mut successors = vec![Vec::new(); count];
        let mut edges = 0;
        for line in lines {
            let mut fields = line.split_whitespace();
            let kind = fields.next().ok_or("E_DAG: record")?;
            let id = fields
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n < count)
                .ok_or("E_DAG: invalid node id")?;
            let value = fields.next().ok_or("E_DAG: missing value")?;
            if fields.next().is_some() {
                return Err("E_DAG: extra field");
            }
            match kind {
                "node" => {
                    let value = value.parse::<u64>().map_err(|_| "E_DAG: invalid weight")?;
                    if weights[id].replace(value).is_some() {
                        return Err("E_DAG: duplicate node");
                    }
                }
                "edge" => {
                    let to = value
                        .parse::<usize>()
                        .ok()
                        .filter(|&n| n < count)
                        .ok_or("E_DAG: invalid target")?;
                    if edges == MAX_EDGES {
                        return Err("E_DAG: edge budget exceeded");
                    }
                    successors[id].push(to);
                    edges += 1;
                }
                _ => return Err("E_DAG: unknown record"),
            }
        }
        let weights = weights
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("E_DAG: missing node")?;
        Ok(Self {
            weights,
            successors,
            edges,
        })
    }

    pub(crate) fn execute(&self) -> Result<Plan> {
        let n = self.weights.len();
        let mut remaining = vec![0usize; n];
        for list in &self.successors {
            for &to in list {
                remaining[to] += 1;
            }
        }
        let mut ready: VecDeque<_> = (0..n).filter(|&i| remaining[i] == 0).collect();
        let mut order = Vec::with_capacity(n);
        let mut levels = vec![0usize; n];
        while let Some(node) = ready.pop_front() {
            order.push(node);
            for &to in &self.successors[node] {
                levels[to] = levels[to].max(levels[node] + 1);
                remaining[to] -= 1;
                if remaining[to] == 0 {
                    ready.push_back(to);
                }
            }
        }
        // Fail before evaluation if the graph is cyclic.
        if order.len() != n {
            return Err("E_DAG_CYCLE: dependency cycle");
        }
        self.validate_order(&order)?;
        let mut values = self.weights.clone();
        for &node in &order {
            for &to in &self.successors[node] {
                values[to] = values[to]
                    .checked_add(values[node])
                    .ok_or("E_DAG_OVERFLOW: node sum exceeds U64")?;
            }
        }
        Ok(Plan {
            order,
            levels,
            values,
        })
    }

    // Independent linear certificate replay: a full permutation, then strict
    // predecessor ranks for every edge. No use of the Kahn ready queue.
    fn validate_order(&self, order: &[usize]) -> Result<()> {
        let n = self.weights.len();
        if order.len() != n {
            return Err("E_DAG_CERT: incomplete order");
        }
        let mut rank = vec![usize::MAX; n];
        for (i, &node) in order.iter().enumerate() {
            if node >= n || rank[node] != usize::MAX {
                return Err("E_DAG_CERT: invalid permutation");
            }
            rank[node] = i;
        }
        for (from, list) in self.successors.iter().enumerate() {
            for &to in list {
                if rank[from] >= rank[to] {
                    return Err("E_DAG_CERT: invalid dependency");
                }
            }
        }
        Ok(())
    }

    pub(crate) fn edge_count(&self) -> usize {
        self.edges
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Search {
    pub root: Option<u64>,
    pub tested: u64,
    pub workers: usize,
}

fn validate_range(lo: u64, hi: u64, divisor: u64) -> Result<()> {
    if lo > hi || hi > MAX_ROOT || divisor == 0 {
        return Err("E_STREAM: require lo <= hi <= 4294967295 and nonzero divisor");
    }
    Ok(())
}

// Half-open contiguous partitions. Products fit U64: count <= 2^32,
// workers <= 64. No range-sized allocation or job queue.
fn partition(lo: u64, count: u64, workers: usize, i: usize) -> (u64, u64) {
    (
        lo + count * i as u64 / workers as u64,
        lo + count * (i + 1) as u64 / workers as u64,
    )
}

pub(crate) fn stream_square(lo: u64, hi: u64, divisor: u64, workers: usize) -> Result<Search> {
    validate_range(lo, hi, divisor)?;
    if !(1..=MAX_WORKERS).contains(&workers) {
        return Err("E_STREAM: workers must be 1..64");
    }
    let count = hi - lo + 1;
    let workers = (workers as u64).min(count) as usize;
    let best = AtomicU64::new(u64::MAX);
    let tested = AtomicU64::new(0);
    let scan = |i| {
        let (start, end) = partition(lo, count, workers, i);
        let mut local = 0;
        for root in start..end {
            // A stale relaxed load can only cause extra work, never prune a
            // smaller candidate: best monotonically decreases to a real match.
            if root >= best.load(Ordering::Relaxed) {
                break;
            }
            local += 1;
            if (root * root).is_multiple_of(divisor) {
                best.fetch_min(root, Ordering::Relaxed);
                break;
            }
        }
        tested.fetch_add(local, Ordering::Relaxed);
    };
    // No external threadpool; one-worker baseline uses the caller.
    if workers == 1 {
        scan(0);
    } else {
        thread::scope(|scope| -> Result<()> {
            for i in 0..workers {
                let scan = &scan;
                thread::Builder::new()
                    .stack_size(256 * 1024)
                    .spawn_scoped(scope, move || scan(i))
                    .map_err(|_| "E_STREAM: worker creation failed")?;
            }
            Ok(())
        })?;
    }
    let root = best.into_inner();
    Ok(Search {
        root: (root != u64::MAX).then_some(root),
        tested: tested.into_inner(),
        workers,
    })
}

// Deliberately narrow symbolic rule, independently modeled in Lean:
// 9999 | n^2 iff 3333 | n. No unverified general solver.
pub(crate) fn symbolic_square_9999(lo: u64, hi: u64) -> Result<Search> {
    validate_range(lo, hi, 9999)?;
    let root = lo.div_ceil(3333) * 3333;
    let root = (root <= hi).then_some(root);
    if root.is_some_and(|r| !(r * r).is_multiple_of(9999)) {
        return Err("E_STREAM: symbolic witness mismatch");
    }
    Ok(Search {
        root,
        tested: u64::from(root.is_some()),
        workers: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const DIAMOND: &str = include_str!("../../../examples/execution_diamond.nydag");

    #[test]
    fn dag_dependency_and_values() {
        let graph = Graph::parse(DIAMOND).unwrap();
        let plan = graph.execute().unwrap();
        assert_eq!(plan.order, [0, 1, 2, 3]);
        assert_eq!(plan.levels, [0, 1, 1, 2]);
        assert_eq!(plan.values, [2, 5, 7, 23]);
        assert_eq!(graph.edge_count(), 4);
        for forged in [[0, 2, 3, 1], [0, 1, 1, 3], [4, 1, 2, 3]] {
            assert!(graph.validate_order(&forged).is_err());
        }
        assert!(graph.validate_order(&[0, 1, 2]).is_err());
    }

    #[test]
    fn dag_rejects_cycle_malformed_overflow() {
        for source in [
            "nodes 0",
            "nodes 100001",
            "nodes 1\nnode 0 1\nnode 0 2",
            "nodes 2\nnode 0 1",
            "nodes 1\nnode 0 1\nedge 0 1",
        ] {
            assert!(Graph::parse(source).is_err(), "{source}");
        }
        let cycle = Graph::parse("nodes 2\nnode 0 1\nnode 1 2\nedge 0 1\nedge 1 0").unwrap();
        assert_eq!(cycle.execute(), Err("E_DAG_CYCLE: dependency cycle"));
        let overflow =
            Graph::parse("nodes 2\nnode 0 18446744073709551615\nnode 1 1\nedge 0 1").unwrap();
        assert!(overflow.execute().is_err());
    }

    #[test]
    fn partitions_are_bounded_complete_and_disjoint() {
        for count in 1..=100 {
            for workers in 1..=64.min(count as usize) {
                let mut next = 17;
                for i in 0..workers {
                    let (start, end) = partition(17, count, workers, i);
                    assert_eq!(start, next);
                    assert!(end > start);
                    next = end;
                }
                assert_eq!(next, 17 + count);
            }
        }
    }

    #[test]
    fn stream_deterministic_and_bounded() {
        for (lo, hi, divisor) in [
            (1, 1_000_000_000, 9999),
            (0, 0, 1),
            (1, 100, 9999),
            (MAX_ROOT - 20, MAX_ROOT, 17),
            (10, 100, 9),
        ] {
            // For the billion-range fixture, the sequential oracle exits at 3333.
            let expected = (lo..=hi).find(|n| (n * n).is_multiple_of(divisor));
            for workers in [1, 2, 4, 8, 16] {
                let result = stream_square(lo, hi, divisor, workers).unwrap();
                assert_eq!(result.root, expected);
                assert!(result.tested <= hi - lo + 1);
            }
        }
        assert!(stream_square(1, 2, 0, 1).is_err());
        assert!(stream_square(0, MAX_ROOT + 1, 1, 1).is_err());
        assert!(stream_square(1, 2, 2, 65).is_err());
    }

    #[test]
    fn symbolic_matches_stream_at_boundaries() {
        for (lo, hi) in [
            (0, 0),
            (1, 1_000_000_000),
            (3333, 3333),
            (3334, 6665),
            (3334, 6666),
            (MAX_ROOT - 5000, MAX_ROOT),
        ] {
            assert_eq!(
                symbolic_square_9999(lo, hi).unwrap().root,
                stream_square(lo, hi, 9999, 4).unwrap().root
            );
        }
    }
}
