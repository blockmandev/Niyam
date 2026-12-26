//! Experimental closed memory traces; trusted source-to-model lowering.
//! Names never enter generated Lean code. The independent model checks validity.
use niyam_syntax::{Diagnostic, Span};
use std::collections::BTreeMap;

const MAX_SOURCE: usize = 65_536;
const MAX_COMMANDS: usize = 128;

#[derive(Clone, Copy)]
struct Handle {
    slot: usize,
    id: usize,
}

/// Canonical Lean data expression, not a proof of ownership.
pub struct Trace {
    budget: u64,
    commands: Vec<String>,
}
impl Trace {
    pub fn budget(&self) -> u64 {
        self.budget
    }
    pub fn lean_commands(&self) -> String {
        format!("[{}]", self.commands.join(", "))
    }
}

fn number(token: &str, span: Span) -> Result<u64, Diagnostic> {
    if !token.is_empty()
        && token.bytes().all(|c| c.is_ascii_digit())
        && let Ok(n) = token.parse()
    {
        return Ok(n);
    }
    Err(Diagnostic::new(
        "E_MEMORY_NUMBER",
        span,
        "expected a decimal U64",
    ))
}

fn bind(
    names: &mut BTreeMap<String, Handle>,
    name: &str,
    handle: Handle,
    span: Span,
) -> Result<(), Diagnostic> {
    let mut chars = name.bytes();
    if !chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == b'_')
        || name.len() > 64
        || names.contains_key(name)
    {
        return Err(Diagnostic::new(
            "E_MEMORY_NAME",
            span,
            "expected a fresh ASCII handle name (max 64 bytes)",
        ));
    }
    names.insert(name.to_owned(), handle);
    Ok(())
}

pub fn parse(source: &str) -> Result<Trace, Diagnostic> {
    if source.len() > MAX_SOURCE {
        return Err(Diagnostic::new(
            "E_MEMORY_LIMIT",
            Span {
                start: 0,
                end: source.len(),
            },
            "memory trace exceeds 64 KiB",
        ));
    }
    let mut names = BTreeMap::new();
    let mut next = 0;
    let mut slots = 0;
    let mut budget = None;
    let mut commands = Vec::new();
    let mut start = 0;
    for line in source.split_inclusive('\n') {
        let span = Span {
            start,
            end: start + line.len(),
        };
        start += line.len();
        let code = line.split("//").next().unwrap_or_default();
        let parts: Vec<_> = code.split_ascii_whitespace().collect();
        if parts.is_empty() {
            continue;
        }
        let invalid = || {
            Diagnostic::new(
                "E_MEMORY_SYNTAX",
                span,
                "malformed or unsupported memory command",
            )
        };
        if budget.is_none() {
            match parts.as_slice() {
                ["budget", n] => {
                    budget = Some(number(n, span)?);
                    continue;
                }
                _ => {
                    return Err(Diagnostic::new(
                        "E_MEMORY_BUDGET",
                        span,
                        "first command must declare budget",
                    ));
                }
            }
        }
        if commands.len() == MAX_COMMANDS {
            return Err(Diagnostic::new(
                "E_MEMORY_LIMIT",
                span,
                "at most 128 resource commands",
            ));
        }
        let lookup = |name: &str| {
            names
                .get(name)
                .copied()
                .ok_or_else(|| Diagnostic::new("E_MEMORY_NAME", span, "unknown handle"))
        };
        let cmd = match parts.as_slice() {
            ["alloc", name, n] => {
                let bytes = number(n, span)?;
                bind(
                    &mut names,
                    name,
                    Handle {
                        slot: slots,
                        id: next,
                    },
                    span,
                )?;
                next += 1;
                slots += 1;
                format!(".alloc {bytes}")
            }
            [op @ ("move" | "borrow_shared" | "borrow_mut"), name, fresh] => {
                let Handle { slot, id } = lookup(name)?;
                bind(&mut names, fresh, Handle { slot, id: next }, span)?;
                next += 1;
                let constructor = match *op {
                    "move" => "move",
                    "borrow_shared" => "borrowShared",
                    _ => "borrowMut",
                };
                format!(".{constructor} {slot} {id}")
            }
            [op @ ("end" | "release"), name] => {
                let Handle { slot, id } = lookup(name)?;
                let constructor = if *op == "end" { "endBorrow" } else { "release" };
                format!(".{constructor} {slot} {id}")
            }
            [op @ ("read" | "write"), name, offset, width] => {
                let Handle { slot, id } = lookup(name)?;
                let offset = number(offset, span)?;
                let width = number(width, span)?;
                format!(".{op} {slot} {id} {offset} {width}")
            }
            _ => return Err(invalid()),
        };
        commands.push(cmd);
    }
    let budget = budget.ok_or_else(|| {
        Diagnostic::new(
            "E_MEMORY_BUDGET",
            Span {
                start: 0,
                end: source.len(),
            },
            "missing budget",
        )
    })?;
    Ok(Trace { budget, commands })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn canonical_lowering_and_stale_id() {
        let a = parse("budget 8\nalloc x 8\nmove x y\nread x 0 1\nrelease y").unwrap();
        let b = parse("budget 8\nalloc z 8\nmove z w\nread z 0 1\nrelease w").unwrap();
        assert_eq!(a.budget(), 8);
        assert_eq!(
            a.lean_commands(),
            "[.alloc 8, .move 0 0, .read 0 0 0 1, .release 0 1]"
        );
        assert_eq!(a.lean_commands(), b.lean_commands());
    }
    #[test]
    fn rejects_malformed_or_unbounded_input() {
        for source in [
            "",
            "alloc a 1",
            "budget 1\nalloc a +1",
            "budget 1\nalloc a 18446744073709551616",
            "budget 1\nrelease unknown",
            "budget 1\nalloc a 1\nalloc a 1",
            "budget 1\nalloc x; 1",
            "budget 1\nalloc λ 1",
            "budget 1\ncopy x y",
            "budget 1\nbudget 2",
        ] {
            assert!(parse(source).is_err(), "{source}");
        }
        assert!(parse(&" ".repeat(MAX_SOURCE + 1)).is_err());
        let many = format!("budget 1\nalloc a 1\n{}", "read a 0 1\n".repeat(128));
        assert!(parse(&many).is_err());
    }
}
