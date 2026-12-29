# Contributor conventions

## Index

- Scope and decisions: milestone, specification and approvals
- Source and review: dependency boundaries, comments and evidence

## Scope and decisions

Start with the [contributor rules](../AGENTS.md), [language specification](../LANGUAGE_SPEC.md), [root architecture](../ARCHITECTURE.md) and [approved roadmap](ROADMAP.md). Before implementation, name the milestone, files, acceptance commands, design and trust impact. Obtain the maintainer's decision for incompatible changes to semantics, interfaces, dependencies, permissions, licensing or trust. Update the specification alongside an approved semantic change.

Use the [approved layout](ARCHITECTURE.md#layout) and its renderer. Reuse the existing admission, model and error types. Preserve deterministic inputs and outputs, bounded resources, spans and stable diagnostic codes. First-party Rust defaults to safe code. Record proposed exceptions for explicit review with their proof and trust obligations.

## Source and review

Give each new or modified definition a comment that explains its purpose and a `Topic: <job>` line. Reuse the topic for that responsibility and use `Topic: tests` for tests. Record legacy undocumented definitions in the area review when an assignment calls for an inventory. A missing doc comment does not establish that a definition is unused.

Preserve positive and rejection cases. Run the applicable commands in [TESTING.md](TESTING.md) and record the checkout, versions, results and gaps. Review native fixtures and proof replay on the pinned Linux baseline. Security-relevant changes need independent review. Keep proposed cleanup in the review until assigned and approved. See the [project process](PROCESS.md).
