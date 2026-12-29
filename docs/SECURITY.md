# Security

## Index

- Trust boundary: compiler, proof checker and artifacts
- Build and interop: dependency and authority decisions
- Reporting: evidence and private disclosure

## Trust boundary

Treat source programs, bundles, proof candidates and external tool responses as untrusted inputs. Strict admission requires all supported obligations to pass the pinned Lean kernel under the approved axiom policy. Reject missing, malformed or stale certificates, checker failures and unsupported features. Identify the checked theorem, model, bound source or bytes, and trusted components for each claimed property. [VERIFICATION.md](VERIFICATION.md) describes the current coverage.

Artifact digests bind evidence to bytes. A mutable manifest with updated digests cannot authenticate its publisher. Verify through the profile's checker and replay path. Keep source-lowering correspondence, the Rust emitter and toolchain, and unmodeled native adapters or OS behavior in the assurance boundary. Review resource exhaustion, side channels and host faults separately.

## Build and interop

Use the reviewed dependency lock, pinned tools and CI checksum verification. Treat build scripts, procedural macros and native dependencies as separate authority decisions. Keep credentials out of artifacts, fixtures and logs. Default-deny foreign native linking and arbitrary shared pointers in verified mode. Classify future approved wrappers as proven, explicitly trusted, isolated or unsupported, and record their ABI, ownership, effects and resource bounds. Proposed isolation needs platform enforcement and review. See the [security model](../SECURITY_MODEL.md) and [Rust interop proposal](../RUST_INTEROP.md).

## Reporting

Record the revision, command, profile, model, checker version, evidence and open assumptions. Submit vulnerability details privately through a maintainer-approved channel. The public release disclosure channel remains to be established. Independent review and reproducible evidence are prerequisites for a production security designation. See the [root security model](../SECURITY_MODEL.md#reporting-and-review).
