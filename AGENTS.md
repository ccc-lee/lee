# Working with this repository

Lee is a dependently typed functional language. Its syntax looks like Lean 4, but it is **not** Lean: read [skills/lee/SKILL.md](skills/lee/SKILL.md) before writing `.lee` or `.core` files.

| Task | Read |
|---|---|
| The plan and milestones | [doc/roadmap.md](doc/roadmap.md) |
| The plan after v1.0 | [doc/roadmap1.x.md](doc/roadmap1.x.md) |
| What a verdict trusts | [doc/trust.md](doc/trust.md) |
| Writing Lee | [skills/lee/SKILL.md](skills/lee/SKILL.md) |

Build and test:

```sh
cargo build
cargo test
```

Rules:

- `crates/lee-core` (the kernel) has no external dependencies; `crates/lee-check` depends on `lee-core` alone.
- Overflow checks stay on in every profile.
- Every soundness bug goes into [doc/soundness.md](doc/soundness.md) with a regression test in `tests/core/reject/` or `tests/reject/`.
- Commit messages: `<area>: <what changed>`.
- Syntax: before v1.0 it may change freely (fix what needs fixing early). From v1.0 on, a change that breaks existing programs needs a new major version (v2.0, v3.0, …); v1.x only adds.
