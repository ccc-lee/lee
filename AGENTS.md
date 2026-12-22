# Working with this repository

Rue is a dependently typed functional language. Its syntax looks like Lean 4, but it is **not** Lean: read [skills/rue/SKILL.md](skills/rue/SKILL.md) before writing `.rue` or `.core` files.

| Task | Read |
|---|---|
| The plan and milestones | [doc/roadmap.md](doc/roadmap.md) |
| What a verdict trusts | [doc/trust.md](doc/trust.md) |
| Writing Rue | [skills/rue/SKILL.md](skills/rue/SKILL.md) |

Build and test:

```sh
cargo build
cargo test
```

Rules:

- `crates/rue-core` (the kernel) has no external dependencies; `crates/rue-check` depends on `rue-core` alone.
- Overflow checks stay on in every profile.
- Every soundness bug goes into [doc/soundness.md](doc/soundness.md) with a regression test in `tests/core/reject/` or `tests/reject/`.
- Commit messages: `<area>: <what changed>`.
