# Benchmarks

Each program has a Lee version (`*.lee`) and a straightforward Rust version
(`rust/*.rs`). Both print the same result.

```sh
bench/run.sh
```

## Against Lean

`bench/lean/run.sh` builds the same programs in Lean 4 (`bench/lean/*.lean`,
`lean -c` and `leanc -O3`; `LEAN_BIN` is the toolchain's `bin`) and times
both. The goal (v2.21 on) is to be at least as fast as Lean.

User time in seconds, Apple M-series, Lean 4.37.0, 2026-12-30:

| Program | Lee v2.20 | Lee v2.21 | Lee v2.23 | Lee v2.24 | Lee v2.30 | Lean |
|---|---|---|---|---|---|---|
| bintree | 0.17 | 0.01 | 0.01 | 0.01 | 0.00 | 0.01 |
| floats | 0.26 | 0.06–0.09 | 0.06 | 0.05 | 0.03 | 0.03 |
| json | 0.16 | 0.16 | 0.12 | 0.10 | 0.07 | 0.09 |
| mapfold | 0.33 | 0.29 | 0.18 | 0.17 | 0.15 | 0.12 |
| quicksort | 0.25 | 0.25 | 0.15 | 0.14 | 0.13 | 0.13 |
| matmul | | | | | 0.22 | 0.22 |

v2.21: common subexpressions and closed terms (a closed `sum (make 20)` is a
constant computed once, as Lean's `extractClosed` does), and typed floats:
a Float that only flows into Float operations is a C `double`, and a loop
parameter used only as a Float stays a double across the loop.

v2.23: the allocator's fast path inlined into the generated C, and reuse
of a unique constructor cell by a constructor built right after it.

v2.32: small objects live in 64 KB pages of one size with their own free
lists, and `List.map`/`filter` compile to tail-recursive loops: mapfold
0.12–0.13 s against Lean's 0.13 (measured side by side, machine loaded).

v2.30: new small objects are carved in sequence from large chunks (they
were separate `malloc` blocks), so a list's cells are adjacent. Measured
with other jobs running (Lean's mapfold 0.12 then, 0.15 on a quiet machine).

v2.28: `matmul` (FloatArray; Rust 0.06). `FloatArray` stores C doubles;
a read of an array right after an `inc` borrows it instead.

v2.24: a `match` on a structure reads its fields without a switch; a
`match` on a small `Nat`, `Nat.toFloat` and `Nat.repr` are cheaper.


Apple M-series, `lee build` (cc -O2 -flto) against `rustc -O`, user time in
seconds, 2026-12-25 (v1.1.1; v1.0 in parentheses). CI runs `bench/run.sh`
on every push and puts the times in the job summary.

| Program | Lee | Rust | Ratio |
|---|---|---|---|
| bintree: build and sum ten trees of depth 20 | 0.15 (0.24) | 0.56 | 0.3× |
| json: parse 2.5 MB of JSON and sum it | 0.14 (0.28) | 0.03 | 5× |
| quicksort: functional quicksort of 300 000 numbers | 0.24 (0.39) | 0.05 | 5× |
| mapfold: map, filter, fold over a million numbers, ten times | 0.31 (0.39) | 0.01 | 30× |
| floats: a million square roots and Newton iterations | 0.27 (3.1) | 0.01 | 30× |

v1.1.1: constructor fields that are proofs or types are not stored
(`Decidable` is a tag, so a comparison no longer allocates; a structure with
one data field and proofs is unboxed), case of case and `let` floating in the
IR optimizer, a partial application bound by `let` and applied once becomes
one call, and a Float's bits (a two-limb number) come straight from the
object allocator.

v1.1.0: an 8-byte object header (was 16), `-flto` so that allocation and
reference counting inline into the program, unboxed single-field types
(`Char`, `UInt8`…`UInt64`, `Float` and newtypes are their field at run time:
a character is no longer an allocation), a constructor taken apart in place
when its last reference is the one being matched, the instance of a
one-method class replaced by its method, and Clinger's fast path for decimal
literals. A `Float` is still its bits in a `Nat`, and most doubles' bits do
not fit in a small number: each Float operation allocates. Typed code
generation (unboxed doubles in registers) is the next step.

Rust vectorizes mapfold's loops; Lee's lists are linked cells of boxed
values. What is missing (M9): unboxed machine integers and arrays,
monomorphization and memory reuse (FBIP). Known lambdas are direct calls
since v0.114 (`crates/lee-vm/src/opt.rs`: inlining of instance methods,
specialization of `map`/`filter`/`foldl` to their function argument);
`LEE_NO_OPT=1` turns it off.
