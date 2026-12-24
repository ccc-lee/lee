# Benchmarks

Each program has a Lee version (`*.lee`) and a straightforward Rust version
(`rust/*.rs`). Both print the same result.

```sh
bench/run.sh
```

## Results

Apple M-series, `leec build` (cc -O2) against `rustc -O`, user time in seconds,
2026-12-24 (v0.114, with the IR optimizer; before it in parentheses):

| Program | Lee | Rust | Ratio |
|---|---|---|---|
| bintree: build and sum ten trees of depth 20 | 0.24 (0.25) | 0.56 | 0.4× |
| json: parse 2.5 MB of JSON and sum it | 0.28 (0.32) | 0.05 | 6× |
| quicksort: functional quicksort of 300 000 numbers | 0.38 (0.52) | 0.08 | 5× |
| mapfold: map, filter, fold over a million numbers, ten times | 0.38 (0.54) | 0.02 | 19× |

Rust vectorizes mapfold's loops; Lee's lists are linked cells of boxed
values. What is missing (M9): unboxed machine integers and arrays,
monomorphization and memory reuse (FBIP). Known lambdas are direct calls
since v0.114 (`crates/lee-vm/src/opt.rs`: inlining of instance methods,
specialization of `map`/`filter`/`foldl` to their function argument);
`LEE_NO_OPT=1` turns it off.
