# Benchmarks

Each program has a Rue version (`*.rue`) and a straightforward Rust version
(`rust/*.rs`). Both print the same result.

```sh
bench/run.sh
```

## Results

Apple M-series, `ruec build` (cc -O2) against `rustc -O`, user time in seconds,
2026-12-23:

| Program | Rue | Rust | Ratio |
|---|---|---|---|
| bintree: build and sum ten trees of depth 20 | 0.25 | 0.52 | 0.5× |
| json: parse 2.5 MB of JSON and sum it | 0.32 | 0.05 | 6× |
| quicksort: functional quicksort of 300 000 numbers | 0.52 | 0.07 | 7× |
| mapfold: map, filter, fold over a million numbers, ten times | 0.54 | 0.02 | 27× |

Rust vectorizes mapfold's loops; Rue's lists are linked cells of boxed
values. What is missing (M9): unboxed machine integers and arrays,
monomorphization, direct calls instead of closures for known lambdas, and
memory reuse (FBIP).
