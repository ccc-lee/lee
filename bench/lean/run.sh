#!/bin/sh
# Builds and times every benchmark in Lee (native) and in Lean 4 (native,
# lean -c + leanc). LEAN_BIN: the toolchain's bin directory.
set -e
cd "$(dirname "$0")/../.."
L=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.37.0/bin}
out=${TMPDIR:-/tmp}/lee-bench-lean
mkdir -p "$out"
for f in bench/*.lee; do
  b=$(basename "$f" .lee)
  target/debug/lee build -o "$out/lee_$b" "$f" > /dev/null
  "$L/lean" -c "$out/$b.c" "bench/lean/$b.lean"
  "$L/leanc" -O3 -o "$out/lean_$b" "$out/$b.c"
  for v in lee lean; do
    printf '%-10s %-5s ' "$b" "$v"
    /usr/bin/time -p "$out/${v}_$b" 2>&1 | tr '\n' ' '
    echo
  done
done
