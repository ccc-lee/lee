#!/bin/sh
# Builds and times every benchmark in Lee and in Rust.
set -e
cd "$(dirname "$0")/.."
out=${TMPDIR:-/tmp}/lee-bench
mkdir -p "$out"
cargo build -q
for f in bench/*.lee; do
  b=$(basename "$f" .lee)
  target/debug/leec build -o "$out/lee_$b" "$f" > /dev/null
  rustc -O -o "$out/rust_$b" "bench/rust/$b.rs"
  for v in lee rust; do
    printf '%-10s %-5s ' "$b" "$v"
    /usr/bin/time -p "$out/${v}_$b" 2>&1 | tr '\n' ' '
    echo
  done
done
