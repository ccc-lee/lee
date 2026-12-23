#!/bin/sh
# Builds and times every benchmark in Rue and in Rust.
set -e
cd "$(dirname "$0")/.."
out=${TMPDIR:-/tmp}/rue-bench
mkdir -p "$out"
cargo build -q
for f in bench/*.rue; do
  b=$(basename "$f" .rue)
  target/debug/ruec build -o "$out/rue_$b" "$f" > /dev/null
  rustc -O -o "$out/rust_$b" "bench/rust/$b.rs"
  for v in rue rust; do
    printf '%-10s %-5s ' "$b" "$v"
    /usr/bin/time -p "$out/${v}_$b" 2>&1 | tr '\n' ' '
    echo
  done
done
