#!/bin/sh
# Run a command (default: the full test suite) with a memory cap.
#
#   scripts/test-guarded.sh                 # clippy + cargo test --no-fail-fast
#   scripts/test-guarded.sh cargo test -p lee-elab
#
# macOS ignores `ulimit -v`, so a watchdog sums the resident memory of the
# command's whole process tree every 2 s and kills the tree when it passes
# LEE_MEM_MB (default 3072). Parallelism is capped too: LEE_JOBS rustc jobs
# (default 2), LEE_TEST_THREADS test threads (default 2), and LEE_TEST_JOBS
# `lee` processes per test that runs files in parallel (default 2; the
# golden tests otherwise start one per core).
# Exit status: the command's, or 137 when the watchdog killed it.

LIMIT_MB=${LEE_MEM_MB:-3072}
JOBS=${LEE_JOBS:-2}
THREADS=${LEE_TEST_THREADS:-2}

export CARGO_BUILD_JOBS=$JOBS
export RUST_TEST_THREADS=$THREADS
export LEE_TEST_JOBS=${LEE_TEST_JOBS:-2}
export CARGO_INCREMENTAL=0

if [ $# -eq 0 ]; then
  set -- sh -c 'cargo clippy -q --all-targets -- -D warnings 2>&1 | head -30; cargo test --no-fail-fast 2>&1'
fi

"$@" &
PID=$!

# Sum of RSS (KB) over PID and all its descendants.
tree_rss() {
  ps -axo pid=,ppid=,rss= | awk -v root="$1" '
    { ppid[$1] = $2; rss[$1] = $3 }
    END {
      total = 0
      for (p in rss) {
        q = p
        while (q != "" && q != 0 && q != 1) {
          if (q == root) { total += rss[p]; break }
          q = ppid[q]
        }
      }
      print total
    }'
}

kill_tree() {
  for c in $(pgrep -P "$1"); do kill_tree "$c"; done
  kill -9 "$1" 2>/dev/null
}

PEAK=0
while kill -0 $PID 2>/dev/null; do
  KB=$(tree_rss $PID)
  [ "$KB" -gt "$PEAK" ] && PEAK=$KB
  if [ "$KB" -gt $((LIMIT_MB * 1024)) ]; then
    echo "test-guarded: $((KB / 1024)) MB > ${LIMIT_MB} MB, killing the run" >&2
    kill_tree $PID
    wait $PID 2>/dev/null
    echo "EXIT 137 (memory cap)"
    exit 137
  fi
  sleep 2
done
wait $PID
RC=$?
echo "test-guarded: peak $((PEAK / 1024)) MB (cap ${LIMIT_MB} MB)"
echo "EXIT $RC"
exit $RC
