#!/bin/sh
# Removes stale build output from target/ (run by release-mac.sh).
#
# Cargo keeps one directory per crate version and build setting under
# target/*/build/<crate>/<hash>/ and target/*/incremental/, and never
# deletes old ones: every release bumps the version, so each release leaves
# a full copy behind (22 GB after thirty releases). This removes those whose
# files were all last written more than HOURS hours ago (default 12). A
# directory still in use but untouched that long is only rebuilt.
#
# Usage: scripts/clean-target.sh [--dry-run]   (HOURS=n to change the age)
set -eu
cd "$(dirname "$0")/.."
hours=${HOURS:-12}
dry=0
[ "${1:-}" = "--dry-run" ] && dry=1
[ -d target ] || exit 0

before=$(du -sk target | cut -f1)
n=0
for d in target/*/build/*/* target/*/*/build/*/* \
         target/*/incremental/* target/*/*/incremental/*; do
  [ -d "$d" ] || continue
  # Kept if any file in it is newer than the cutoff.
  if [ -z "$(find "$d" -type f -mmin -"$((hours * 60))" -print -quit)" ]; then
    n=$((n + 1))
    if [ $dry = 1 ]; then echo "would remove $d"; else rm -rf "$d"; fi
  fi
done
# The backend's leftover temporary C files.
for f in target/lee-back.*.c; do
  [ -f "$f" ] || continue
  if [ $dry = 1 ]; then echo "would remove $f"; else rm -f "$f"; fi
done
after=$(du -sk target | cut -f1)
if [ $dry = 1 ]; then
  echo "clean-target: $n stale directories older than $hours hours (dry run)"
else
  echo "clean-target: removed $n stale directories, freed $(( (before - after) / 1024 )) MB"
fi
