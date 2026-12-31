#!/bin/sh
# Builds lee for macOS on this Mac and attaches it to the GitHub release of
# a tag (GitHub's hosted macOS runners are not available to this
# repository; release.yml builds Linux). Usage: scripts/release-mac.sh vX.Y
# Builds every macOS target that rustup has installed.
set -eu
tag="$1"
cd "$(dirname "$0")/.."
# The release may not exist yet (release.yml creates it too).
gh release view "$tag" >/dev/null 2>&1 || gh release create "$tag" --title "$tag" \
  --notes "See doc/roadmap.md for what changed. Install with: curl -fsSL https://raw.githubusercontent.com/ccc-lee/lee/main/install.sh | sh" || true
for target in aarch64-apple-darwin x86_64-apple-darwin; do
  rustup target list --installed | grep -qx "$target" || { echo "skip $target (not installed)"; continue; }
  cargo build --release -p lee --target "$target"
  name="lee-$tag-$target"
  tmp=$(mktemp -d)
  mkdir "$tmp/$name"
  cp "target/$target/release/lee" README.md README.tw.md LICENSE "$tmp/$name/"
  tar czf "$tmp/$name.tar.gz" -C "$tmp" "$name"
  gh release upload "$tag" "$tmp/$name.tar.gz" --clobber
  rm -rf "$tmp"
  echo "uploaded $name.tar.gz"
done

# The sister projects use the `lee` on PATH: install the release locally.
cargo install -q --path crates/lee --locked && echo "installed $(~/.cargo/bin/lee --version)"
# Build the native backend (and the cached runtime) now, not on the first
# `lee build` (about 15 s once per version).
warm=$(mktemp -d)
printf 'def main : IO Unit := IO.println "ok"\n' > "$warm/w.lee"
~/.cargo/bin/lee build "$warm/w.lee" -o "$warm/w" >/dev/null && echo "native backend ready"
rm -rf "$warm"

# Cargo never deletes old build output; each release leaves a full copy.
scripts/clean-target.sh
