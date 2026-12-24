#!/bin/sh
# Installs the `lee` command from the latest GitHub release:
#   curl -fsSL https://raw.githubusercontent.com/ccc2027/lee/main/install.sh | sh
# LEE_VERSION=vX.Y.Z picks a release; LEE_INSTALL_DIR the directory
# (default ~/.lee/bin). Needs curl and tar.
set -eu
repo="ccc2027/lee"
dir="${LEE_INSTALL_DIR:-$HOME/.lee/bin}"

case "$(uname -s)" in
  Darwin) os=apple-darwin ;;
  Linux) os=unknown-linux-gnu ;;
  *) echo "lee: no prebuilt executable for $(uname -s); use: cargo install lee" >&2; exit 1 ;;
esac
case "$(uname -m)" in
  arm64|aarch64) arch=aarch64 ;;
  x86_64|amd64) arch=x86_64 ;;
  *) echo "lee: no prebuilt executable for $(uname -m); use: cargo install lee" >&2; exit 1 ;;
esac
target="$arch-$os"

version="${LEE_VERSION:-}"
if [ -z "$version" ]; then
  version=$(curl -fsSL "https://api.github.com/repos/$repo/releases/latest" \
    | sed -n 's/.*"tag_name": *"\([^"]*\)".*/\1/p' | head -n 1)
fi
if [ -z "$version" ]; then
  echo "lee: cannot find the latest release; use: cargo install lee" >&2
  exit 1
fi

name="lee-$version-$target"
url="https://github.com/$repo/releases/download/$version/$name.tar.gz"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "downloading $url"
curl -fsSL "$url" -o "$tmp/lee.tar.gz"
tar xzf "$tmp/lee.tar.gz" -C "$tmp"
mkdir -p "$dir"
mv "$tmp/$name/lee" "$dir/lee"
chmod +x "$dir/lee"
echo "installed lee $version in $dir/lee"
case ":$PATH:" in
  *":$dir:"*) ;;
  *) echo "add it to PATH, e.g. in ~/.zshrc or ~/.bashrc:  export PATH=\"$dir:\$PATH\"" ;;
esac
