#!/usr/bin/env bash
set -euo pipefail

TOOLS="${1:-$PWD/.tools/comparator}"
GO_VERSION="${GO_VERSION:-go1.26.4}"

mkdir -p "$TOOLS/bin" "$TOOLS/src" "$TOOLS/downloads"

if command -v go >/dev/null 2>&1; then
  GO_BIN="$(command -v go)"
else
  arch="$(uname -m)"
  case "$arch" in
    x86_64|amd64) go_arch="amd64" ;;
    aarch64|arm64) go_arch="arm64" ;;
    *) echo "Unsupported architecture for Go bootstrap: $arch" >&2; exit 1 ;;
  esac
  GO_TARBALL="$TOOLS/downloads/${GO_VERSION}.linux-${go_arch}.tar.gz"
  if [ ! -x "$TOOLS/go/bin/go" ]; then
    curl -fL "https://go.dev/dl/${GO_VERSION}.linux-${go_arch}.tar.gz" -o "$GO_TARBALL"
    rm -rf "$TOOLS/go"
    tar -C "$TOOLS" -xzf "$GO_TARBALL"
  fi
  GO_BIN="$TOOLS/go/bin/go"
fi

export GOBIN="$TOOLS/bin"
"$GO_BIN" install github.com/zouuup/landrun/cmd/landrun@v0.1.15

if [ ! -d "$TOOLS/src/lean4export/.git" ]; then
  git clone https://github.com/leanprover/lean4export.git "$TOOLS/src/lean4export"
fi
cd "$TOOLS/src/lean4export"
git fetch --tags --quiet
git checkout v4.30.0-rc2
lake build lean4export
ln -sf "$PWD/.lake/build/bin/lean4export" "$TOOLS/bin/lean4export"

if [ ! -d "$TOOLS/src/comparator/.git" ]; then
  git clone https://github.com/leanprover/comparator.git "$TOOLS/src/comparator"
fi
cd "$TOOLS/src/comparator"
git fetch --tags --quiet
git checkout v4.30.0-rc2
lake build comparator
ln -sf "$PWD/.lake/build/bin/comparator" "$TOOLS/bin/comparator"

cat <<EOF
Comparator tools installed under:
  $TOOLS/bin

Use:
  export PATH="$TOOLS/bin:\$PATH"
EOF
