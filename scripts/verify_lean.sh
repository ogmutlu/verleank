#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"

if grep -rnE '^\s*import\s+PyCompat\b' "$ROOT/lean/SpecCore" "$ROOT/lean/SpecCore.lean" 2>/dev/null; then
  echo "ERROR: SpecCore must never import PyCompat." >&2
  exit 1
fi

cd "$ROOT/lean"
lake build
lake check
lake test
