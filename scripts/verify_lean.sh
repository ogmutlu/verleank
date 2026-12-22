#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"

echo "=== [1/2] Verifying core/lean (TCB: SpecCore, FFI, TranspilerCore, TranspilerProof, ContractProof) ==="
(
  cd "$ROOT/core/lean"
  lake build
  lake check
  lake test
)

echo "=== [2/2] Verifying examples/lean (Benchmarks & GeneratedSpecs) ==="
(
  cd "$ROOT/examples/lean"
  lake build
  lake test
)

# Stage a self-contained copy of `examples/lean` with local `.lake/packages/verleank`
# so `bwrap`-sandboxed `lake check` can resolve path dependencies inside the sandbox.
STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verleank_examples_check.XXXXXX")"
trap 'rm -rf "$STAGE_DIR"' EXIT

cp "$ROOT/examples/lean/lean-toolchain" "$STAGE_DIR/"
cp "$ROOT/examples/lean/Benchmarks.lean" "$ROOT/examples/lean/GeneratedSpecs.lean" "$STAGE_DIR/"
cp -a "$ROOT/examples/lean/Benchmarks" "$ROOT/examples/lean/GeneratedSpecs" "$STAGE_DIR/"

mkdir -p "$STAGE_DIR/.lake/packages/verleank/SpecCore" "$STAGE_DIR/.lake/packages/verleank/FFI"
cp "$ROOT/core/lean/lean-toolchain" "$STAGE_DIR/.lake/packages/verleank/"
cp "$ROOT/core/lean/SpecCore.lean" "$STAGE_DIR/.lake/packages/verleank/"
printf 'import FFI.Codec\n' > "$STAGE_DIR/.lake/packages/verleank/FFI.lean"
for f in "$ROOT/core/lean/SpecCore"/*.lean; do
  [ "$(basename "$f")" = "PBT.lean" ] && continue
  cp "$f" "$STAGE_DIR/.lake/packages/verleank/SpecCore/"
done
cp "$ROOT/core/lean/FFI/Codec.lean" "$STAGE_DIR/.lake/packages/verleank/FFI/"
cat > "$STAGE_DIR/.lake/packages/verleank/lakefile.toml" <<'EOF'
name = "verleank"
version = "0.1.0"
defaultTargets = ["SpecCore", "FFI"]

[[lean_lib]]
name = "SpecCore"

[[lean_lib]]
name = "FFI"
EOF

cat > "$STAGE_DIR/lakefile.toml" <<'EOF'
name = "verleank_examples"
version = "0.1.0"
defaultTargets = ["GeneratedSpecs", "Benchmarks"]

[[require]]
name = "verleank"
path = ".lake/packages/verleank"

[[lean_lib]]
name = "GeneratedSpecs"

[[lean_lib]]
name = "Benchmarks"
EOF

(
  cd "$STAGE_DIR"
  lake build
  lake check
)
