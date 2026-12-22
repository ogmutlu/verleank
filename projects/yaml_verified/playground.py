# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Interactive playground for `yaml_verified` verified FFI drop-in.

Run directly or drop into an interactive REPL with `verified` and `spec` pre-loaded:
  uv run --with numpy --with pyyaml python projects/yaml_verified/playground.py
  uv run --with numpy --with pyyaml python -i projects/yaml_verified/playground.py

Remove `# verleank:autogen` on line 1 to preserve your edits across `verleank sync`/`ffi`.
"""

from __future__ import annotations

import sys
from pathlib import Path

PROJECT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(PROJECT_DIR / "dist"))
VERLEANK_CORE_PY = Path('/home/oguz/mx/code/logicode/pyverean/core/python')
if VERLEANK_CORE_PY.is_dir() and str(VERLEANK_CORE_PY) not in sys.path:
    sys.path.insert(0, str(VERLEANK_CORE_PY))
sys.path.insert(0, str(PROJECT_DIR / "spec"))

import numpy as np
import spec  # custom ADT definitions from spec/spec.py

try:
    import yaml_verified_ffi as verified
except ModuleNotFoundError as exc:
    if exc.name == "yaml_verified_ffi":
        raise SystemExit(
            "Compiled FFI drop-in not found in `dist/`. Build it first with:\n"
            f"  verleank ffi {PROJECT_DIR}"
        ) from exc
    raise

if hasattr(verified, "use_types"):
    verified.use_types(spec)

# Off by default: report calls that violate `@requires` instead of running them.
verified.CHECK_REQUIRES = True


def main() -> None:
    print("=== yaml_verified verified FFI playground ===")
    print("Drop-in module:", verified.__file__)
    print("Targets: write_quoted\n")

    # Quick demo calls
    try:
        print("write_quoted(np.array([10, 20, 30], dtype=np.uint32), 3, 3, 3, True) ->", verified.write_quoted(np.array([10, 20, 30], dtype=np.uint32), 3, 3, 3, True))
    except ValueError as exc:
        print("write_quoted(np.array([10, 20, 30], dtype=np.uint32), 3, 3, 3, True) -> precondition rejected:", exc)

    # Saved bug-hunt counterexamples (verified drop-in passes where the SUT failed)
    print("\n--- Counterexamples from pbt/counterexamples.json ---")
    print('  [write_quoted] SUT failed (postcondition): returned [34, 32, 92, 116, 92, 10, 32, 92, 92, 10, 32, 92, 32, 32, 34]')
    print('    verified.write_quoted([32, 9, 32, 32], 0, 1, 0, False) ->', verified.write_quoted([32, 9, 32, 32], 0, 1, 0, False))

    # --- Try your own inputs below (or run with `-i` for an interactive REPL) ---


if __name__ == "__main__":
    main()
