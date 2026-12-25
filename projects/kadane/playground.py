# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Interactive playground for `kadane` verified FFI drop-in.

Run directly or drop into an interactive REPL with `verified` pre-loaded:
  uv run --with numpy python projects/kadane/playground.py
  uv run --with numpy python -i projects/kadane/playground.py

Remove `# verleank:autogen` on line 1 to preserve your edits across `verleank sync`/`ffi`.
"""

from __future__ import annotations

import sys
from pathlib import Path

PROJECT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(PROJECT_DIR / "dist"))

import numpy as np

try:
    import kadane_ffi as verified
except ModuleNotFoundError as exc:
    if exc.name == "kadane_ffi":
        raise SystemExit(
            "Compiled FFI drop-in not found in `dist/`. Build it first with:\n"
            f"  verleank ffi {PROJECT_DIR}"
        ) from exc
    raise

# Off by default: report calls that violate `@requires` instead of running them.
verified.CHECK_REQUIRES = True


def main() -> None:
    print("=== kadane verified FFI playground ===")
    print("Drop-in module:", verified.__file__)
    print("Targets: max_subarray\n")

    # Quick demo calls
    try:
        print("max_subarray(np.array([10, 20, 30], dtype=np.int64)) ->", verified.max_subarray(np.array([10, 20, 30], dtype=np.int64)))
    except ValueError as exc:
        print("max_subarray(np.array([10, 20, 30], dtype=np.int64)) -> precondition rejected:", exc)

    # --- Try your own inputs below (or run with `-i` for an interactive REPL) ---


if __name__ == "__main__":
    main()
