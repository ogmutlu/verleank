# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Interactive playground for `numpy_verified` verified FFI drop-in.

Run directly or drop into an interactive REPL with `verified` pre-loaded:
  uv run --with numpy python projects/numpy_verified/playground.py
  uv run --with numpy python -i projects/numpy_verified/playground.py

Remove `# verleank:autogen` on line 1 to preserve your edits across `verleank sync`/`ffi`.
"""

from __future__ import annotations

import sys
from pathlib import Path

PROJECT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(PROJECT_DIR / "dist"))

import numpy as np

try:
    import numpy_verified_ffi as verified
except ModuleNotFoundError as exc:
    if exc.name == "numpy_verified_ffi":
        raise SystemExit(
            "Compiled FFI drop-in not found in `dist/`. Build it first with:\n"
            f"  verleank ffi {PROJECT_DIR}"
        ) from exc
    raise

# Off by default: report calls that violate `@requires` instead of running them.
verified.CHECK_REQUIRES = True


def main() -> None:
    print("=== numpy_verified verified FFI playground ===")
    print("Drop-in module:", verified.__file__)
    print("Targets: arange_i64, take_wrap\n")

    # Quick demo calls
    try:
        print("arange_i64(0, 10, 2, 16) ->", verified.arange_i64(0, 10, 2, 16))
    except ValueError as exc:
        print("arange_i64(0, 10, 2, 16) -> precondition rejected:", exc)
    try:
        print("take_wrap(np.array([10, 20, 30], dtype=np.int64), np.array([-1, 0, 5], dtype=np.int64)) ->", verified.take_wrap(np.array([10, 20, 30], dtype=np.int64), np.array([-1, 0, 5], dtype=np.int64)))
    except ValueError as exc:
        print("take_wrap(np.array([10, 20, 30], dtype=np.int64), np.array([-1, 0, 5], dtype=np.int64)) -> precondition rejected:", exc)

    # Saved bug-hunt counterexamples (verified drop-in passes where the SUT failed)
    print("\n--- Counterexamples from pbt/counterexamples.json ---")
    print('  [arange_i64] SUT failed (postcondition): returned [-9223372036854775808]')
    print('    verified.arange_i64(-9223372036854775808, 0, -9223372036854775808, 0) ->', verified.arange_i64(-9223372036854775808, 0, -9223372036854775808, 0))
    print('  [take_wrap] SUT failed (timeout): timeout after 0.15s (worker killed via SIGKILL)')
    print('    verified.take_wrap([4217799621496, 8589934591], [4217799621496]) ->', verified.take_wrap([4217799621496, 8589934591], [4217799621496]))

    # --- Try your own inputs below (or run with `-i` for an interactive REPL) ---


if __name__ == "__main__":
    main()
