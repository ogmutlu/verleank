# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Interactive playground for `sat_solver`.

Run directly or drop into an interactive REPL with `verified` and `spec` pre-loaded:
  uv run python projects/sat_solver/playground.py
  uv run python -i projects/sat_solver/playground.py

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

import spec  # Python spec/oracles and custom ADT definitions from spec/spec.py

try:
    import sat_solver_ffi as verified
except ModuleNotFoundError as exc:
    if exc.name != "sat_solver_ffi":
        raise
    verified = None

if verified is not None and hasattr(verified, "use_types"):
    verified.use_types(spec)

# Off by default: report calls that violate `@requires` instead of running them.
if verified is not None:
    verified.CHECK_REQUIRES = True


def main() -> None:
    print("=== sat_solver playground ===")
    print("Python spec:     ", spec.__file__)
    print("Python callables: brute_force_sat, brute_force_dimacs")
    if verified is not None:
        print("Verified FFI:    ", verified.__file__)
        print("FFI targets:      solve_sat, solve_dimacs\n")
    else:
        print(f"Verified FFI:     not built yet (run `verleank ffi {PROJECT_DIR}`)\n")

    # Quick demo calls
    # Example (Python; construct custom ADT from `spec`): spec.brute_force_sat(<cnf: CNF>)
    # Example (verified FFI; construct custom ADT from `spec`): verified.solve_sat(<cnf: CNF>)
    print("[python] spec.brute_force_dimacs(2, [1, 2, 0, -1, 2, 0]) ->", spec.brute_force_dimacs(2, [1, 2, 0, -1, 2, 0]))
    if verified is not None:
        try:
            print("[ffi]    solve_dimacs(2, [1, 2, 0, -1, 2, 0]) ->", verified.solve_dimacs(2, [1, 2, 0, -1, 2, 0]))
        except ValueError as exc:
            print("[ffi]    solve_dimacs(2, [1, 2, 0, -1, 2, 0]) -> precondition rejected:", exc)

    # --- Try your own inputs below (or run with `-i` for an interactive REPL) ---


if __name__ == "__main__":
    main()
