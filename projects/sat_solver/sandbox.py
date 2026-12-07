# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Interactive Python sandbox for `sat_solver` (`verleank`).

Run directly or drop into an interactive REPL with everything pre-loaded:
  uv run python <project>/sandbox.py
  uv run python -i <project>/sandbox.py

Remove the `# verleank:autogen` header on line 1 to preserve your edits on `verleank sync`.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

PROJECT_DIR = Path(__file__).resolve().parent
VERLEANK_CORE_PY_DIR = Path('/home/oguz/mx/code/logicode/pyverean/core/python')
VERLEANK_CLI_DIR = Path('/home/oguz/mx/code/logicode/pyverean/cli')
for _p in (VERLEANK_CORE_PY_DIR, VERLEANK_CLI_DIR):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))


def _load_optional(path: Path, mod_name: str) -> ModuleType | None:
    if not path.exists():
        return None
    spec = importlib.util.spec_from_file_location(mod_name, path)
    if spec is None or spec.loader is None:
        return None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


spec_mod = _load_optional(PROJECT_DIR / 'spec' / 'spec.py', '_verleank_sandbox_spec_sat_solver')
ffi_mod = _load_optional(PROJECT_DIR / 'dist' / 'sat_solver_ffi.py', '_verleank_sandbox_ffi_sat_solver')
if spec_mod is not None and ffi_mod is not None and hasattr(ffi_mod, 'use_types'):
    ffi_mod.use_types(spec_mod)

brute_force_sat = getattr(spec_mod, 'brute_force_sat', None) if spec_mod is not None else None
brute_force_dimacs = getattr(spec_mod, 'brute_force_dimacs', None) if spec_mod is not None else None
ffi_solve_sat = getattr(ffi_mod, 'solve_sat', None) if ffi_mod is not None else None
ffi_solve_dimacs = getattr(ffi_mod, 'solve_dimacs', None) if ffi_mod is not None else None


def main() -> None:
    print('=== verleank Sandbox: sat_solver ===')
    print('  spec_mod (Python spec/oracle):', 'loaded' if spec_mod is not None else 'not present')
    print('  ffi_mod  (compiled Lean .so) :', 'loaded' if ffi_mod is not None else 'not built yet (run `verleank ffi`)')
    print('  Python callables             :', 'brute_force_sat', 'brute_force_dimacs')
    print('  Native FFI callables         :', 'ffi_solve_sat', 'ffi_solve_dimacs')

    # Example (Python): print(brute_force_sat(<cnf>))
    # Example (FFI):    print(ffi_solve_sat(<cnf>))
    if brute_force_dimacs is not None:
        print('  [python] brute_force_dimacs(3, [1, 2, 3]) =', brute_force_dimacs(3, [1, 2, 3]))
    if ffi_solve_dimacs is not None:
        print('  [ffi]    ffi_solve_dimacs(3, [1, 2, 3]) =', ffi_solve_dimacs(3, [1, 2, 3]))


if __name__ == '__main__':
    main()
