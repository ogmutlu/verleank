# verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
"""Interactive playground for `yaml_dump_verified` verified FFI drop-in.

Run directly or drop into an interactive REPL with `verified` and `spec` pre-loaded:
  uv run python projects/yaml_dump_verified/playground.py
  uv run python -i projects/yaml_dump_verified/playground.py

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

import spec  # custom ADT definitions from spec/spec.py

try:
    import yaml_dump_verified_ffi as verified
except ModuleNotFoundError as exc:
    if exc.name == "yaml_dump_verified_ffi":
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
    print("=== yaml_dump_verified verified FFI playground ===")
    print("Drop-in module:", verified.__file__)
    print("Targets: dump\n")

    # Quick demo calls
    # Example (construct custom ADT from `spec`): verified.dump(<value: Value>)

    # --- Try your own inputs below (or run with `-i` for an interactive REPL) ---


if __name__ == "__main__":
    main()
