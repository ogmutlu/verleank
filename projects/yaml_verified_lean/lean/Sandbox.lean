-- verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
import GeneratedSpec
import Impl

/-!
Interactive Lean 4 sandbox for `yaml_verified_lean`.
Open in VS Code (Lean InfoView) or run from the project directory:
  cd lean && lake env lean Sandbox.lean
Remove the `-- verleank:autogen` header on line 1 to preserve your edits on `verleank sync`.
Note: `Sandbox.lean` is excluded from `verleank audit` so you can freely experiment with `#eval`.
-/

open GeneratedTypes
open GeneratedSpec

-- Target `write_quoted` (text : Array (Int), column : Int, indent : Int, width : Int, allow_unicode : Bool) -> Array (Int)
#eval Impl.write_quoted #[1, 2, 3] 3 3 3 true
