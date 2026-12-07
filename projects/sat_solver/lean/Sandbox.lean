-- verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
import GeneratedSpec
import Impl

/-!
Interactive Lean 4 sandbox for `sat_solver`.
Open in VS Code (Lean InfoView) or run from the project directory:
  cd lean && lake env lean Sandbox.lean
Remove the `-- verleank:autogen` header on line 1 to preserve your edits on `verleank sync`.
Note: `Sandbox.lean` is excluded from `verleank audit` so you can freely experiment with `#eval`.
-/

open GeneratedTypes
open GeneratedSpec

-- Target `solve_sat` (cnf : CNF) -> SatResult
-- #eval Impl.solve_sat <cnf>

-- Target `solve_dimacs` (num_vars : Int, dimacs : Array (Int)) -> Array (Int)
#eval Impl.solve_dimacs 3 #[1, 2, 3]
