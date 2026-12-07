-- verleank:autogen (remove this line to preserve manual edits on `verleank sync`)
import SpecCore.PBT
import GeneratedSpec
import Impl
import DomainPBT

open SpecCore.PBT

local instance (num_vars : Int) (dimacs : Array (Int)) : Decidable (GeneratedSpec.solve_dimacs_pre num_vars dimacs) := by
  first | infer_instance | (unfold GeneratedSpec.solve_dimacs_pre; infer_instance)

def main : IO Unit := do
  let autoChecks : List (IO Bool) := []
  let allChecks := autoChecks ++ DomainPBT.checks
  if allChecks.isEmpty then
    IO.println "PBT Summary: 0 checks (add custom Plausible checks in `lean/DomainPBT.lean`)."
  else
    runSuite allChecks
