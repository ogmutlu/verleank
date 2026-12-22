import SpecCore.PBT
import GeneratedSpec
-- Add `import Impl` once `Impl.lean` is ready.

/-!
Domain-specific Lean `Plausible` PBT checks (AGENT / USER-OWNED).
Never overwritten by `verleank sync`. Add custom ADT generators, `checkPropIO`, and
`expectFailsIO` mutant checks to `DomainPBT.checks`; `lean/PBT.lean` runs them
automatically alongside auto-generated checks during `verleank pbt --lean` and `audit`.
-/

namespace DomainPBT

open SpecCore.PBT

def checks : List (IO Bool) := []

end DomainPBT
