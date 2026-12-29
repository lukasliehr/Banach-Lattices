import Lean_Code.CM.Base.Realize
import Lean_Code.CM.Base.Lower
import Lean_Code.CM.Dense

/-! # A nonuniform Calderón couple with an order dense ideal

The two witnesses for each prescribed lower bound have equal K-functionals.
No positivity restriction is placed on either of the realizing operators.
-/

namespace BL.CM
open Base

/-- A single nested couple realizes every dominated pair, yet realizing
operators on the test pairs have arbitrarily large endpoint cost. -/
theorem main : BL.Targets.cm :=
  enlarge space inc (El.isAM _) injective contractive inc_abs ideal
    (fun _ _ => rfl) all_pos range_of_bound proper calderon lower

end BL.CM
