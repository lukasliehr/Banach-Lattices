import Lean_Code.Free.Localize.Moduli
import Lean_Code.Free.Evaluation

/-! # Countable supports on the moduli of free generators -/

namespace BL.F8
open BL.F1
universe u

/-- A bounded functional on a WLD free Banach lattice is nonzero on at
most countably many generator moduli from any witnessing set of the input. -/
theorem countableModuli {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : Set E} (hG : Witness G) (hD : WLD (Free.{u,u} E)) (f : Free.{u,u} E →L[ℝ] ℝ) :
    {x : E | x ∈ G ∧ f |delta E x| ≠ 0}.Countable :=
  countableModuli_of_separates hG hD (fun z hz => evalAt_separates z hz) f

end BL.F8
