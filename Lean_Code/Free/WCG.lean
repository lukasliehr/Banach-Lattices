import Mathlib

/-! # Weakly compact generation -/

namespace BL.F1

/-- A real normed space is weakly compactly generated when a weakly
compact subset has norm-dense real linear span. -/
def WCG (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ K : Set E, IsCompact (toWeakSpace ℝ E '' K) ∧ Dense ((Submodule.span ℝ K) : Set E)

end BL.F1
