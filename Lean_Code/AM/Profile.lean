import Lean_Code.AM.Profile.Maps
import Lean_Code.AM.Factor

/-! # The uniform Banach lattice factorization of the pattern spaces -/

namespace BL.Q1

/-- For every system of almost disjoint patterns, the identity on the
associated sequence space factors through a real Banach lattice with
first norm at most √2 and second norm at most one. -/
theorem factorSpace {N : ℕ} (hN : 0 < N) (P : Patterns N) : Factors (X P) := by
  obtain ⟨F, _, _, _, _, _, _, _, J, B, H, he, hj, hb, ha, hf, hr⟩ := factor N hN
  let D : Profile.Data N F := ⟨J, B, H, he, hj, hb, ha, hf, hr⟩
  exact Profile.factors P D

end BL.Q1
