import Lean_Code.Free.Universal.Small
import Lean_Code.Attainment.Defs

/-!
# The free Banach lattice and almost contractive complementation

The construction uses all Banach lattice targets in the indicated
universe. It gives the infimum in R7 by extending each of the
approximately isometric isomorphisms separately.
-/

namespace BL.R7

open BL.F1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norms of all bounded linear left inverses of the canonical map. -/
def leftInverseNorms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set ℝ :=
  {c | ∃ B : Free.{0,0} E →L[ℝ] E, (∀ x, B (delta E x) = x) ∧ ‖B‖ = c}

theorem leftInverseNorms_approx (h : Almost E) (ε : ℝ) (hε : 0 < ε) :
    ∃ c ∈ leftInverseNorms E, c ≤ 1 + ε := by
  obtain ⟨Y, _, _, _, _, _, _, _, T, hT⟩ := h ε hε
  let B := T.symm.toContinuousLinearMap.comp (extend T.toContinuousLinearMap)
  refine ⟨‖B‖, ⟨B, ?_, rfl⟩, ?_⟩
  · intro x
    simp [B]
  · apply (T.symm.toContinuousLinearMap.opNorm_comp_le (extend T.toContinuousLinearMap)).trans
    rw [norm_extend, mul_comm]
    exact hT

theorem leftInverseNorms_lower [Nontrivial E] {c : ℝ} (hc : c ∈ leftInverseNorms E) :
    1 ≤ c := by
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have he := B.le_opNorm (delta E x)
  rw [hB, LinearIsometry.norm_map] at he
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hx)).mp he

/-- A norm-one left inverse would give the forbidden pair of contractions
through the free lattice itself. -/
theorem free_nonattainment [Nontrivial E] (h₁ : Almost E) (h₂ : NoRetraction.{1} E) :
    sInf (leftInverseNorms E) = 1 ∧ 1 ∉ leftInverseNorms E := by
  obtain ⟨c, hc, _⟩ := leftInverseNorms_approx h₁ 1 zero_lt_one
  have hlo : ∀ b ∈ leftInverseNorms E, 1 ≤ b := fun _ h => leftInverseNorms_lower h
  refine ⟨le_antisymm ?_ (le_csInf ⟨c, hc⟩ hlo), ?_⟩
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨b, hb, hbe⟩ := leftInverseNorms_approx h₁ ε hε
    exact (csInf_le ⟨1, hlo⟩ hb).trans hbe
  · rintro ⟨B, hB, hnorm⟩
    exact h₂ (Free.{0,0} E) (delta E).toContinuousLinearMap B
      (delta E).norm_toContinuousLinearMap_le hnorm.le hB

end BL.R7
