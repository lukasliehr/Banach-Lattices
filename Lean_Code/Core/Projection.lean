import Lean_Code.Core.Order

/-! # Contractive retractions and isometric copies of projection ranges -/

namespace BL

variable (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A linear isometry onto the range of an idempotent contraction. -/
def IsContractiveRange : Prop :=
  ∃ (J : E →ₗᵢ[ℝ] Y) (P : Y →L[ℝ] Y), ‖P‖ ≤ 1 ∧ (∀ y, P (P y) = P y) ∧
    Set.range P = Set.range J

theorem contractive_range_iff :
    IsContractiveRange E Y ↔
      ∃ (J : E →L[ℝ] Y) (R : Y →L[ℝ] E), ‖J‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧ ∀ x, R (J x) = x := by
  constructor
  · rintro ⟨J, P, hp, hid, he⟩
    have hex (y : Y) : ∃ x, J x = P y := by
      change P y ∈ Set.range J
      rw [← he]
      exact Set.mem_range_self y
    choose r hr using hex
    let L : Y →ₗ[ℝ] E := {
      toFun := r
      map_add' := fun x y => J.injective (by rw [hr, map_add, map_add, hr, hr])
      map_smul' := fun a x => J.injective (by rw [hr, map_smul, map_smul, hr]; rfl) }
    have bound (y : Y) : ‖L y‖ ≤ 1 * ‖y‖ := by
      change ‖r y‖ ≤ _
      rw [← J.norm_map, hr]
      exact P.le_of_opNorm_le hp y
    refine ⟨J.toContinuousLinearMap, L.mkContinuous 1 bound, ?_,
      LinearMap.mkContinuous_norm_le L zero_le_one bound, fun x => ?_⟩
    · exact J.toContinuousLinearMap.opNorm_le_bound zero_le_one
        fun x => by simp
    · change r (J x) = x
      apply J.injective
      rw [hr]
      obtain ⟨y, hy⟩ : ∃ y, P y = J x := by
        change J x ∈ Set.range P
        rw [he]
        exact Set.mem_range_self x
      rw [← hy, hid]
  · rintro ⟨J, R, hJ, hR, hid⟩
    have hj (x : E) : ‖J x‖ = ‖x‖ := by
      have u := J.le_of_opNorm_le hJ x
      have l := R.le_of_opNorm_le hR (J x)
      rw [hid] at l
      exact le_antisymm (by simpa using u) (by simpa using l)
    refine ⟨⟨J.toLinearMap, hj⟩, J.comp R, (J.opNorm_comp_le R).trans ?_,
      fun y => ?_, ?_⟩
    · exact (mul_le_of_le_one_left (norm_nonneg _) hJ).trans hR
    · simp only [ContinuousLinearMap.comp_apply, hid]
    · ext y
      change (∃ z, J (R z) = y) ↔ ∃ x, J x = y
      constructor
      · rintro ⟨z,rfl⟩
        exact ⟨_,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨J x, by rw [hid]⟩

end BL

