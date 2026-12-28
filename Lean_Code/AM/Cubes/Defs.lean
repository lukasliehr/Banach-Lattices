import Mathlib

/-! # Local cubes and simultaneous approximation by a single cube -/

noncomputable section
namespace BL.Q1

def LocalCubes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ S : Submodule ℝ E, FiniteDimensional ℝ S →
    ∃ (m : ℕ) (R : (Fin m → ℝ) →ₗ[ℝ] E) (c : ℝ), 0 < c ∧ S ≤ LinearMap.range R ∧
      ∀ x, c * ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ 2 * c * ‖x‖

def ApproxCubes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (s : Finset E) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (R : (Fin m → ℝ) →ₗ[ℝ] E),
      (∀ a, ‖a‖ ≤ ‖R a‖ ∧ ‖R a‖ ≤ Real.sqrt 2 * ‖a‖) ∧
      ∀ x ∈ s, ∃ a, ‖x - R a‖ < ε

/-- Finite disjoint families of coordinates can be numbered in any order. -/
def cubeCoordinates (ι : Type) [Fintype ι] :
    (Fin (Fintype.card ι) → ℝ) ≃ₗᵢ[ℝ] (ι → ℝ) where
  toFun x i := x (Fintype.equivFin ι i)
  invFun x i := x ((Fintype.equivFin ι).symm i)
  left_inv x := funext fun _ => by simp
  right_inv x := funext fun _ => by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x _
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa using norm_le_pi_norm (fun j => x (Fintype.equivFin ι j))
        ((Fintype.equivFin ι).symm i)

theorem approximate_of_dense_cubes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hd : Dense D)
    (h : ∀ s : Finset E, (∀ x ∈ s, x ∈ D) →
      ∃ (ι : Type) (_ : Fintype ι) (R : (ι → ℝ) →ₗ[ℝ] E),
        (∀ a, ‖a‖ ≤ ‖R a‖ ∧ ‖R a‖ ≤ Real.sqrt 2 * ‖a‖) ∧
        ∀ x ∈ s, ∃ a, R a = x) : ApproxCubes E := by
  classical
  intro s ε hε
  choose v hv hdist using fun x : E => Metric.mem_closure_iff.mp (hd x) ε hε
  obtain ⟨ι, _, R, hR, hcover⟩ := h (s.image v) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact hv y)
  let U := cubeCoordinates ι
  refine ⟨Fintype.card ι,R.comp U.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · intro a
    change ‖a‖ ≤ ‖R (U a)‖ ∧ ‖R (U a)‖ ≤ Real.sqrt 2 * ‖a‖
    simpa only [U.norm_map] using hR (U a)
  · intro x hx
    obtain ⟨a,ha⟩ := hcover _ (Finset.mem_image_of_mem v hx)
    refine ⟨U.symm a,?_⟩
    change ‖x - R (U (U.symm a))‖ < ε
    rw [U.apply_symm_apply, ha, ← dist_eq_norm]
    exact hdist x

end BL.Q1
end
