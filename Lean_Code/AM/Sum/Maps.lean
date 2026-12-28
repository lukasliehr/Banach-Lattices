import Lean_Code.AM.Sum.Lattice

/-! # Uniform coordinate maps and restrictions of factorizations -/

open Filter Topology
open scoped ENNReal
noncomputable section

namespace BL.Q1.C0

variable (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
variable (Y : ℕ → Type) [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]

section CoordinateMap

variable (T : ∀ n, E n →L[ℝ] Y n) {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C)

private def linear (hT : ∀ n, ‖T n‖ ≤ C) : C0 E →ₗ[ℝ] C0 Y where
  toFun x := ⟨⟨fun n => T n (proj E n x), memℓp_infty <| by
    refine ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ((T n).le_opNorm_of_le (norm_proj_le E n x)).trans
      (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))⟩, by
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (T n).le_of_opNorm_le (hT n) (proj E n x)) ?_
    simpa only [mul_zero] using (tendsto E x).const_mul C⟩
  map_add' x y := by
    apply ext Y
    intro n
    change T n (proj E n (x + y)) = T n (proj E n x) + T n (proj E n y)
    rw [map_add, map_add]
  map_smul' c x := by
    apply ext Y
    intro n
    change T n (proj E n (c • x)) = c • T n (proj E n x)
    rw [map_smul, map_smul]

private theorem linear_bound (x : C0 E) : ‖linear E Y T hT x‖ ≤ C * ‖x‖ := by
  apply (norm_le_iff Y _ _).mpr
  intro n
  exact ((T n).le_opNorm_of_le (norm_proj_le E n x)).trans
    (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))

/-- Apply a uniformly bounded family of operators coordinatewise. -/
def along (hT : ∀ n, ‖T n‖ ≤ C) : C0 E →L[ℝ] C0 Y :=
  (linear E Y T hT).mkContinuous C (linear_bound E Y T hT)

@[simp] theorem proj_along (x : C0 E) (n : ℕ) :
    proj Y n (along E Y T hT x) = T n (proj E n x) := rfl

theorem norm_along : ‖along E Y T hT‖ ≤ C :=
  (along E Y T hT).opNorm_le_bound ((norm_nonneg _).trans (hT 0)) (linear_bound E Y T hT)

end CoordinateMap

theorem controlled (h : ∀ n, Controlled (E n) (Y n)) : Controlled (C0 E) (C0 Y) := by
  unfold Controlled at h
  choose T R hT hR he using h
  refine ⟨along E Y T hT, along Y E R hR, norm_along E Y T hT, norm_along Y E R hR, ?_⟩
  intro x
  apply ext E
  intro n
  rw [proj_along, proj_along, he]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem norm_comp_incl (n : ℕ) (T : C0 E →L[ℝ] Z) :
    ‖T.comp (incl E n)‖ ≤ ‖T‖ :=
  (T.opNorm_comp_le _).trans (mul_le_of_le_one_right T.opNorm_nonneg (norm_incl E n))

theorem norm_proj_comp (n : ℕ) (R : Z →L[ℝ] C0 E) :
    ‖(proj E n).comp R‖ ≤ ‖R‖ :=
  ((proj E n).opNorm_comp_le R).trans (mul_le_of_le_one_left R.opNorm_nonneg (norm_proj E n))

/-- Any factorization of the identity on the c₀ sum restricts to a
factorization of the identity on each block without increasing the cost. -/
theorem coordinate_factor (n : ℕ) (T : C0 E →L[ℝ] Z) (R : Z →L[ℝ] C0 E)
    (h : ∀ x, R (T x) = x) :
    ∃ (J : E n →L[ℝ] Z) (B : Z →L[ℝ] E n),
      (∀ x, B (J x) = x) ∧ ‖J‖ * ‖B‖ ≤ ‖T‖ * ‖R‖ := by
  refine ⟨T.comp (incl E n), (proj E n).comp R, ?_, ?_⟩
  · intro x
    simp only [ContinuousLinearMap.comp_apply, h, proj_incl]
  · exact mul_le_mul (norm_comp_incl E n T) (norm_proj_comp E n R)
      (norm_nonneg _) T.opNorm_nonneg

end BL.Q1.C0
