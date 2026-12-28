import Lean_Code.AM.Space.Defs

/-! # Coordinatewise operators on bounded arrays with finite rows -/

open BoundedContinuousFunction
noncomputable section

namespace BL.Q5.Rows

abbrev Array (I : Type) [TopologicalSpace I] := BoundedContinuousFunction (ℕ × I) ℝ

variable {I J : Type} [TopologicalSpace I] [TopologicalSpace J]
    [Fintype I] [Fintype J] [DiscreteTopology J]

def row (x : Array I) (n : ℕ) : I → ℝ := fun i => x (n, i)

theorem row_le (x : Array I) (n : ℕ) : ‖row x n‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => x.norm_coe_le_norm (n, i)

variable (T : (I → ℝ) →ₗ[ℝ] (J → ℝ))

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem estimate (x : Array I) (n : ℕ) (j : J) :
    ‖T (row x n) j‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖x‖ :=
  (norm_le_pi_norm _ j).trans
    ((LinearMap.toContinuousLinearMap T).le_opNorm_of_le (row_le x n))

private def mapLinear : Array I →ₗ[ℝ] Array J where
  toFun x := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => T (row x p.1) p.2) continuous_of_discreteTopology
    (‖LinearMap.toContinuousLinearMap T‖ * ‖x‖) (fun p => estimate T x p.1 p.2)
  map_add' x y := by
    apply BoundedContinuousFunction.ext
    rintro ⟨n,j⟩
    change T (row x n + row y n) j = (T (row x n) + T (row y n)) j
    rw [map_add]
  map_smul' c x := by
    apply BoundedContinuousFunction.ext
    rintro ⟨n,j⟩
    change T (c • row x n) j = (c • T (row x n)) j
    rw [map_smul]

/-- Apply the finite-dimensional map to each row. -/
def along : Array I →L[ℝ] Array J :=
  (mapLinear T).mkContinuous ‖LinearMap.toContinuousLinearMap T‖ fun x =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => estimate T x p.1 p.2

@[simp] theorem along_apply (x : Array I) (n : ℕ) (j : J) :
    along T x (n,j) = T (row x n) j := rfl

@[simp] theorem row_along (x : Array I) (n : ℕ) :
    row (along T x) n = T (row x n) := rfl

theorem norm_along_le : ‖along T‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ := by
  apply (along T).opNorm_le_bound (norm_nonneg (LinearMap.toContinuousLinearMap T))
  intro x
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => estimate T x p.1 p.2

theorem finite_along (x : Array I) (hx : (Function.support ⇑x).Finite) :
    (Function.support ⇑(along T x)).Finite := by
  apply ((hx.image Prod.fst).prod (Set.finite_univ (α := J))).subset
  rintro ⟨n,j⟩ h
  refine ⟨?_, Set.mem_univ _⟩
  by_contra hn
  have he : row x n = 0 := by
    funext i
    exact by_contra fun hne => hn ⟨(n,i), hne, rfl⟩
  exact h (by rw [along_apply, he, map_zero]; rfl)

theorem inverse_along [DiscreteTopology I] (R : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (h : ∀ v, R (T v) = v) (x : Array I) : along R (along T x) = x := by
  apply BoundedContinuousFunction.ext
  rintro ⟨n,i⟩
  rw [along_apply, row_along, h]
  rfl

end BL.Q5.Rows
