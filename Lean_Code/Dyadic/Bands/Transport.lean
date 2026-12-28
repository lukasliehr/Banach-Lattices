import Lean_Code.Dyadic.Bands.Defs

/-! # Conjugation of operators between two Banach spaces -/

open Filter Topology
noncomputable section

namespace BL.Q3

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pull an operator back to the original space. -/
def transport (U : X ≃L[ℝ] Y) := U.symm.conjContinuousAlgEquiv

theorem transport_apply (U : X ≃L[ℝ] Y) (A : Y →L[ℝ] Y) (x : X) :
    transport U A x = U.symm (A (U x)) := rfl

@[simp] theorem apply_transport (U : X ≃L[ℝ] Y) (A : Y →L[ℝ] Y) (x : X) :
    U (transport U A x) = A (U x) := by rw [transport_apply, U.apply_symm_apply]

@[simp] theorem transport_symm (U : X ≃L[ℝ] Y) (A : X →L[ℝ] X) :
    transport U (transport U.symm A) = A := by
  ext x
  simp [transport_apply]

@[simp] theorem transport_id (U : X ≃L[ℝ] Y) :
    transport U (ContinuousLinearMap.id ℝ Y) = ContinuousLinearMap.id ℝ X :=
  map_one (transport U)

theorem transport_comp (U : X ≃L[ℝ] Y) (A B : Y →L[ℝ] Y) :
    transport U (A.comp B) = (transport U A).comp (transport U B) := map_mul _ A B

theorem transport_norm (U : X ≃L[ℝ] Y) (A : Y →L[ℝ] Y) :
    ‖transport U A‖ ≤ ‖U.symm.toContinuousLinearMap‖ * (‖A‖ * ‖U.toContinuousLinearMap‖) := by
  refine (U.symm.toContinuousLinearMap.opNorm_comp_le (A.comp U.toContinuousLinearMap)).trans ?_
  exact mul_le_mul_of_nonneg_left (A.opNorm_comp_le _) (norm_nonneg _)

theorem transport_finite (U : X ≃L[ℝ] Y) {A : Y →L[ℝ] Y}
    (h : FiniteDimensional ℝ A.range) : FiniteDimensional ℝ (transport U A).range := by
  let V := A.range.map U.symm.toLinearEquiv.toLinearMap
  have : FiniteDimensional ℝ V := Module.Finite.map _ _
  exact Submodule.finiteDimensional_of_le (S₂ := V) fun _ hx => by
    obtain ⟨x,rfl⟩ := hx
    exact ⟨A (U x),⟨U x,rfl⟩,rfl⟩

end BL.Q3
