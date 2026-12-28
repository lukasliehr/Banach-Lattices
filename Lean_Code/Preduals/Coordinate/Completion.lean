import Lean_Code.Preduals.Coordinate.Dual

/-! # Completion of the table space and the resulting weak-star tests -/

open Filter Topology Set UniformSpace
noncomputable section

namespace BL.A3.Grid

abbrev F := Completion Table
def incl : Table →ₗᵢ[ℝ] F := Completion.toComplₗᵢ

theorem incl_dense : DenseRange incl := Completion.denseRange_coe

private def restrictDual : StrongDual ℝ F →ₗᵢ[ℝ] E where
  toFun x := x.comp incl.toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    let y := x.comp incl.toContinuousLinearMap
    apply le_antisymm
    · apply y.opNorm_le_bound x.opNorm_nonneg
      intro z
      exact (x.le_opNorm (incl z)).trans_eq (by rw [incl.norm_map])
    · apply x.opNorm_le_bound y.opNorm_nonneg
      intro w
      apply incl_dense.induction_on (p := fun v => ‖x v‖ ≤ ‖y‖ * ‖v‖) w
      · exact isClosed_le x.continuous.norm (continuous_const.mul continuous_norm)
      · intro z
        rw [incl.norm_map]
        exact y.le_opNorm z

private theorem restrict_surjective : Function.Surjective restrictDual := by
  intro x
  refine ⟨x.extend incl.toContinuousLinearMap, ?_⟩
  ext z
  exact x.extend_eq (e := incl.toContinuousLinearMap) incl_dense incl.isometry.isUniformInducing z

def duality : E ≃ₗᵢ[ℝ] StrongDual ℝ F :=
  (LinearIsometryEquiv.ofSurjective restrictDual restrict_surjective).symm

theorem duality_apply (x : E) (h : Table) : duality x (incl h) = x h :=
  congrArg (fun z : E => z h)
    ((LinearIsometryEquiv.ofSurjective restrictDual restrict_surjective).apply_symm_apply x)

theorem lub (h : Test) : ∃ U : Set F, ∀ x : E,
    IsLUB ((fun z => duality x z) '' U) (duality |x| (incl h.val)) := by
  refine ⟨incl '' Icc (-h.val) h.val, fun x => ?_⟩
  rw [duality_apply, image_image]
  simp only [duality_apply]
  exact abs_lub x h.val h.property.1

theorem order_test (x : E) : 0 ≤ x ↔ ∀ h : Test, 0 ≤ duality x (incl h.val) := by
  simp only [duality_apply, test_pos]

end BL.A3.Grid
