import Lean_Code.Dyadic.Fredholm.Projections

/-! # Splitting the range of a projection into two children -/

open ContinuousLinearMap
noncomputable section

namespace BL.Q3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ProjectionSplit (P L R : E →L[ℝ] E) : Prop where
  parent : IsIdempotentElem P
  left : IsIdempotentElem L
  right : IsIdempotentElem R
  sum : P = L + R

namespace ProjectionSplit

variable {P L R : E →L[ℝ] E} (h : ProjectionSplit P L R)
include h

theorem flip : ProjectionSplit P R L :=
  ⟨h.parent,h.right,h.left,h.sum.trans (add_comm _ _)⟩

theorem add (x : E) : L x + R x = P x := DFunLike.congr_fun h.sum.symm x

theorem idem (x : E) : L (L x) = L x := DFunLike.congr_fun h.left.eq x

/-- Orthogonality follows from idempotence of both children and their sum. -/
theorem orthogonal (x : E) : L (R x) = 0 := by
  have ha (y : E) : L (R y) + R (L y) = 0 := by
    have hh : P (P y) = P y := DFunLike.congr_fun h.parent.eq y
    rw [← h.add,← h.add,map_add,map_add,h.idem,h.flip.idem] at hh
    linear_combination (norm := abel) hh
  have hb := congrArg L (ha x)
  rw [map_add,h.idem,map_zero] at hb
  have hc := ha (L x)
  rw [h.idem] at hc
  linear_combination (norm := module)
    (1/2 : ℝ) • ha x + (1/2 : ℝ) • hb - (1/2 : ℝ) • hc

theorem parent_left (x : E) : P (L x) = L x := by
  rw [← h.add,h.idem,h.flip.orthogonal,add_zero]

theorem left_parent (x : E) : L (P x) = L x := by
  rw [← h.add,map_add,h.idem,h.orthogonal,add_zero]

theorem left_ker (z : P.ker) : L z.val = 0 := by
  rw [← h.left_parent,show P z.val = 0 from z.property,map_zero]

theorem left_zero (x : R.range) : L x = 0 := by
  rcases x with ⟨_,x,rfl⟩
  exact h.orthogonal x

theorem left_fix (x : L.range) : P x = x.val := by
  rcases x with ⟨_,x,rfl⟩
  exact h.parent_left x

def merge : (L.range × R.range) ≃L[ℝ] P.range where
  toFun x := ⟨x.1.val + x.2.val, x.1.val + x.2.val,
    by exact (map_add P _ _).trans (congrArg₂ (· + ·) (h.left_fix _) (h.flip.left_fix _))⟩
  invFun x := (L.rangeRestrict x,R.rangeRestrict x)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      change L (x.1.val + x.2.val) = x.1.val
      rw [map_add,projection_fix h.left,h.left_zero,add_zero]
    · apply Subtype.ext
      change R (x.1.val + x.2.val) = x.2.val
      rw [map_add,projection_fix h.right,h.flip.left_zero,zero_add]
  right_inv x := Subtype.ext ((h.add x.val).trans (projection_fix h.parent x))
  map_add' x y := Subtype.ext (add_add_add_comm _ _ _ _)
  map_smul' a x := Subtype.ext (smul_add a x.1.val x.2.val).symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end ProjectionSplit
end BL.Q3
