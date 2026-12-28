import Mathlib

/-! # Index conventions for real Banach spaces -/

open Module
noncomputable section

namespace BL.Q3

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure UpperSemiFredholm (A : E →L[ℝ] F) : Prop where
  finite_ker : FiniteDimensional ℝ A.ker
  closed : IsClosed (A.range : Set F)

/-- Index on Fredholm operators, with the dimension of the kernel first. -/
def fredholmIndex (A : E →L[ℝ] F) : ℤ :=
  (finrank ℝ A.ker : ℤ) - finrank ℝ (F ⧸ A.range)

def IndexZero (A : E →L[ℝ] F) : Prop := A.IsFredholm ∧ fredholmIndex A = 0

def BoundedBelow (A : E →L[ℝ] F) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖A x‖

theorem BoundedBelow.antilip {A : E →L[ℝ] F} (h : BoundedBelow A) :
    ∃ k, AntilipschitzWith k A := antilipschitzWith_iff_exists_mul_le_norm.mpr h

theorem BoundedBelow.injective {A : E →L[ℝ] F} (h : BoundedBelow A) :
    Function.Injective A := h.antilip.choose_spec.injective

theorem BoundedBelow.closed [CompleteSpace E] {A : E →L[ℝ] F} (h : BoundedBelow A) :
    IsClosed (A.range : Set F) := h.antilip.choose_spec.isClosed_range A.uniformContinuous

theorem below_of_injective [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F)
    (hi : Function.Injective A) (hc : IsClosed (A.range : Set F)) :
    BoundedBelow A :=
  antilipschitzWith_iff_exists_mul_le_norm.mp
    (A.antilipschitz_of_injective_of_isClosed_range hi hc)

theorem upper_of_fredholm {A : E →L[ℝ] F} (h : A.IsFredholm) : UpperSemiFredholm A :=
  ⟨h.finite_ker,h.isClosed_range⟩

/-- On Banach spaces the additional topological requirements in mathlib's
Fredholm definition follow from the usual three conditions. -/
theorem fredholm_iff [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) :
    A.IsFredholm ↔ UpperSemiFredholm A ∧ FiniteDimensional ℝ (F ⧸ A.range) := by
  refine ⟨fun h => ⟨upper_of_fredholm h,h.finite_coker⟩, ?_⟩
  rintro ⟨hu,hc⟩
  let _ := hu.finite_ker
  let _ := hu.closed.completeSpace_coe
  refine ⟨?_, hu.closed, hu.finite_ker, hc, Submodule.ClosedComplemented.of_finiteDimensional _⟩
  exact A.rangeRestrict.isQuotientMap (by
    rintro ⟨_,x,rfl⟩
    exact ⟨x, rfl⟩)

theorem kernel_complement [CompleteSpace E] [CompleteSpace F] {A : E →L[ℝ] F}
    (h : UpperSemiFredholm A) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ IsCompl M A.ker ∧
      M.CoFG ∧ BoundedBelow (A.domRestrict M) := by
  let _ := h.finite_ker
  obtain ⟨M,hM⟩ := (Submodule.ClosedComplemented.of_finiteDimensional A.ker).exists_isTopCompl
  have hc := hM.symm.isClosed
  have hcomp : IsCompl M A.ker := hM.symm.isCompl
  have hm : M.CoFG := (M.quotientEquivOfIsCompl A.ker hcomp).symm.finiteDimensional
  have hi : Function.Injective (A.domRestrict M) :=
    LinearMap.injective_domRestrict_iff.mpr hcomp.disjoint
  have hr : (A.domRestrict M).range = A.range := by
    change LinearMap.range (A.toLinearMap.domRestrict M) = _
    rw [LinearMap.range_domRestrict]
    exact Submodule.map_eq_range_iff.mpr hcomp.codisjoint
  let _ := hc.completeSpace_coe
  exact ⟨M,hc,hcomp,hm,below_of_injective _ hi (by rw [hr]; exact h.closed)⟩

/-- A closed finite-codimensional restriction detects the upper property. -/
theorem upper_iff [CompleteSpace E] [CompleteSpace F] (A : E →L[ℝ] F) :
    UpperSemiFredholm A ↔ ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ M.CoFG ∧
      BoundedBelow (A.domRestrict M) := by
  constructor
  · intro h
    obtain ⟨M,hM,_,hc,h⟩ := kernel_complement h
    exact ⟨M,hM,hc,h⟩
  rintro ⟨M,hM,hc,h⟩
  let _ := hM.completeSpace_coe
  have hd : Disjoint M A.ker := LinearMap.injective_domRestrict_iff.mp h.injective
  refine ⟨.of_fg (hc.fg_of_disjoint hd.symm),?_⟩
  apply LinearMap.isClosed_range_of_isClosed_map_of_finiteDimensional_quotient
    (f := A.toLinearMap) (s := M)
  rw [← LinearMap.range_domRestrict]
  exact h.closed

end BL.Q3
