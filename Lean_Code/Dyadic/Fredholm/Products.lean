import Lean_Code.Dyadic.Fredholm.Defs

/-! # Composition, cancellation and restriction formulas for the index -/

open Module
noncomputable section
namespace BL.Q3

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem index_eq (A : E →L[ℝ] F) : fredholmIndex A = A.toLinearMap.index := rfl

theorem index_of_injective {A : E →L[ℝ] F} (h : Function.Injective A) :
    fredholmIndex A = -(finrank ℝ (F ⧸ A.range) : ℤ) :=
  LinearMap.index_of_injective (f := A.toLinearMap) h

theorem index_of_equiv (e : E ≃L[ℝ] F) : IndexZero e.toContinuousLinearMap :=
  ⟨ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := e.symm.toContinuousLinearMap)
    e.toLinearEquiv.isQuasiInverse, LinearEquiv.index_eq_zero (e := e.toLinearEquiv)⟩

theorem index_id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IndexZero (ContinuousLinearMap.id ℝ E) :=
  index_of_equiv (ContinuousLinearEquiv.refl ℝ E)

/-- Fredholmness follows by composing continuous quasi-inverses. The
dimension identity is the algebraic six-term exact sequence. -/
theorem products {A : E →L[ℝ] F} {B : F →L[ℝ] G} (ha : A.IsFredholm) (hb : B.IsFredholm) :
    (B.comp A).IsFredholm ∧ fredholmIndex (B.comp A) = fredholmIndex B + fredholmIndex A := by
  constructor
  · obtain ⟨u,hu⟩ := ha.exists_isQuasiInverse
    obtain ⟨v,hv⟩ := hb.exists_isQuasiInverse
    exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := u.comp v) (hu.comp hv)
  · let _ : FiniteDimensional ℝ A.toLinearMap.ker := ha.finite_ker
    let _ : FiniteDimensional ℝ B.toLinearMap.ker := hb.finite_ker
    let _ : FiniteDimensional ℝ (F ⧸ A.toLinearMap.range) := ha.finite_coker
    let _ : FiniteDimensional ℝ (G ⧸ B.toLinearMap.range) := hb.finite_coker
    exact LinearMap.index_comp (f := A.toLinearMap) B.toLinearMap

theorem IndexZero.comp {A : E →L[ℝ] F} {B : F →L[ℝ] G} (hb : IndexZero B) (ha : IndexZero A) :
    IndexZero (B.comp A) := by
  obtain ⟨hc,he⟩ := products ha.1 hb.1
  exact ⟨hc,by rw [he,ha.2,hb.2,add_zero]⟩

theorem right_factor {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    (hb : B.IsFredholm) (hba : (B.comp A).IsFredholm) : A.IsFredholm := by
  obtain ⟨v,hv⟩ := hb.exists_isQuasiInverse
  obtain ⟨w,hw⟩ := hba.exists_isQuasiInverse
  exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := w.comp B)
    (hv.of_comp_right (u := A.toLinearMap) hw)

theorem left_factor {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    (ha : A.IsFredholm) (hba : (B.comp A).IsFredholm) : B.IsFredholm := by
  obtain ⟨u,hu⟩ := ha.exists_isQuasiInverse
  obtain ⟨w,hw⟩ := hba.exists_isQuasiInverse
  exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := A.comp w)
    (hu.of_comp_left (v := B.toLinearMap) hw)

theorem inclusion_index (M : Submodule ℝ E) :
    fredholmIndex M.subtypeL = -(finrank ℝ (E ⧸ M) : ℤ) := by
  rw [index_of_injective (show Function.Injective M.subtypeL from Subtype.val_injective)]
  change - (finrank ℝ (E ⧸ M.subtype.range) : ℤ) = _
  rw [Submodule.range_subtype]

theorem inclusion_fredholm (M : Submodule ℝ E) (hm : IsClosed (M : Set E)) (hf : M.CoFG) :
    M.subtypeL.IsFredholm := by
  have ht := Submodule.ClosedComplemented.of_finiteDimensional_quotient hm
  obtain ⟨N,hN⟩ := ht.exists_isTopCompl
  let _ : FiniteDimensional ℝ N := Module.Finite.of_fg (hf.fg_of_isCompl hN.isCompl)
  exact ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := M.projectionOntoL N hN)
    (LinearMap.isQuasiInverse_subtype_projectionOnto hN.isCompl).symm

theorem restriction_index {A : E →L[ℝ] F} (ha : A.IsFredholm) (M : Submodule ℝ E)
    (hm : IsClosed (M : Set E)) (hf : M.CoFG) :
    (A.domRestrict M).IsFredholm ∧
      fredholmIndex (A.domRestrict M) = fredholmIndex A - finrank ℝ (E ⧸ M) := by
  obtain ⟨h,h'⟩ := products (inclusion_fredholm M hm hf) ha
  rw [inclusion_index,← sub_eq_add_neg] at h'
  exact ⟨h,h'⟩

theorem fredholm_of_restriction {A : E →L[ℝ] F} (M : Submodule ℝ E)
    (hm : IsClosed (M : Set E)) (hf : M.CoFG) (ha : (A.domRestrict M).IsFredholm) :
    A.IsFredholm :=
  left_factor (B := A) (inclusion_fredholm M hm hf) ha

theorem index_positive_kernel {A : E →L[ℝ] F} (hp : 0 < fredholmIndex A) :
    ∃ x : E, x ≠ 0 ∧ A x = 0 := by
  by_contra! h
  have hi : Function.Injective A := by
    intro x y he
    by_contra hne
    exact h (x-y) (sub_ne_zero.mpr hne) (by rw [map_sub,he,sub_self])
  rw [index_of_injective hi] at hp
  omega

variable [CompleteSpace E] [CompleteSpace F]

private theorem factor {A : E →L[ℝ] F} {B : F →L[ℝ] E}
    (hba : (B.comp A).IsFredholm) (hab : (A.comp B).IsFredholm) :
    A.IsFredholm := by
  let _ := hba.finite_ker
  let _ := hab.finite_coker
  have hk : A.ker ≤ (B.comp A).ker :=
    LinearMap.ker_le_ker_comp A.toLinearMap B.toLinearMap
  have hr : (A.comp B).range ≤ A.range :=
    LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap
  exact (fredholm_iff A).mpr ⟨⟨Submodule.finiteDimensional_of_le hk,
    Submodule.isClosed_mono_of_finiteDimensional_quotient hab.isClosed_range hr⟩,
    hab.finite_coker.of_le hr⟩

theorem factors {A : E →L[ℝ] F} {B : F →L[ℝ] E}
    (hba : (B.comp A).IsFredholm) (hab : (A.comp B).IsFredholm) :
    A.IsFredholm ∧ B.IsFredholm := ⟨factor hba hab,factor hab hba⟩

theorem opposite_indices {A : E →L[ℝ] F} {B : F →L[ℝ] E}
    (hba : IndexZero (B.comp A)) (hab : IndexZero (A.comp B)) :
    A.IsFredholm ∧ B.IsFredholm ∧ fredholmIndex A = -fredholmIndex B := by
  obtain ⟨ha,hb⟩ := factors hba.1 hab.1
  exact ⟨ha,hb,eq_neg_of_add_eq_zero_left ((products hb ha).2.symm.trans hab.2)⟩

end BL.Q3
