import Lean_Code.Dyadic.Fredholm.Augment

/-!
# Index continuation along upper semi-Fredholm paths

Augment an operator on a kernel complement by columns in a complement
of the range. In the finite-codimension case this is an isomorphism,
giving local constancy. With infinite codimension, arbitrarily many
columns can be added while keeping a lower bound. This excludes every
prescribed Fredholm index on some neighborhood.
-/

open Filter Topology Module Set
noncomputable section

namespace BL.Q3

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem finite_piece (W : Submodule ℝ F) (h : ¬FiniteDimensional ℝ W) (n : ℕ) :
    ∃ H : Submodule ℝ F, H ≤ W ∧ FiniteDimensional ℝ H ∧ finrank ℝ H = n := by
  have hr : Cardinal.aleph0 ≤ Module.rank ℝ W := le_of_not_gt fun ht =>
    h (Module.rank_lt_aleph0_iff.mp ht)
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank
    (n := n) (Cardinal.natCast_lt_aleph0.le.trans hr)
  let w := W.subtype ∘ v
  have hw : LinearIndependent ℝ w := hv.map' W.subtype W.ker_subtype
  refine ⟨Submodule.span ℝ (range w),Submodule.span_le.mpr ?_,
    FiniteDimensional.span_of_finite ℝ (finite_range w),?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (v i).property
  · rw [finrank_span_eq_card hw,Fintype.card_fin]

variable [CompleteSpace E] [CompleteSpace F]

/-- Every Fredholm operator has a neighborhood consisting of Fredholm
operators of its own index. -/
theorem fredholm_near {A : E →L[ℝ] F} (h : A.IsFredholm) :
    ∀ᶠ B in 𝓝 A, B.IsFredholm ∧ fredholmIndex B = fredholmIndex A := by
  obtain ⟨M,hm,hcomp,hc,_⟩ := kernel_complement (upper_of_fredholm h)
  obtain ⟨H,hh⟩ := A.range.exists_isCompl
  let _ := hm.completeSpace_coe
  let _ : FiniteDimensional ℝ H := Module.Finite.of_fg (h.finite_coker.fg_of_isCompl hh)
  let _ := FiniteDimensional.complete ℝ H
  have hi : (augment M H A).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (augment_injective hcomp hh.disjoint)
  have he : (augment M H A).range = ⊤ := (augment_range hcomp H).trans hh.sup_eq_top
  let e := ContinuousLinearEquiv.ofBijective (augment M H A) hi he
  have hmem : augment M H A ∈ range ((↑) : ((M × H) ≃L[ℝ] F) → (M × H) →L[ℝ] F) :=
    ⟨e, rfl⟩
  have hneigh := (augment_continuous M H).continuousAt
    (ContinuousLinearEquiv.isOpen.mem_nhds hmem)
  filter_upwards [hneigh] with B hB
  obtain ⟨e',he'⟩ := (show augment M H B ∈
    range ((↑) : ((M × H) ≃L[ℝ] F) → (M × H) →L[ℝ] F) from hB)
  have hz : IndexZero (augment M H B) := he' ▸ index_of_equiv e'
  obtain ⟨hiff,hindex⟩ := augment_index (A := B) hm hc H
  have hf := hiff.mpr hz.1
  have ha := (augment_index hm hc H).2 h
  have ha0 : fredholmIndex (augment M H A) = 0 := (index_of_equiv e).2
  have hb := hindex hf
  have hb0 := hz.2
  exact ⟨hf,by omega⟩

/-- At an upper semi-Fredholm operator of infinite range codimension,
no single finite index can occur arbitrarily close. -/
theorem infinite_coker_near {A : E →L[ℝ] F} (hu : UpperSemiFredholm A)
    (h : ¬A.IsFredholm) (k : ℤ) :
    ∀ᶠ B in 𝓝 A, ¬(B.IsFredholm ∧ fredholmIndex B = k) := by
  obtain ⟨M,hm,hcomp,hc,_⟩ := kernel_complement hu
  obtain ⟨W,hw⟩ := A.range.exists_isCompl
  have hinf : ¬FiniteDimensional ℝ W := fun hw' =>
    h ((fredholm_iff A).mpr ⟨hu,(A.range.quotientEquivOfIsCompl W hw).symm.finiteDimensional⟩)
  obtain ⟨H,hsub,hfin,hsize⟩ := finite_piece W hinf (finrank ℝ (E ⧸ M) + k.natAbs + 1)
  let _ := hm.completeSpace_coe
  let _ := FiniteDimensional.complete ℝ H
  have hcl : IsClosed ((augment M H A).range : Set F) := by
    rw [augment_range hcomp]
    exact Submodule.isClosed_sup_finiteDimensional _ _ hu.closed
  have hl := below_of_injective (augment M H A)
    (augment_injective hcomp (hw.disjoint.mono_right hsub)) hcl
  filter_upwards [(augment_continuous M H).continuousAt.eventually hl.near] with B hB
  rintro ⟨hf,hidx⟩
  have hindex := (augment_index hm hc H).2 hf
  have hneg := index_of_injective (A := augment M H B) hB.injective
  omega

/-- Continuation of an arbitrary finite Fredholm index. -/
theorem path_index {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (A : I → E →L[ℝ] F) (hc : Continuous A) (hu : ∀ i, UpperSemiFredholm (A i))
    (i₀ : I) (h₀ : (A i₀).IsFredholm) :
    ∀ i, (A i).IsFredholm ∧ fredholmIndex (A i) = fredholmIndex (A i₀) := by
  let k := fredholmIndex (A i₀)
  let S := {i | (A i).IsFredholm ∧ fredholmIndex (A i) = k}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro i ⟨hf,hi⟩
    filter_upwards [hc.continuousAt.eventually (fredholm_near hf)] with j hj
    exact ⟨hj.1,hj.2.trans hi⟩
  have ho' : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro i hi
    by_cases h : (A i).IsFredholm
    · filter_upwards [hc.continuousAt.eventually (fredholm_near h)] with j hj
      exact fun he => hi ⟨h,hj.2.symm.trans he.2⟩
    · exact hc.continuousAt.eventually (infinite_coker_near (hu i) h k)
  have hfull : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp ho',ho⟩ ⟨i₀,h₀,rfl⟩
  exact fun i => show i ∈ S from hfull.symm ▸ mem_univ i

theorem path {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (A : I → E →L[ℝ] F) (hc : Continuous A) (hu : ∀ i, UpperSemiFredholm (A i))
    (i₀ : I) (h₀ : IndexZero (A i₀)) :
    ∀ i, IndexZero (A i) := by
  intro i
  obtain ⟨h,h'⟩ := path_index A hc hu i₀ h₀.1 i
  exact ⟨h,h'.trans h₀.2⟩

/-- The form of continuation used for the inessential perturbation. -/
theorem index_zero_of_line (T : E →L[ℝ] E)
    (h : ∀ t : ℝ, UpperSemiFredholm (ContinuousLinearMap.id ℝ E + t • T)) :
    IndexZero (ContinuousLinearMap.id ℝ E + T) := by
  have h₀ : IndexZero (ContinuousLinearMap.id ℝ E + (0 : ℝ) • T) := by
    simpa using index_id E
  simpa using path _ (by fun_prop) h 0 h₀ 1

end BL.Q3
