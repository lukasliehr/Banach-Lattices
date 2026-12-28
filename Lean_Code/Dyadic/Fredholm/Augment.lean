import Lean_Code.Dyadic.Fredholm.Products

/-!
# Finite-dimensional augmentation of an operator

Restrict the source by a fixed finite codimension and add finitely many
columns in the target. For every operator the finite defects introduced
by this procedure are the same, yielding a uniform index equation.
-/

open Filter Topology Module
noncomputable section
namespace BL.Q3

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem BoundedBelow.of_close {A B : E →L[ℝ] F} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖A x‖) (hclose : dist B A < c/2) : BoundedBelow B := by
  refine ⟨c/2, half_pos hc, fun x => ?_⟩
  rw [dist_eq_norm] at hclose
  have he := (B-A).le_of_opNorm_le hclose.le x
  rw [sub_apply,norm_sub_rev] at he
  linarith only [h x, he, norm_sub_norm_le (A x) (B x)]

theorem BoundedBelow.near {A : E →L[ℝ] F} (h : BoundedBelow A) :
    ∀ᶠ B in 𝓝 A, BoundedBelow B := by
  obtain ⟨c,hc,hle⟩ := h
  filter_upwards [Metric.ball_mem_nhds A (half_pos hc)] with B hb
  exact BoundedBelow.of_close hc hle hb

def augment (M : Submodule ℝ E) (H : Submodule ℝ F) (A : E →L[ℝ] F) :
    (M × H) →L[ℝ] F :=
  (A.domRestrict M).coprod H.subtypeL

theorem augment_continuous (M : Submodule ℝ E) (H : Submodule ℝ F) :
    Continuous (augment M H) := by
  change Continuous (fun A : E →L[ℝ] F => (A.comp M.subtypeL).coprod H.subtypeL)
  fun_prop

theorem augment_range {A : E →L[ℝ] F} {M : Submodule ℝ E} (hm : IsCompl M A.ker)
    (H : Submodule ℝ F) : (augment M H A).range = A.range ⊔ H := by
  have he : (A.domRestrict M).range = A.range := by
    change LinearMap.range (A.toLinearMap.domRestrict M) = _
    rw [LinearMap.range_domRestrict]
    exact Submodule.map_eq_range_iff.mpr hm.codisjoint
  rw [augment, ContinuousLinearMap.range_coprod, he]
  exact congrArg (A.range ⊔ ·) H.range_subtype

theorem augment_injective {A : E →L[ℝ] F} {M : Submodule ℝ E} (hm : IsCompl M A.ker)
    {H : Submodule ℝ F} (hh : Disjoint A.range H) : Function.Injective (augment M H A) := by
  let f := A.toLinearMap.domRestrict M
  have hdis : Disjoint f.range H.subtype.range := by
    rw [Submodule.range_subtype]
    exact hh.mono_left (A.toLinearMap.range_domRestrict_le_range M)
  have hi : Function.Injective f := LinearMap.injective_domRestrict_iff.mpr hm.disjoint
  change Function.Injective (f.coprod H.subtype)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range _ _ hdis,
    LinearMap.ker_eq_bot.mpr hi, Submodule.ker_subtype, Submodule.prod_bot]

variable [CompleteSpace E]

theorem inl_index (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] :
    (ContinuousLinearMap.inl ℝ E H).IsFredholm ∧
    fredholmIndex (ContinuousLinearMap.inl ℝ E H) = -(finrank ℝ H : ℤ) := by
  let _ := FiniteDimensional.complete ℝ H
  let A := ContinuousLinearMap.inl ℝ E H
  have hk : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr (fun _ _ he => congrArg Prod.fst he)
  have hr : A.range = (ContinuousLinearMap.snd ℝ E H).ker := LinearMap.range_inl _ _ _
  let e := (LinearMap.snd ℝ E H).quotKerEquivOfSurjective
    (show Function.Surjective (LinearMap.snd ℝ E H) from fun y => ⟨(0,y),rfl⟩)
  have hcl : IsClosed (A.range : Set (E × H)) := by
    rw [hr]
    exact ContinuousLinearMap.isClosed_ker _
  refine ⟨(fredholm_iff A).mpr ⟨⟨by rw [hk]; infer_instance,hcl⟩,?_⟩,?_⟩
  · rw [hr]
    exact e.symm.finiteDimensional
  · rw [index_of_injective (A := A) (fun _ _ he => congrArg Prod.fst he),hr]
    exact congrArg (fun n : ℕ => -(n : ℤ)) e.finrank_eq

/-- Adding the H columns increases the index by dim H. Restricting
to M decreases it by the codimension of M. -/
theorem augment_index {A : E →L[ℝ] F} {M : Submodule ℝ E}
    (hm : IsClosed (M : Set E)) (hc : M.CoFG) (H : Submodule ℝ F)
    [FiniteDimensional ℝ H] :
    (A.IsFredholm ↔ (augment M H A).IsFredholm) ∧
      (A.IsFredholm → fredholmIndex (augment M H A) =
        fredholmIndex A - finrank ℝ (E ⧸ M) + finrank ℝ H) := by
  let _ := hm.completeSpace_coe
  obtain ⟨hi,hidx⟩ := inl_index M H
  have he : (augment M H A).comp (ContinuousLinearMap.inl ℝ M H) = A.domRestrict M :=
    ContinuousLinearMap.coprod_comp_inl _ _
  have hiff : A.IsFredholm ↔ (augment M H A).IsFredholm := by
    constructor
    · intro ha
      apply left_factor (B := augment M H A) hi
      rw [he]
      exact (restriction_index ha M hm hc).1
    · intro h
      apply fredholm_of_restriction M hm hc
      rw [← he]
      exact (products hi h).1
  refine ⟨hiff, fun ha => ?_⟩
  have h := (products hi (hiff.mp ha)).2
  rw [he,hidx,(restriction_index ha M hm hc).2] at h
  omega

end BL.Q3
