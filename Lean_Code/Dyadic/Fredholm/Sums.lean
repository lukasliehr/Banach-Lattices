import Lean_Code.Dyadic.Fredholm.Products

/-!
# The index on direct sums

Splitting both defects gives additivity for two summands, hence for
iterated finite direct sums. Conversely Fredholmness of a direct sum
forces it on each summand.
-/

open Module
noncomputable section

namespace BL.Q3

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

private def prod_sub (M : Submodule ℝ E) (N : Submodule ℝ F) :
    ↥(M.prod N) ≃ₗ[ℝ] (M × N) where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1, x.2),x.1.property,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sum_ker (A : E →L[ℝ] F) (B : G →L[ℝ] H) :
    (A.prodMap B).ker ≃ₗ[ℝ] (A.ker × B.ker) :=
  (LinearEquiv.ofEq _ _ (LinearMap.ker_prodMap A.toLinearMap B.toLinearMap)).trans
    (prod_sub A.ker B.ker)

private def sum_coker (A : E →L[ℝ] F) (B : G →L[ℝ] H) :
    ((F × H) ⧸ (A.prodMap B).range) ≃ₗ[ℝ] ((F ⧸ A.range) × (H ⧸ B.range)) := by
  let f := A.range.mkQ.prodMap B.range.mkQ
  have he : (A.prodMap B).range = f.ker := by
    rw [show (A.prodMap B).range = A.range.prod B.range from
      LinearMap.range_prodMap A.toLinearMap B.toLinearMap]
    simp [f]
  exact (Submodule.quotEquivOfEq _ _ he).trans
    (f.quotKerEquivOfSurjective (A.range.mkQ_surjective.prodMap B.range.mkQ_surjective))

theorem sum_index {A : E →L[ℝ] F} {B : G →L[ℝ] H} (ha : A.IsFredholm) (hb : B.IsFredholm) :
    fredholmIndex (A.prodMap B) = fredholmIndex A + fredholmIndex B := by
  let _ := ha.finite_ker
  let _ := hb.finite_ker
  let _ := ha.finite_coker
  let _ := hb.finite_coker
  unfold fredholmIndex
  rw [(sum_ker A B).finrank_eq,(sum_coker A B).finrank_eq,finrank_prod,finrank_prod]
  omega

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]

theorem direct_sum {A : E →L[ℝ] F} {B : G →L[ℝ] H} (ha : A.IsFredholm) (hb : B.IsFredholm) :
    (A.prodMap B).IsFredholm ∧
    fredholmIndex (A.prodMap B) = fredholmIndex A + fredholmIndex B := by
  let _ := ha.finite_ker
  let _ := hb.finite_ker
  let _ := ha.finite_coker
  let _ := hb.finite_coker
  have hr : (A.prodMap B).range = A.range.prod B.range :=
    LinearMap.range_prodMap A.toLinearMap B.toLinearMap
  refine ⟨(fredholm_iff _).mpr ⟨⟨(sum_ker A B).symm.finiteDimensional,?_⟩,
    (sum_coker A B).symm.finiteDimensional⟩,sum_index ha hb⟩
  rw [hr]
  exact ha.isClosed_range.prod hb.isClosed_range

theorem direct_sum_factors {A : E →L[ℝ] F} {B : G →L[ℝ] H}
    (h : (A.prodMap B).IsFredholm) : A.IsFredholm ∧ B.IsFredholm := by
  let _ := h.finite_ker
  let _ := h.finite_coker
  let _ := (sum_ker A B).finiteDimensional
  let _ := (sum_coker A B).finiteDimensional
  have hr : (A.prodMap B).range = A.range.prod B.range :=
    LinearMap.range_prodMap A.toLinearMap B.toLinearMap
  have hc := h.isClosed_range
  rw [hr] at hc
  constructor
  · have hcl : IsClosed (A.range : Set F) := by
      have he : (A.range : Set F) = (fun y : F => (y,(0 : H))) ⁻¹' (A.range.prod B.range : Set _) := by
        ext y
        exact ⟨fun hy => ⟨hy,B.range.zero_mem⟩, fun hy => hy.1⟩
      rw [he]
      exact hc.preimage (continuous_id.prodMk continuous_const)
    exact (fredholm_iff _).mpr ⟨⟨FiniteDimensional.of_injective
      (LinearMap.inl ℝ A.ker B.ker) (fun _ _ he => congrArg Prod.fst he),hcl⟩,
      FiniteDimensional.of_injective (LinearMap.inl ℝ (F ⧸ A.range) (H ⧸ B.range))
        (fun _ _ he => congrArg Prod.fst he)⟩
  · have hcl : IsClosed (B.range : Set H) := by
      have he : (B.range : Set H) = (fun y : H => ((0 : F),y)) ⁻¹' (A.range.prod B.range : Set _) := by
        ext y
        exact ⟨fun hy => ⟨A.range.zero_mem,hy⟩, fun hy => hy.2⟩
      rw [he]
      exact hc.preimage (continuous_const.prodMk continuous_id)
    exact (fredholm_iff _).mpr ⟨⟨FiniteDimensional.of_injective
      (LinearMap.inr ℝ A.ker B.ker) (fun _ _ he => congrArg Prod.snd he),hcl⟩,
      FiniteDimensional.of_injective (LinearMap.inr ℝ (F ⧸ A.range) (H ⧸ B.range))
        (fun _ _ he => congrArg Prod.snd he)⟩

omit [CompleteSpace H] in
theorem zero_of_extension {A : E →L[ℝ] F}
    (h : IndexZero (A.prodMap (ContinuousLinearMap.id ℝ G))) : IndexZero A := by
  have ha := (direct_sum_factors h.1).1
  have he := h.2
  rw [sum_index ha (index_id G).1,(index_id G).2,add_zero] at he
  exact ⟨ha, he⟩

end BL.Q3
