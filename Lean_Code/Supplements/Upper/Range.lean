import Lean_Code.Core.Order

/-! # Measuring the factorization cost in a supremum norm -/

open BoundedContinuousFunction
noncomputable section
namespace BL.Q1

/-- A factorization of the identity through a real AM-space with a
specified upper bound on the product of the two operator norms. -/
def CostUpper (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (C : ℝ) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (_ : Lattice Y) (_ : IsOrderedAddMonoid Y) (_ : PosSMulMono ℝ Y) (_ : HasSolidNorm Y),
    IsAMSpace Y ∧ ∃ (T : E →L[ℝ] Y) (R : Y →L[ℝ] E),
      (∀ x, R (T x) = x) ∧ ‖T‖ * ‖R‖ ≤ C

namespace Upper

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem of_maps [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (hy : IsAMSpace Y) (T : E →L[ℝ] Y) (R : Y →L[ℝ] E) (C : ℝ) (hc : 0 ≤ C)
    (ht : ∀ x, ‖T x‖ ≤ C * ‖x‖) (hr : ∀ y, ‖R y‖ ≤ ‖y‖) (he : ∀ x, R (T x) = x) :
    CostUpper E C := by
  refine ⟨Y, inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance, hy,T,R,he,?_⟩
  have h : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one fun y => by simpa using hr y
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (T.opNorm_le_bound hc ht)

variable {ι : Type} [TopologicalSpace ι]

omit [CompleteSpace Y] in
private theorem of_equiv {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    (hm : IsAMSpace Z) (f : Y → Z) (g : Z → Y)
    (hf : ∀ a b, f (a + b) = f a + f b) (hf' : ∀ (c : ℝ) a, f (c • a) = c • f a)
    (hfg : ∀ z, f (g z) = z) (hgf : ∀ y, g (f y) = y) (hl : ∀ y, ‖y‖ ≤ ‖f y‖)
    (J : E →L[ℝ] Y) (B : Y →L[ℝ] E) (C : ℝ) (hc : 0 ≤ C)
    (hj : ∀ x, ‖f (J x)‖ ≤ C * ‖x‖) (hb : ∀ y, ‖B y‖ ≤ ‖y‖)
    (he : ∀ x, B (J x) = x) : CostUpper E C := by
  let e : Y ≃ₗ[ℝ] Z :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      map_add' := hf, map_smul' := hf' }
  have hr (z : Z) : ‖B (e.symm z)‖ ≤ ‖z‖ :=
    (hb _).trans ((hl _).trans_eq (congrArg norm (e.apply_symm_apply z)))
  let T := (e.toLinearMap.comp J.toLinearMap).mkContinuous C hj
  let R := (B.toLinearMap.comp e.symm.toLinearMap).mkContinuous 1
    (fun z => (hr z).trans_eq (one_mul _).symm)
  refine of_maps hm T R C hc hj hr (fun x => ?_)
  change B (e.symm (e (J x))) = x
  rw [e.symm_apply_apply, he]

omit [CompleteSpace Y] in
private theorem of_subspace (S : Submodule ℝ (ι →ᵇ ℝ))
    (hcS : IsClosed (S : Set (ι →ᵇ ℝ))) (hab : ∀ x ∈ S, |x| ∈ S)
    (e : Y ≃ₗ[ℝ] S) (hl : ∀ y, ‖y‖ ≤ ‖e y‖)
    (J : E →L[ℝ] Y) (B : Y →L[ℝ] E) (C : ℝ) (hc : 0 ≤ C)
    (hj : ∀ x, ‖e (J x)‖ ≤ C * ‖x‖) (hb : ∀ y, ‖B y‖ ≤ ‖y‖)
    (he : ∀ x, B (J x) = x) : CostUpper E C := by
  let : CompleteSpace S := IsClosed.completeSpace_coe (hs := hcS)
  let l : Lattice S := by
    refine Subtype.lattice (P := fun x => x ∈ S) ?_ ?_
    · intro x y hx hy
      rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
      exact S.smul_mem _ (S.add_mem (S.add_mem hx hy) (hab _ (S.sub_mem hy hx)))
    · intro x y hx hy
      rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
      exact S.smul_mem _ (S.sub_mem (S.add_mem hx hy) (hab _ (S.sub_mem hy hx)))
  let o : IsOrderedAddMonoid S := {
    add_le_add_left := fun _ _ h z i => add_le_add_left (h i) (z.val i)
    add_le_add_right := fun _ _ h z i => add_le_add_right (h i) (z.val i) }
  let p : PosSMulMono ℝ S := {
    smul_le_smul_of_nonneg_left := fun _ hr x y h i =>
      mul_le_mul_of_nonneg_left (show x.val i ≤ y.val i from h i) hr }
  let w : HasSolidNorm S := {
    solid := fun x y h => norm_le_norm_of_abs_le_abs (α := ι →ᵇ ℝ)
      (show |x.val| ≤ |y.val| from h) }
  have hm : IsAMSpace S := by
    intro x y hx hy
    refine le_antisymm ?_ (max_le ?_ ?_)
    · change ‖(x ⊔ y : S).val‖ ≤ _
      apply (BoundedContinuousFunction.norm_le (le_max_of_le_left (norm_nonneg x))).mpr
      intro i
      change ‖max (x.val i) (y.val i)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (show 0 ≤ x.val i from hx i))]
      exact max_le_max ((Real.le_norm_self _).trans (x.val.norm_coe_le_norm i))
        ((Real.le_norm_self _).trans (y.val.norm_coe_le_norm i))
    · apply norm_le_norm_of_abs_le_abs
      rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans le_sup_left)]
      exact le_sup_left
    · apply norm_le_norm_of_abs_le_abs
      rw [abs_of_nonneg hy,abs_of_nonneg (hy.trans le_sup_right)]
      exact le_sup_right
  exact @of_equiv E Y _ _ _ _ S _ _ _ l o p w hm (fun y => e y) (fun z => e.symm z)
    (map_add e) (map_smul e) e.apply_symm_apply e.symm_apply_apply hl J B C hc hj hb he

theorem of_range [Lattice Y] (A : Y →L[ℝ] (ι →ᵇ ℝ))
    (ha : ∀ y, A |y| = |A y|) (hl : ∀ y, ‖y‖ ≤ ‖A y‖)
    (J : E →L[ℝ] Y) (B : Y →L[ℝ] E) (C : ℝ) (hc : 0 ≤ C)
    (hj : ∀ x, ‖A (J x)‖ ≤ C * ‖x‖) (hb : ∀ y, ‖B y‖ ≤ ‖y‖)
    (he : ∀ x, B (J x) = x) : CostUpper E C := by
  let S := A.toLinearMap.range
  have hal : AntilipschitzWith 1 A :=
    A.antilipschitz_of_bound (fun y => by simpa using hl y)
  have hcS : IsClosed (S : Set (ι →ᵇ ℝ)) := hal.isClosed_range A.uniformContinuous
  have hab (x : ι →ᵇ ℝ) (hx : x ∈ S) : |x| ∈ S := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨|y|,ha y⟩
  let e : Y ≃ₗ[ℝ] S := LinearEquiv.ofInjective A.toLinearMap hal.injective
  have hl' : ∀ y, ‖y‖ ≤ ‖e y‖ := hl
  have hj' : ∀ x, ‖e (J x)‖ ≤ C * ‖x‖ := hj
  exact of_subspace S hcS hab e hl' J B C hc hj' hb he


/-- A uniformly bounded family of lattice homomorphisms gives a closed
AM-space model when its supremum dominates the original norm. -/
theorem of_samples [Lattice Y] {ι : Type} (f : ι → Y → ℝ)
    (hadd : ∀ i x y, f i (x + y) = f i x + f i y)
    (hsmul : ∀ i (a : ℝ) x, f i (a • x) = a * f i x)
    (habs : ∀ i x, f i |x| = |f i x|)
    (K : ℝ) (hk : 0 ≤ K) (hu : ∀ i y, |f i y| ≤ K * ‖y‖)
    (hl : ∀ y r, 0 ≤ r → (∀ i, |f i y| ≤ r) → ‖y‖ ≤ r)
    (J : E → Y) (B : Y → E)
    (hjadd : ∀ x y, J (x + y) = J x + J y) (hjsm : ∀ (c : ℝ) x, J (c • x) = c • J x)
    (hbadd : ∀ x y, B (x + y) = B x + B y) (hbsm : ∀ (c : ℝ) x, B (c • x) = c • B x)
    (C : ℝ) (hc : 0 ≤ C)
    (hj : ∀ x i, |f i (J x)| ≤ C * ‖x‖) (hb : ∀ y, ‖B y‖ ≤ ‖y‖)
    (he : ∀ x, B (J x) = x) : CostUpper E C := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let L : Y →ₗ[ℝ] (ι →ᵇ ℝ) :=
    { toFun := fun y => BoundedContinuousFunction.ofNormedAddCommGroup (fun i => f i y)
        continuous_of_discreteTopology (K * ‖y‖) (fun i => (Real.norm_eq_abs _).trans_le (hu i y))
      map_add' := fun x y => BoundedContinuousFunction.ext (fun i => hadd i x y)
      map_smul' := fun c x => BoundedContinuousFunction.ext (fun i => hsmul i c x) }
  let A := L.mkContinuous K (fun y => (BoundedContinuousFunction.norm_le (by positivity)).mpr
    (fun i => (Real.norm_eq_abs _).trans_le (hu i y)))
  let T : E →ₗ[ℝ] Y := {toFun := J, map_add' := hjadd, map_smul' := hjsm}
  let R : Y →ₗ[ℝ] E := {toFun := B, map_add' := hbadd, map_smul' := hbsm}
  refine of_range A (fun y => BoundedContinuousFunction.ext (fun i => habs i y))
    (fun y => hl y _ (norm_nonneg _) ?_)
    (T.mkContinuous C (fun x => hl (J x) _ (by positivity) (hj x)))
    (R.mkContinuous 1 (fun y => (hb y).trans_eq (one_mul _).symm)) C hc ?_ hb he
  · intro i
    exact (Real.norm_eq_abs _).ge.trans ((A y).norm_coe_le_norm i)
  intro x
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr
    (fun i => (Real.norm_eq_abs _).trans_le (hj x i))

end Upper
end BL.Q1
end
