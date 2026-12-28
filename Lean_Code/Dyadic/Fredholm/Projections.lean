import Lean_Code.Dyadic.Fredholm.Sums

/-!
# Relative index of a pair of projections

An additive class of operators is enough here. We require the left ideal
property and Fredholmness with index zero of the identity plus a member.
Right multiplication is only required for the specified projections.
-/

open Module ContinuousLinearMap
noncomputable section

namespace BL.Q3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Inessential (S : (E →L[ℝ] E) → Prop) : Prop where
  add {A B} : S A → S B → S (A + B)
  neg {A} : S A → S (-A)
  left (A : E →L[ℝ] E) {B} : S B → S (A.comp B)
  perturb {A} : S A → IndexZero (ContinuousLinearMap.id ℝ E + A)

structure ProjectionPair (S : (E →L[ℝ] E) → Prop) (P Q : E →L[ℝ] E) : Prop where
  first : IsIdempotentElem P
  second : IsIdempotentElem Q
  diff : S (P - Q)
  stable : ∀ {T}, S T → S (T.comp P)

def between (P Q : E →L[ℝ] E) : Q.range →L[ℝ] P.range :=
  P.rangeRestrict.comp Q.range.subtypeL

def relativeIndex (P Q : E →L[ℝ] E) : ℤ := fredholmIndex (between P Q)

variable {S : (E →L[ℝ] E) → Prop} {P Q : E →L[ℝ] E}

theorem projection_fix (h : IsIdempotentElem P) (x : P.range) : P x = x.val := by
  rcases x with ⟨_,x,rfl⟩
  exact DFunLike.congr_fun h.eq x

theorem Inessential.sub (hs : Inessential S) {A B} (h : S A) (h' : S B) : S (A-B) := by
  rw [sub_eq_add_neg]
  exact hs.add h (hs.neg h')

theorem Inessential.subtract (hs : Inessential S) (h : S P) :
    IndexZero (ContinuousLinearMap.id ℝ E - P) := by
  rw [sub_eq_add_neg]
  exact hs.perturb (hs.neg h)

/-- Every projection in the class has finite rank. -/
theorem Inessential.projection_finite (hs : Inessential S) (h : S P)
    (hp : IsIdempotentElem P) : FiniteDimensional ℝ P.range := by
  let _ := (hs.subtract h).1.finite_ker
  apply Submodule.finiteDimensional_of_le
    (S₂ := (ContinuousLinearMap.id ℝ E - P).ker)
  intro x hx
  change x - P x = 0
  exact sub_eq_zero.mpr (projection_fix hp ⟨x,hx⟩).symm

/-- A perturbation of a projection is idempotent modulo the class. -/
theorem Inessential.defect (hs : Inessential S) (hp : IsIdempotentElem P)
    (h : S (P-Q)) (hstable : ∀ {T}, S T → S (T.comp P)) :
    S (Q.comp Q - Q) := by
  have he : Q.comp Q - Q = (P-Q) - (Q.comp (P-Q) + (P-Q).comp P) := by
    ext x
    change Q (Q x) - Q x = P x - Q x - (Q (P x - Q x) + (P (P x) - Q (P x)))
    rw [map_sub,show P (P x) = P x from DFunLike.congr_fun hp.eq x]
    abel
  rw [he]
  exact hs.sub h (hs.add (hs.left Q h) (hstable h))

theorem ProjectionPair.root_defect (h : ProjectionPair S P Q) (hs : Inessential S)
    (hp : P = ContinuousLinearMap.id ℝ E) (hne : Q ≠ ContinuousLinearMap.id ℝ E) :
    0 < finrank ℝ (E ⧸ Q.range) := by
  have hz : IndexZero Q := by
    have hv := hs.subtract h.diff
    rwa [hp,sub_sub_cancel] at hv
  let _ := hz.1.finite_coker
  have hn : Q.range ≠ ⊤ := by
    intro he
    apply hne
    ext x
    exact projection_fix h.second ⟨x,by rw [he]; exact Submodule.mem_top⟩
  let _ : Nontrivial (E ⧸ Q.range) := Submodule.Quotient.nontrivial_iff.mpr hn
  exact finrank_pos

theorem ProjectionPair.symm (h : ProjectionPair S P Q) (hs : Inessential S) :
    ProjectionPair S Q P := by
  have hn : S (Q-P) := by simpa only [neg_sub] using hs.neg h.diff
  refine ⟨h.second,h.first,hn,?_⟩
  intro T ht
  have he : T.comp Q = T.comp P + T.comp (Q-P) := by
    ext x
    change T (Q x) = T (P x) + T (Q x - P x)
    rw [map_sub]
    abel
  rw [he]
  exact hs.add (h.stable ht) (hs.left T hn)

variable [CompleteSpace E]

/-- Passing from an extension by the identity to the original operator. -/
theorem index_zero_on_summand (hq : IsIdempotentElem Q) (A : Q.range →L[ℝ] Q.range)
    {T : E →L[ℝ] E} (ht : IndexZero T)
    (hform : ∀ (x : Q.range) (z : Q.ker), T (x.val + z.val) = (A x).val + z.val) :
    IndexZero A := by
  let _ := hq.isClosed_range.completeSpace_coe
  let _ := Q.isClosed_ker.completeSpace_coe
  let D := Q.range.prodEquivOfIsTopCompl Q.ker hq.isTopCompl
  have h := (index_of_equiv D.symm).comp (ht.comp (index_of_equiv D))
  have he : D.symm.toContinuousLinearMap.comp (T.comp D.toContinuousLinearMap) =
      A.prodMap (ContinuousLinearMap.id ℝ Q.ker) := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,z⟩
    apply D.injective
    change D (D.symm (T (D (x,z)))) = D (A x,z)
    rw [D.apply_symm_apply]
    exact hform x z
  rw [he] at h
  exact zero_of_extension h

theorem ProjectionPair.product (h : ProjectionPair S P Q) (hs : Inessential S) :
    IndexZero ((between P Q).comp (between Q P)) := by
  have hp := h.first
  have hT := hs.perturb (hs.left P (h.stable (h.symm hs).diff))
  apply index_zero_on_summand hp _ hT
  intro x z
  have hx := projection_fix hp x
  have hz : P z = 0 := z.property
  change x.val + z.val + P (Q (P (x.val + z.val)) - P (P (x.val + z.val))) =
    P (Q x.val) + z.val
  rw [map_add,hx,hz,add_zero,hx,map_sub,hx]
  abel

theorem ProjectionPair.indices (h : ProjectionPair S P Q) (hs : Inessential S) :
    (between P Q).IsFredholm ∧ (between Q P).IsFredholm ∧
      relativeIndex P Q = -relativeIndex Q P := by
  let _ := h.first.isClosed_range.completeSpace_coe
  let _ := h.second.isClosed_range.completeSpace_coe
  exact opposite_indices ((h.symm hs).product hs) (h.product hs)

theorem ProjectionPair.root (h : ProjectionPair S P Q) (hs : Inessential S)
    (hp : P = ContinuousLinearMap.id ℝ E) :
    relativeIndex P Q = -(finrank ℝ (E ⧸ Q.range) : ℤ) := by
  let _ := h.first.isClosed_range.completeSpace_coe
  have hi : Function.Injective P.range.subtypeL := Subtype.val_injective
  have he : P.range.subtypeL.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨⟨x,x,by rw [hp]; rfl⟩,rfl⟩
  let e := ContinuousLinearEquiv.ofBijective P.range.subtypeL (LinearMap.ker_eq_bot.mpr hi) he
  have hc : e.toContinuousLinearMap.comp (between P Q) = Q.range.subtypeL := by
    ext x
    change P x.val = x.val
    rw [hp]
    rfl
  have hi' := (products (h.indices hs).1 (index_of_equiv e).1).2
  rw [hc,(index_of_equiv e).2,zero_add] at hi'
  exact hi'.symm.trans (inclusion_index Q.range)

/-- A negative relative index supplies a normalized vector supported by
the first projection and annihilated by the second. -/
theorem ProjectionPair.unit (h : ProjectionPair S P Q) (hs : Inessential S)
    (hn : relativeIndex P Q < 0) :
    ∃ x : E, ‖x‖ = 1 ∧ P x = x ∧ Q x = 0 := by
  rw [(h.indices hs).2.2,neg_lt_zero] at hn
  obtain ⟨x,hx,hq⟩ := index_positive_kernel (A := between Q P) hn
  have hne : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have he : Q x.val = 0 := congrArg Subtype.val hq
  refine ⟨‖x.val‖⁻¹ • x.val,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [map_smul,projection_fix h.first x]
  · rw [map_smul,he,smul_zero]

end BL.Q3
