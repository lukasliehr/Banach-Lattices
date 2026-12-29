import Lean_Code.CM.Basic

/-! # The K-functional on an arbitrary algebraic sum

Decompositions are taken in an ambient additive group, independently of
any topology there. A Banach presentation will supply the outer norm and
the open mapping theorem will compare it to the decomposition costs.
-/

open Filter Topology Set
noncomputable section
namespace BL.CM

variable {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]

/-- Joint surjectivity of the endpoint maps. -/
def SpansSum {E : Type*} [Add E] (i : A → E) (j : B → E) : Prop :=
  ∀ x : E, ∃ a b, i a + j b = x

/-- Decomposition costs at parameter t. -/
def Costs {E : Type*} [Add E] (i : A → E) (j : B → E) (t : ℝ) (x : E) : Set ℝ :=
  {c | ∃ a b, i a + j b = x ∧ ‖a‖ + t * ‖b‖ = c}

def KGeneral {E : Type*} [Add E] (i : A → E) (j : B → E) (t : ℝ) (x : E) : ℝ :=
  sInf (Costs i j t x)

variable [NormedSpace ℝ A] [NormedSpace ℝ B]

/-- The two endpoint operators intertwine with the action on the sum.
The type of the last map can be specialized to either linear or bounded
linear maps, with the latter appropriate to a Banach presentation. -/
def SendsGeneral {E : Type*} (i : A → E) (j : B → E) (x y : E)
    (U : A →L[ℝ] A) (V : B →L[ℝ] B) (T : E → E) : Prop :=
  (∀ a, T (i a) = i (U a)) ∧ (∀ b, T (j b) = j (V b)) ∧ T x = y

namespace General

section Costs
variable {E : Type*} [Add E] {i : A → E} {j : B → E} {t : ℝ} {x : E}

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
theorem nonempty (hs : SpansSum i j) (t : ℝ) (x : E) : (Costs i j t x).Nonempty := by
  obtain ⟨a,b,he⟩ := hs x
  exact ⟨_,a,b,he,rfl⟩

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
theorem lower (hs : SpansSum i j) {c : ℝ}
    (h : ∀ a b, i a + j b = x → c ≤ ‖a‖ + t * ‖b‖) : c ≤ KGeneral i j t x := by
  apply le_csInf (nonempty hs t x)
  rintro _ ⟨a,b,he,rfl⟩
  exact h a b he

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
theorem nonneg (hs : SpansSum i j) (ht : 0 < t) (x : E) : 0 ≤ KGeneral i j t x :=
  lower hs fun _ _ _ => add_nonneg (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _))

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
theorem upper (ht : 0 < t) {a : A} {b : B} (he : i a + j b = x) :
    KGeneral i j t x ≤ ‖a‖ + t * ‖b‖ := by
  refine csInf_le ⟨0,?_⟩ ⟨a,b,he,rfl⟩
  rintro _ ⟨a,b,_,rfl⟩
  exact add_nonneg (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _))

omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
theorem approx (hs : SpansSum i j) {c : ℝ} (h : KGeneral i j t x < c) :
    ∃ a b, i a + j b = x ∧ ‖a‖ + t * ‖b‖ < c := by
  obtain ⟨_,⟨a,b,he,rfl⟩,h'⟩ := exists_lt_of_csInf_lt (nonempty hs _ _) h
  exact ⟨a,b,he,h'⟩

end Costs

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {i : A →ₗ[ℝ] E} {j : B →ₗ[ℝ] E} {t : ℝ}

theorem zero (hs : SpansSum i j) (ht : 0 < t) : KGeneral i j t 0 = 0 := by
  refine le_antisymm ?_ (nonneg hs ht _)
  simpa only [norm_zero,mul_zero,add_zero] using
    (upper (i := i) (j := j) (a := 0) (b := 0) (x := 0) ht (by simp))

theorem add (hs : SpansSum i j) (ht : 0 < t) (x y : E) :
    KGeneral i j t (x+y) ≤ KGeneral i j t x + KGeneral i j t y := by
  rw [← sub_le_iff_le_add]
  apply lower hs
  rintro a b rfl
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply lower hs
  rintro c d rfl
  rw [sub_le_iff_le_add']
  refine (upper (i := i) (j := j) (a := a+c) (b := b+d) ht ?_).trans ?_
  · rw [map_add,map_add,add_add_add_comm]
  linarith [norm_add_le a c,mul_le_mul_of_nonneg_left (norm_add_le b d) ht.le]

theorem scale (hs : SpansSum i j) (ht : 0 < t) (x : E) (c : ℝ) :
    KGeneral i j t (c • x) ≤ ‖c‖ * KGeneral i j t x := by
  by_cases hc : c = 0
  · subst c; simp [zero hs ht]
  have hp := norm_pos_iff.mpr hc
  rw [← div_le_iff₀' hp]
  apply lower hs
  rintro a b rfl
  rw [div_le_iff₀' hp]
  refine (upper (i := i) (j := j) (a := c • a) (b := c • b) ht ?_).trans ?_
  · rw [map_smul,map_smul,smul_add]
  rw [norm_smul,norm_smul]
  exact le_of_eq (by ring)

theorem hom (hs : SpansSum i j) (ht : 0 < t) (x : E) (c : ℝ) :
    KGeneral i j t (c • x) = ‖c‖ * KGeneral i j t x := by
  refine le_antisymm (scale hs ht x c) ?_
  by_cases hc : c = 0
  · simp [hc,zero hs ht]
  have h := scale hs ht (c • x) c⁻¹
  rw [inv_smul_smul₀ hc,norm_inv,le_inv_mul_iff₀ (norm_pos_iff.mpr hc)] at h
  exact h

theorem compare (hs : SpansSum i j) (ht : 0 < t) (x : E) :
    min 1 t * KGeneral i j 1 x ≤ KGeneral i j t x ∧
    KGeneral i j t x ≤ max 1 t * KGeneral i j 1 x := by
  constructor
  · apply lower hs
    intro a b he
    have hu := upper zero_lt_one he
    rw [one_mul] at hu
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ min 1 t)).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hm : 0 < max 1 t := lt_max_of_lt_left zero_lt_one
  rw [← div_le_iff₀' hm]
  apply lower hs
  intro a b he
  rw [div_le_iff₀' hm,one_mul,mul_add]
  exact (upper ht he).trans (add_le_add
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem transform {F : Type*} [AddCommGroup F] [Module ℝ F] {A' B' : Type*}
    [NormedAddCommGroup A'] [NormedAddCommGroup B'] [NormedSpace ℝ A'] [NormedSpace ℝ B']
    {i' : A' →ₗ[ℝ] F} {j' : B' →ₗ[ℝ] F} (hs : SpansSum i j) (ht : 0 < t)
    (T : E →ₗ[ℝ] F) (U : A →L[ℝ] A') (V : B →L[ℝ] B')
    (hu : ∀ a, T (i a) = i' (U a)) (hv : ∀ b, T (j b) = j' (V b))
    {C : ℝ} (hc : 0 ≤ C) (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) (x : E) :
    KGeneral i' j' t (T x) ≤ C * KGeneral i j t x := by
  rcases hc.eq_or_lt with he|hc
  · subst C
    obtain ⟨a,b,rfl⟩ := hs x
    have hu0 := norm_le_zero_iff.mp hU
    have hv0 := norm_le_zero_iff.mp hV
    rw [map_add,hu,hv,hu0,hv0,zero_mul]
    simpa using (upper (i := i') (j := j') (a := 0) (b := 0)
      (x := i' 0 + j' 0) ht rfl)
  rw [← div_le_iff₀' hc]
  apply lower hs
  rintro a b rfl
  rw [div_le_iff₀' hc,map_add,hu,hv]
  refine (upper (i := i') (j := j') ht rfl).trans ?_
  rw [mul_add,mul_left_comm C t]
  exact add_le_add (U.le_of_opNorm_le hU _)
    (mul_le_mul_of_nonneg_left (V.le_of_opNorm_le hV _) ht.le)

end Algebra

section Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : A →L[ℝ] E} {j : B →L[ℝ] E}

theorem norm_le (hs : SpansSum i j) (x : E) :
    ‖x‖ ≤ (1 + ‖i‖ + ‖j‖) * KGeneral i j 1 x := by
  have hc : 0 < 1 + ‖i‖ + ‖j‖ := by positivity
  rw [← div_le_iff₀' hc]
  apply lower hs
  rintro a b rfl
  rw [div_le_iff₀' hc,one_mul,mul_add]
  exact (norm_add_le ..).trans (add_le_add
    (i.le_of_opNorm_le (by linarith [norm_nonneg j] : ‖i‖ ≤ 1 + ‖i‖ + ‖j‖) a)
    (j.le_of_opNorm_le (by linarith [norm_nonneg i] : ‖j‖ ≤ 1 + ‖i‖ + ‖j‖) b))

theorem norm_bound [CompleteSpace A] [CompleteSpace B] [CompleteSpace E]
    (hs : SpansSum i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, KGeneral i j 1 x ≤ C * ‖x‖ := by
  have hz : Function.Surjective (i.coprod j) := by
    intro x
    obtain ⟨a,b,he⟩ := hs x
    exact ⟨(a,b),he⟩
  obtain ⟨c,hc,h⟩ := (i.coprod j).exists_preimage_norm_le hz
  refine ⟨2*c,by positivity,fun x => ?_⟩
  obtain ⟨p,hp,hb⟩ := h x
  have he : i p.1 + j p.2 = x := hp
  exact (upper zero_lt_one he).trans (by
    linarith [(norm_fst_le p).trans hb,(norm_snd_le p).trans hb])

end Topology

section Nested
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem nested (i : A →L[ℝ] E) (t : ℝ) (x : E) :
    KGeneral i (ContinuousLinearMap.id ℝ E) t x = K i t x := by
  unfold KGeneral K
  congr 1
  ext c
  constructor
  · rintro ⟨a,b,h,rfl⟩
    change i a + b = x at h
    exact ⟨a, by simp only [← h,add_sub_cancel_left]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,x - i a,add_sub_cancel ..,rfl⟩

end Nested

end General
end BL.CM
