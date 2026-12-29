import Lean_Code.CM.General.Functional

/-! # Fixed-input evaluation on arbitrary Banach presentations

A bounded combination of dominated outputs has K-functional bounded by
the ℓ¹ mass times the K-functional of the input. A closed subspace of
triples together with a coefficient family records the action on that
combination. Open mapping for the coefficient projection gives one
bound for all single outputs.
-/

open Filter Topology Set
open scoped ENNReal Classical
noncomputable section
namespace BL.CM

variable {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : A →L[ℝ] E} {j : B →L[ℝ] E}

namespace General

abbrev Ball (i : A →L[ℝ] E) (j : B →L[ℝ] E) (x : E) :=
  {y : E // ∀ t : ℝ, 0 < t → KGeneral i j t y ≤ KGeneral i j t x}

abbrev Coeff (i : A →L[ℝ] E) (j : B →L[ℝ] E) (x : E) :=
  ↥(lp (fun _ : Ball i j x => ℝ) 1)

variable {x : E} (hs : SpansSum i j)

private theorem mass (a : Coeff i j x) : HasSum (fun y => ‖a y‖) ‖a‖ := by
  simpa using lp.hasSum_norm (by simp : 0 < (1:ℝ≥0∞).toReal) a

include hs in
private theorem finiteSum (a : Coeff i j x) {t : ℝ} (ht : 0 < t) (s : Finset (Ball i j x)) :
    KGeneral i j t (∑ y ∈ s, a y • y.val) ≤ (∑ y ∈ s, ‖a y‖) * KGeneral i j t x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,zero_mul]
    exact (zero (i := i.toLinearMap) (j := j.toLinearMap) hs ht).le
  | @insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, add_mul]
    exact (add (i := i.toLinearMap) (j := j.toLinearMap) hs ht _ _).trans (add_le_add
      ((scale (i := i.toLinearMap) (j := j.toLinearMap) hs ht _ _).trans
        (mul_le_mul_of_nonneg_left (y.property t ht) (norm_nonneg _))) ih)

include hs in
private theorem size (y : Ball i j x) :
    ‖y.val‖ ≤ (1 + ‖i‖ + ‖j‖) * KGeneral i j 1 x :=
  (norm_le hs _).trans (mul_le_mul_of_nonneg_left (y.property _ zero_lt_one) (by positivity))

section Sums

variable [CompleteSpace E]

include hs in
private theorem summable (a : Coeff i j x) : Summable (fun y : Ball i j x => a y • y.val) :=
  Summable.of_norm_bounded ((mass a).mul_right ((1 + ‖i‖ + ‖j‖) * KGeneral i j 1 x)).summable
    fun y => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (size hs y) (norm_nonneg _)

include hs in
private theorem sum_bound [CompleteSpace A] [CompleteSpace B]
    (a : Coeff i j x) {t : ℝ} (ht : 0 < t) :
    KGeneral i j t (∑' y : Ball i j x, a y • y.val) ≤ ‖a‖ * KGeneral i j t x := by
  obtain ⟨C,_,hb⟩ := norm_bound hs
  let z := ∑' y : Ball i j x, a y • y.val
  let S (s : Finset (Ball i j x)) := ∑ y ∈ s, a y • y.val
  have ha : Tendsto S atTop (𝓝 z) := (summable hs a).hasSum
  have he : Tendsto (fun s => max 1 t * C * ‖z - S s‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := z)).sub ha).norm.const_mul (max 1 t * C)
  have hc : Tendsto (fun s : Finset (Ball i j x) =>
      (∑ y ∈ s, ‖a y‖) * KGeneral i j t x) atTop (𝓝 (‖a‖ * KGeneral i j t x)) := by
    simpa only [Finset.sum_mul] using! (mass a).mul_right (KGeneral i j t x)
  have H := he.add hc
  rw [zero_add] at H
  apply ge_of_tendsto H
  refine Eventually.of_forall fun s => ?_
  have h := add (i := i.toLinearMap) (j := j.toLinearMap) hs ht (z - S s) (S s)
  rw [sub_add_cancel] at h
  refine h.trans (add_le_add ?_ (finiteSum hs a ht s))
  rw [mul_assoc]
  exact (compare (i := i.toLinearMap) (j := j.toLinearMap) hs ht _).2.trans
    (mul_le_mul_of_nonneg_left (hb _) (by positivity))

private def synth (hs : SpansSum i j) (x : E) : Coeff i j x →L[ℝ] E :=
  LinearMap.mkContinuous
    ({toFun := fun a => ∑' y : Ball i j x, a y • y.val
      map_add' := by
        intro a b
        simp only [lp.coeFn_add,Pi.add_apply,add_smul]
        exact (summable hs a).tsum_add (summable hs b)
      map_smul' := by
        intro c a
        simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
        exact (summable hs a).tsum_const_smul c} : Coeff i j x →ₗ[ℝ] E)
    ((1 + ‖i‖ + ‖j‖) * KGeneral i j 1 x) (fun a => by
      let M := (1 + ‖i‖ + ‖j‖) * KGeneral i j 1 x
      have ha := ((mass a).mul_right M).summable
      have hu (y : Ball i j x) : ‖a y • y.val‖ ≤ ‖a y‖ * M := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (size hs y) (norm_nonneg _)
      have hsum : Summable (fun y : Ball i j x => ‖a y • y.val‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu ha
      exact (norm_tsum_le_tsum_norm hsum).trans
        ((hsum.tsum_le_tsum hu ha).trans_eq (((mass a).mul_right M).tsum_eq.trans (mul_comm ..))))

include hs in
private theorem synth_single (y : Ball i j x) :
    synth hs x (lp.single 1 y 1) = y.val := by
  change (∑' u : Ball i j x, (lp.single (E := fun _ => ℝ) 1 y 1) u • u.val) = y.val
  rw [tsum_eq_single y,lp.single_apply_self,one_smul]
  intro u hu
  rw [lp.single_apply_ne _ _ _ hu,zero_smul]

end Sums

section Graph
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private abbrev Product (A B E Z : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (((A →L[ℝ] A) × (B →L[ℝ] B)) × (E →L[ℝ] E)) × Z

private def graph (i : A →L[ℝ] E) (j : B →L[ℝ] E) (x : E) (L : Z →L[ℝ] E) :
    Submodule ℝ (Product A B E Z) where
  carrier := {p | SendsGeneral i j x (L p.2) p.1.1.1 p.1.1.2 p.1.2}
  zero_mem' := by simp [SendsGeneral]
  add_mem' := by
    rintro ⟨⟨⟨U,V⟩,T⟩,a⟩ ⟨⟨⟨U',V'⟩,T'⟩,a'⟩ ⟨hu,hv,ht⟩ ⟨hu',hv',ht'⟩
    dsimp only at hu hv ht hu' hv' ht'
    simp [SendsGeneral,hu,hv,ht,hu',hv',ht']
  smul_mem' := by
    rintro c ⟨⟨⟨U,V⟩,T⟩,a⟩ ⟨hu,hv,ht⟩
    dsimp only at hu hv ht
    simp [SendsGeneral,hu,hv,ht]

private theorem graph_closed (i : A →L[ℝ] E) (j : B →L[ℝ] E) (x : E) (L : Z →L[ℝ] E) :
    IsClosed (graph i j x L : Set (Product A B E Z)) := by
  change IsClosed {p : Product A B E Z | (∀ u, p.1.2 (i u) = i (p.1.1.1 u)) ∧
    (∀ v, p.1.2 (j v) = j (p.1.1.2 v)) ∧ p.1.2 x = L p.2}
  rw [ofPred_and,ofPred_forall,ofPred_and,ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop)))

private theorem liftBound [CompleteSpace A] [CompleteSpace B] [CompleteSpace E] [CompleteSpace Z]
    (L : Z →L[ℝ] E) (h : ∀ a : Z, ∃ U V, ∃ T : E →L[ℝ] E, SendsGeneral i j x (L a) U V T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Z, ∃ U V, ∃ T : E →L[ℝ] E,
      SendsGeneral i j x (L a) U V T ∧ max ‖U‖ ‖V‖ ≤ C * ‖a‖ := by
  let G := graph i j x L
  let _ : CompleteSpace G := IsClosed.completeSpace_coe (hs := graph_closed i j x L)
  let P : G →L[ℝ] Z := (ContinuousLinearMap.snd ℝ _ _).comp G.subtypeL
  have hp : Function.Surjective P := by
    intro a
    obtain ⟨U,V,T,hUV⟩ := h a
    exact ⟨⟨(((U,V),T),a),hUV⟩,rfl⟩
  obtain ⟨C,hC,hb⟩ :=
    ContinuousLinearMap.exists_preimage_norm_le (E := ↥G) (F := Z)
      (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) P hp
  refine ⟨C,hC,fun a => ?_⟩
  obtain ⟨z,hz,hb'⟩ := hb a
  refine ⟨z.val.1.1.1,z.val.1.1.2,z.val.1.2,?_,
    (norm_fst_le z.val.1).trans ((norm_fst_le z.val).trans hb')⟩
  rw [← hz]
  exact z.property

end Graph
end General

open General

/-- For any real Banach presentation the Calderón property gives a cost
bound with x fixed. Neither endpoint has to contain the other one.
In fact the open mapping argument also works for jointly surjective
endpoint maps with kernels. -/
theorem fixedInputGeneral [CompleteSpace A] [CompleteSpace B] [CompleteSpace E]
    (i : A →L[ℝ] E) (j : B →L[ℝ] E) (hs : SpansSum i j)
    (hcal : ∀ x y : E, (∀ t : ℝ, 0 < t → KGeneral i j t y ≤ KGeneral i j t x) →
      ∃ U V, ∃ T : E →L[ℝ] E, SendsGeneral i j x y U V T)
    (x : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : E, (∀ t : ℝ, 0 < t → KGeneral i j t y ≤ KGeneral i j t x) →
      ∃ U V, ∃ T : E →L[ℝ] E, SendsGeneral i j x y U V T ∧ max ‖U‖ ‖V‖ ≤ C := by
  have hh (a : Coeff i j x) : ∃ U V, ∃ T : E →L[ℝ] E,
      SendsGeneral i j x (synth hs x a) U V T := by
    let r := ‖a‖ + 1
    have hr : 0 < r := by unfold r; positivity
    have hb (t : ℝ) (ht : 0 < t) :
        KGeneral i j t (r⁻¹ • synth hs x a) ≤ KGeneral i j t x := by
      refine (scale (i := i.toLinearMap) (j := j.toLinearMap) hs ht _ _).trans ?_
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
      exact (sum_bound hs a ht).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (nonneg hs ht _))
    obtain ⟨U,V,T,hu,hv,hT⟩ := hcal x _ hb
    exact ⟨r • U,r • V,r • T,fun u => by simp [hu],fun v => by simp [hv],
      by simp [hT,hr.ne']⟩
  obtain ⟨C,hC,h⟩ := liftBound (synth hs x) hh
  refine ⟨C,hC,fun y hy => ?_⟩
  let b : Ball i j x := ⟨y,hy⟩
  obtain ⟨U,V,T,hUV,hb⟩ := h (lp.single 1 b 1)
  rw [synth_single] at hUV
  rw [lp.norm_single (by norm_num),norm_one,mul_one] at hb
  exact ⟨U,V,T,hUV,hb⟩

end BL.CM
