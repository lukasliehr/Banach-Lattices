import Lean_Code.Core.Order
import Lean_Code.Attainment.Scalar
import Lean_Code.Attainment.Geometry

/-!
# The local obstruction for almost contractive complementation

A finite set of scalar tests suffices by compactness. Riesz decomposition
then selects one positive piece on which each test has a prescribed sign
or small amplitude. Separating a closed cone gives a positive functional
which reads the inequalities on this piece simultaneously.
-/

namespace BL.R7

open Finset Filter Topology
open scoped Pointwise

noncomputable section

section Pieces

variable {L : Type*} [NormedAddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]

/-- When two negative parts are disjoint from a positive vector, the
negative part of the sum is disjoint from it as well. -/
private lemma add_compatible {p x y : L} (hp : 0 ≤ p)
    (hx : x⁻ ⊓ p ≤ 0) (hy : y⁻ ⊓ p ≤ 0) :
    (x + y)⁻ ⊓ p ≤ 0 := by
  have hadd : (x + y)⁻ ≤ x⁻ + y⁻ := by
    rw [negPart_def, neg_add]
    exact sup_le (add_le_add (neg_le_negPart x) (neg_le_negPart y))
      (add_nonneg (negPart_nonneg _) (negPart_nonneg _))
  have hm : (x + y)⁻ ⊓ p ∈ Set.Icc 0 (x⁻ + y⁻) :=
    ⟨le_inf (negPart_nonneg _) hp, inf_le_left.trans hadd⟩
  rw [← BL.interval_sum_pos (negPart_nonneg x) (negPart_nonneg y)] at hm
  obtain ⟨u, ⟨hu, hux⟩, v, ⟨hv, hvy⟩, heq⟩ := hm
  have huv : u + v ≤ p := heq.le.trans inf_le_right
  have hu₀ := (le_inf hux ((le_add_of_nonneg_right hv).trans huv)).trans hx
  have hv₀ := (le_inf hvy ((le_add_of_nonneg_left hu).trans huv)).trans hy
  rw [← heq]
  exact add_nonpos hu₀ hv₀

variable [NormedSpace ℝ L] [PosSMulMono ℝ L]

private lemma smul_compatible {p x : L} (hx : x⁻ ⊓ p ≤ 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : (r • x)⁻ ⊓ p ≤ 0 := by
  have h : (r • x)⁻ ≤ x⁻ := by
    rw [negPart_def, ← smul_neg]
    apply sup_le _ (negPart_nonneg _)
    exact (smul_le_smul_of_nonneg_left (neg_le_negPart x) hr).trans
      (smul_le_of_le_one_left (negPart_nonneg _) hr')
  exact (inf_le_inf_right _ h).trans hx

variable [HasSolidNorm L]

/-- Normalize a positive functional which detects the signs seen by a piece. -/
private lemma read_piece {p w : L} (hp : 0 ≤ p) (hne : p ≠ 0) (hw : p ≤ w) :
    ∃ f : L →L[ℝ] ℝ, Monotone f ∧ f w = 1 ∧ ∀ x : L, p ≤ x⁺ → 0 ≤ f x := by
  let C := {x : L | x⁻ ⊓ p ≤ 0}
  have hC : IsClosed C :=
    isClosed_le (continuous_negPart.inf continuous_const) continuous_const
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    exact add_compatible hp (smul_compatible hx ha (by linarith))
      (smul_compatible hy hb (by linarith))
  have hout : -p ∉ C := by
    change ¬ (-p)⁻ ⊓ p ≤ 0
    rw [negPart_neg, posPart_of_nonneg hp, inf_idem]
    exact fun h => hne (le_antisymm h hp)
  obtain ⟨g, t, hg, ht⟩ := geometric_hahn_banach_point_closed hconv hC hout
  have hz : (0 : L) ∈ C := by
    change (0 : L)⁻ ⊓ p ≤ 0
    simp
  have ht₀ := ht 0 hz
  rw [map_zero] at ht₀
  rw [map_neg] at hg
  have hgp : 0 < g p := by linarith
  have hnonneg : ∀ x ∈ C, 0 ≤ g x := by
    intro x hx
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (t / g x)
    have hnx : n • x ∈ C := by
      clear hn
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        rw [succ_nsmul]
        exact add_compatible hp ih hx
    have hu := ht _ hnx
    rw [map_nsmul, nsmul_eq_mul] at hu
    exact (not_lt_of_ge hu.le) ((div_lt_iff_of_neg hneg).mp hn)
  have hmono : Monotone g := by
    intro x y hxy
    have hm : y - x ∈ C := by
      change (y - x)⁻ ⊓ p ≤ 0
      rw [negPart_of_nonneg (sub_nonneg.mpr hxy)]
      exact inf_le_left
    simpa [map_sub] using hnonneg _ hm
  have hgw := hgp.trans_le (hmono hw)
  refine ⟨(g w)⁻¹ • g, ?_, ?_, ?_⟩
  · intro x y hxy
    exact mul_le_mul_of_nonneg_left (hmono hxy) (inv_nonneg.mpr hgw.le)
  · simp [hgw.ne']
  · intro x hx
    change 0 ≤ (g w)⁻¹ * g x
    apply mul_nonneg (inv_nonneg.mpr hgw.le)
    apply hnonneg
    change x⁻ ⊓ p ≤ 0
    rw [inf_comm]
    exact (inf_le_inf_right _ hx).trans (posPart_inf_negPart_eq_zero _).le


end Pieces

section Selection

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Lattice L] [IsOrderedAddMonoid L]

/-- At least one of the two pieces furnished by Riesz decomposition
is detected by the given linear functional. -/
private lemma select_two (F : L →L[ℝ] ℝ) {p a b : L}
    (hp : 0 ≤ p) (hFp : F p ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : p ≤ a + b) :
    ∃ r, 0 ≤ r ∧ r ≤ p ∧ F r ≠ 0 ∧ (r ≤ a ∨ r ≤ b) := by
  have hm : p ∈ Set.Icc 0 (a + b) := ⟨hp, h⟩
  rw [← BL.interval_sum_pos ha hb] at hm
  obtain ⟨u, ⟨hu, hua⟩, v, ⟨hv, hvb⟩, rfl⟩ := hm
  by_cases hFu : F u = 0
  · rw [map_add, hFu, zero_add] at hFp
    exact ⟨v, hv, le_add_of_nonneg_left hu, hFp, Or.inr hvb⟩
  · exact ⟨u, hu, le_add_of_nonneg_right hv, hFu, Or.inl hua⟩

omit [IsOrderedAddMonoid L] in
/-- Iterate a choice of smaller positive pieces while preserving all
previous inequalities. -/
private lemma select_all {ι : Type*} (F : L →L[ℝ] ℝ) (s : Finset ι) (P : ι → L → Prop)
    (mono : ∀ i q r, r ≤ q → P i q → P i r)
    {p : L} (hp : 0 ≤ p) (hFp : F p ≠ 0)
    (step : ∀ i q, 0 ≤ q → q ≤ p → F q ≠ 0 →
      ∃ r, 0 ≤ r ∧ r ≤ q ∧ F r ≠ 0 ∧ P i r) :
    ∃ q, 0 ≤ q ∧ q ≤ p ∧ F q ≠ 0 ∧ ∀ i ∈ s, P i q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, hp, le_rfl, hFp, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨q, hq, hqp, hFq, hPq⟩ := ih
    obtain ⟨r, hr, hrq, hFr, hPr⟩ := step a q hq hqp hFq
    refine ⟨r, hr, hrq.trans hqp, hFr, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hPr
    · exact mono i q r hrq (hPq _ hi)

omit [NormedSpace ℝ L] in
private lemma two_halves (z w : L) :
    (|z| - w)⁺ ≤ (z - w)⁺ + (-z - w)⁺ := by
  have ha := posPart_nonneg (z - w)
  have hb := posPart_nonneg (-z - w)
  rw [posPart_def, abs, sup_sub]
  exact sup_le (sup_le ((le_posPart (z - w)).trans (le_add_of_nonneg_right hb))
    ((le_posPart (-z - w)).trans (le_add_of_nonneg_left ha))) (add_nonneg ha hb)

variable [PosSMulMono ℝ L]

/-- Cut a positive piece according to a test. In the third case the
test is small compared with the given positive majorant. -/
private lemma select_test (F : L →L[ℝ] ℝ) {p w : L}
    (hp : 0 ≤ p) (hw : p ≤ w) (hFp : F p ≠ 0) (v : L) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ r, 0 ≤ r ∧ r ≤ p ∧ F r ≠ 0 ∧ (r ≤ v⁺ ∨ r ≤ v⁻ ∨ r ≤ (δ • w - |v|)⁺) := by
  have hF : F (δ • p) ≠ 0 := by
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero hδ.ne' hFp
  have hle : δ • p ≤ |v| + (δ • w - |v|)⁺ := by
    refine (smul_le_smul_of_nonneg_left hw hδ.le).trans ?_
    rw [add_comm]
    exact sub_le_iff_le_add.mp (le_posPart _)
  obtain ⟨q, hq, hqp, hFq, hqv⟩ := select_two F (smul_nonneg hδ.le hp) hF
      (abs_nonneg _) (posPart_nonneg _) hle
  have hqp' := hqp.trans (smul_le_of_le_one_left hp hδ')
  rcases hqv with hqv | hqv
  · rw [← posPart_add_negPart] at hqv
    obtain ⟨r, hr, hrq, hFr, hrv⟩ :=
      select_two F hq hFq (posPart_nonneg _) (negPart_nonneg _) hqv
    exact ⟨r, hr, hrq.trans hqp', hFr, Or.imp_right Or.inl hrv⟩
  · exact ⟨q, hq, hqp', hFq, Or.inr (Or.inr hqv)⟩

variable [HasSolidNorm L]

/-- Remove a sufficiently small multiple of the majorant. -/
private lemma trim_piece (F : L →L[ℝ] ℝ) (y w : L) (hw : 0 ≤ w) (hFy : F y ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ q : L, 0 ≤ q ∧ q ≤ |y| ∧ F q ≠ 0 ∧ q ≤ (|y| - ε • w)⁺ := by
  obtain ⟨z, hz, hzy, hFz⟩ : ∃ z, 0 ≤ z ∧ z ≤ |y| ∧ F z ≠ 0 := by
    have h := hFy
    rw [← posPart_sub_negPart y, map_sub] at h
    rw [← posPart_add_negPart]
    by_cases hpos : F (y⁺) = 0
    · exact ⟨y⁻, negPart_nonneg _, le_add_of_nonneg_left (posPart_nonneg _),
        fun hneg => h (by rw [hpos, hneg, sub_zero])⟩
    · exact ⟨y⁺, posPart_nonneg _, le_add_of_nonneg_right (negPart_nonneg _), hpos⟩
  have hcont : Continuous fun r : ℝ => F ((z - r • w)⁺) := by fun_prop
  have hn : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), F ((z - r • w)⁺) ≠ 0 := by
    have hzero : F ((z - (0 : ℝ) • w)⁺) ≠ 0 := by simpa [posPart_of_nonneg hz] using hFz
    have ht : Tendsto (fun r : ℝ => F ((z - r • w)⁺)) (𝓝[>] 0)
        (𝓝 (F ((z - (0 : ℝ) • w)⁺))) := hcont.continuousWithinAt
    exact ht.eventually_ne hzero
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ε, hε', hFε⟩ := (hr.and hn).exists
  refine ⟨ε, hε', (z - ε • w)⁺, posPart_nonneg _, ?_, hFε, ?_⟩
  · exact sup_le ((sub_le_self z (smul_nonneg hε'.le hw)).trans hzy) (abs_nonneg _)
  · exact posPart_mono (sub_le_sub_right hzy _)

end Selection

local notation "V" => (Fin 3 → ℝ)

private structure Sample (adm : V → V → Prop) where
  x : V
  t : V
  δ : ℝ
  ok : adm x t
  pos : 0 < δ
  small : δ ≤ 1

/-- A finite family of strict sign violations covers all normalized triples
whose three designated input forms have modulus at least ε. -/
private lemma finite_tests (j : V → V) (adm : V → V → Prop)
    (hz : ∀ a d b : V, b ≠ 0 → (∀ x t : V, adm x t →
      0 ≤ (a ⬝ᵥ x + d ⬝ᵥ t) * (b ⬝ᵥ j x)) → d = 0 ∧ ∃ i, a i = 0)
    (u : Fin 3 → V) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset (Sample adm), ∀ a d b : V, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖b‖ = 1 →
      (∀ i, ε ≤ |a i + d ⬝ᵥ u i|) →
      ∃ c ∈ s, c.δ < |a ⬝ᵥ c.x + d ⬝ᵥ c.t| ∧
        (a ⬝ᵥ c.x + d ⬝ᵥ c.t) * (b ⬝ᵥ j c.x) < 0 := by
  let K := Metric.closedBall (0 : V × V × V) 1 ∩
    {q : V × V × V | ‖q.2.2‖ = 1} ∩
    {q : V × V × V | ∀ i, ε ≤ |q.1 i + q.2.1 ⬝ᵥ u i|}
  have hK : IsCompact K := by
    apply IsCompact.inter_right
    · exact (isCompact_closedBall _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  let U (c : Sample adm) := {q : V × V × V |
    c.δ < |q.1 ⬝ᵥ c.x + q.2.1 ⬝ᵥ c.t| ∧
    (q.1 ⬝ᵥ c.x + q.2.1 ⬝ᵥ c.t) * (q.2.2 ⬝ᵥ j c.x) < 0}
  have hU : ∀ c, IsOpen (U c) := by
    intro c
    unfold U
    rw [Set.ofPred_and]
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have hc : K ⊆ ⋃ c, U c := by
    rintro ⟨a, d, b⟩ ⟨⟨_, hb⟩, hforms⟩
    change ‖b‖ = 1 at hb
    change ∀ i, ε ≤ |a i + d ⬝ᵥ u i| at hforms
    have hbn : b ≠ 0 := by
      intro h
      simp [h] at hb
    obtain ⟨x,t,hadm,hbad⟩ : ∃ x t : V, adm x t ∧
        (a ⬝ᵥ x + d ⬝ᵥ t) * (b ⬝ᵥ j x) < 0 := by
      by_contra! h
      obtain ⟨hd, i, hi⟩ := hz a d b hbn h
      have hh := hforms i
      simp [hd, hi, hε.not_ge] at hh
    have hpos : 0 < |a ⬝ᵥ x + d ⬝ᵥ t| := by
      apply abs_pos.mpr
      intro heq
      simp [heq] at hbad
    let δ := min (|a ⬝ᵥ x + d ⬝ᵥ t| / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hpos) one_pos
    refine Set.mem_iUnion.mpr ⟨⟨x, t, δ, hadm, hδ, min_le_right _ _⟩, ?_⟩
    exact ⟨(min_le_left _ _).trans_lt (half_lt_self hpos), hbad⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hc
  refine ⟨s, ?_⟩
  intro a d b ha hd hb hforms
  have hm : (a,d,b) ∈ K := by
    refine ⟨⟨?_, hb⟩, hforms⟩
    simp [Metric.mem_closedBall, Prod.norm_def, ha, hd, hb]
  obtain ⟨i, hi, hbad⟩ := Set.mem_iUnion₂.mp (hs hm)
  exact ⟨i, hi, hbad⟩


section Evaluation

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

private def coordForm (B : Fin 3 → L →L[ℝ] ℝ) (b : V) : L →L[ℝ] ℝ :=
  ∑ i, b i • B i

private lemma coordForm_eval (B : Fin 3 → L →L[ℝ] ℝ) (b : V) (x : L) :
    coordForm B b x = (fun i => B i x) ⬝ᵥ b := by
  simp [coordForm, dotProduct, mul_comm]

private lemma input_eval (A : V →ₗ[ℝ] L) (f : L →L[ℝ] ℝ) (x : V) :
    (fun i => f (A (Pi.single i 1))) ⬝ᵥ x = f (A x) := by
  have hex : ∑ i, x i • (Pi.single i 1 : V) = x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = f (A (∑ i, x i • (Pi.single i 1 : V))) := by
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]
    _ = _ := by rw [hex]

variable [Lattice L] [IsOrderedAddMonoid L]

omit [IsOrderedAddMonoid L] in
private lemma input_bound (A : V →ₗ[ℝ] L) (f : L →L[ℝ] ℝ) (hf : Monotone f)
    {w : L} (hfw : f w = 1) (hw : ∀ i, |A (Pi.single i 1)| ≤ w) :
    ‖(fun i : Fin 3 => f (A (Pi.single i 1)))‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (show |f (A (Pi.single i 1))| ≤ f |A (Pi.single i 1)| from
    abs_le'.mpr ⟨hf (le_abs_self _), by rw [← map_neg]; exact hf (neg_le_abs _)⟩).trans
    ((hf (hw i)).trans hfw.le)

/-- A functional attaining its maximum over the order interval at v is
positive on all positive vectors below the positive part of v. -/
private lemma norming_pos (F : L →L[ℝ] ℝ) {v p : L}
    (hm : ∀ y, |y| ≤ |v| → F y ≤ F v) (hp : 0 ≤ p) (hpv : p ≤ v⁺) :
    0 ≤ F p := by
  have h : |v - (p + p)| ≤ |v| := by
    refine abs_le'.mpr ⟨(sub_le_self v (add_nonneg hp hp)).trans (le_abs_self _), ?_⟩
    rw [neg_sub, sub_le_iff_le_add]
    calc
      p + p ≤ v⁺ + v⁺ := add_le_add hpv hpv
      _ = (v⁺ + v⁻) + (v⁺ - v⁻) := by abel
      _ = |v| + v := by rw [posPart_add_negPart, posPart_sub_negPart]
  have hF := hm _ h
  rw [map_sub, map_add] at hF
  linarith

private lemma norming_neg (F : L →L[ℝ] ℝ) {v p : L}
    (hm : ∀ y, |y| ≤ |v| → F y ≤ F v) (hp : 0 ≤ p) (hpv : p ≤ v⁻) :
    F p ≤ 0 := by
  have hm' : ∀ y, |y| ≤ |-v| → (-F) y ≤ (-F) (-v) := by
    intro y hy
    rw [abs_neg] at hy
    simpa using hm (-y) (by rwa [abs_neg])
  have h := norming_pos (-F) hm' hp (by rwa [posPart_neg])
  simpa using h

/-- On a test larger than its threshold the two scalar readings agree in sign. -/
private lemma compatible_test {w p v : L} {δ : ℝ} (hp : 0 ≤ p)
    (F f : L →L[ℝ] ℝ) (hm : ∀ y, |y| ≤ |v| → F y ≤ F v)
    (hf : Monotone f) (hfw : f w = 1) (hread : ∀ x : L, p ≤ x⁺ → 0 ≤ f x)
    (hpiece : p ≤ v⁺ ∨ p ≤ v⁻ ∨ p ≤ (δ • w - |v|)⁺) (hlarge : δ < |f v|) :
    0 ≤ f v * F p := by
  rcases hpiece with hpos | hneg | hsmall
  · exact mul_nonneg (hread _ hpos) (norming_pos F hm hp hpos)
  · have hfv : f v ≤ 0 := by simpa using hread (-v) (by rwa [posPart_neg])
    exact mul_nonneg_of_nonpos_of_nonpos hfv (norming_neg F hm hp hneg)
  · have h := hread _ hsmall
    rw [map_sub, map_smul, smul_eq_mul, hfw, mul_one, sub_nonneg] at h
    have habs : |f v| ≤ f |v| := abs_le'.mpr
      ⟨hf (le_abs_self _), by rw [← map_neg]; exact hf (neg_le_abs _)⟩
    exact (hlarge.not_ge (habs.trans h)).elim

end Evaluation

section Localization

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Lattice L] [IsOrderedAddMonoid L]

private lemma input_majorant (A D : V →ₗ[ℝ] L) (y : L) :
    ∃ w : L, |y| ≤ w ∧ (∀ i, |A (Pi.single i 1)| ≤ w) ∧ (∀ i, |D (Pi.single i 1)| ≤ w) := by
  let z (i : Fin 3) := |A (Pi.single i 1)| + |D (Pi.single i 1)|
  have hz : ∀ i, 0 ≤ z i := fun i => add_nonneg (abs_nonneg _) (abs_nonneg _)
  let w := |y| + ∑ i, z i
  have hw (i : Fin 3) : z i ≤ w :=
    (single_le_sum (s := univ) (f := z) (fun j _ => hz j) (mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  exact ⟨w, le_add_of_nonneg_right (sum_nonneg fun i _ => hz i),
    fun i => (le_add_of_nonneg_right (abs_nonneg _)).trans (hw i),
    fun i => (le_add_of_nonneg_left (abs_nonneg _)).trans (hw i)⟩

variable [PosSMulMono ℝ L] [HasSolidNorm L]

/-- First preserve a strict amount of all three designated inputs on the
chosen piece. This lower bound does not depend on the later tests. -/
private lemma initial_piece (F : L →L[ℝ] ℝ) (z : Fin 3 → L) {y w : L}
    (hy : ∀ i, |y| ≤ |z i|) (hw : |y| ≤ w) (hFy : F y ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ q : L, 0 ≤ q ∧ q ≤ w ∧ F q ≠ 0 ∧
      ∀ i, q ≤ (z i - ε • w)⁺ ∨ q ≤ (-z i - ε • w)⁺ := by
  obtain ⟨ε, hε, p, hp, hpy, hFp, htrim⟩ :=
    trim_piece F y w ((abs_nonneg _).trans hw) hFy
  let P (i : Fin 3) (q : L) := q ≤ (z i - ε • w)⁺ ∨ q ≤ (-z i - ε • w)⁺
  have hm : ∀ i q r, r ≤ q → P i q → P i r :=
    fun i q r hr => Or.imp (hr.trans ·) (hr.trans ·)
  have step : ∀ i q, 0 ≤ q → q ≤ p → F q ≠ 0 →
      ∃ r, 0 ≤ r ∧ r ≤ q ∧ F r ≠ 0 ∧ P i r := by
    intro i q hq hqp hFq
    have hu := (hqp.trans htrim).trans (posPart_mono (sub_le_sub_right (hy i) _))
    exact select_two F hq hFq (posPart_nonneg _) (posPart_nonneg _)
      (hu.trans (two_halves (z i) _))
  obtain ⟨q, hq, hqp, hFq, hqz⟩ := select_all F univ P hm hp hFp step
  exact ⟨ε, hε, q, hq, hqp.trans (hpy.trans hw), hFq, fun i => hqz i (mem_univ i)⟩

omit [HasSolidNorm L] in
private lemma test_piece {adm : V → V → Prop} (A D : V →ₗ[ℝ] L)
    (F : L →L[ℝ] ℝ) (s : Finset (Sample adm)) {p w : L}
    (hp : 0 ≤ p) (hw : p ≤ w) (hFp : F p ≠ 0) :
    ∃ r, 0 ≤ r ∧ r ≤ p ∧ F r ≠ 0 ∧ ∀ c ∈ s,
      r ≤ (A c.x + D c.t)⁺ ∨ r ≤ (A c.x + D c.t)⁻ ∨
        r ≤ (c.δ • w - |A c.x + D c.t|)⁺ := by
  let P (c : Sample adm) (r : L) :=
    r ≤ (A c.x + D c.t)⁺ ∨ r ≤ (A c.x + D c.t)⁻ ∨
      r ≤ (c.δ • w - |A c.x + D c.t|)⁺
  refine select_all F s P ?_ hp hFp ?_
  · exact fun _ _ _ hr => Or.imp (hr.trans ·) (Or.imp (hr.trans ·) (hr.trans ·))
  · intro c q hq hqp hFq
    exact select_test F hq (hqp.trans hw) hFq (A c.x + D c.t) c.δ c.pos c.small

omit [PosSMulMono ℝ L] [HasSolidNorm L] [IsOrderedAddMonoid L] in
private lemma read_large {p z w : L} {ε : ℝ}
    (f : L →L[ℝ] ℝ) (hfw : f w = 1) (hread : ∀ x : L, p ≤ x⁺ → 0 ≤ f x)
    (hpiece : p ≤ (z - ε • w)⁺ ∨ p ≤ (-z - ε • w)⁺) : ε ≤ |f z| := by
  rcases hpiece with hpos | hneg
  · have h := hread _ hpos
    rw [map_sub, map_smul, smul_eq_mul, hfw, mul_one, sub_nonneg] at h
    exact h.trans (le_abs_self _)
  · have h := hread _ hneg
    rw [map_sub, map_neg, map_smul, smul_eq_mul, hfw, mul_one, sub_nonneg] at h
    exact h.trans (neg_le_abs _)

end Localization

/-- Local obstruction for contractive retractions. The scalar hypothesis
is the sign constraint for the chosen norming map. The interval hypothesis
is the equality case of the norm bound, tested at an admissible input.
The three vectors supplied by the columns of a rotation may be arbitrary. -/
theorem no_common_mass {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [CompleteSpace L] [Lattice L] [IsOrderedAddMonoid L] [PosSMulMono ℝ L] [HasSolidNorm L]
    (A D : V →ₗ[ℝ] L) (B : Fin 3 → L →L[ℝ] ℝ) (j : V → V) (adm : V → V → Prop)
    (hz : ∀ a d b : V, b ≠ 0 → (∀ x t : V, adm x t →
      0 ≤ (a ⬝ᵥ x + d ⬝ᵥ t) * (b ⬝ᵥ j x)) → d = 0 ∧ ∃ i, a i = 0)
    (hm : ∀ x t : V, adm x t → ∀ y : L, |y| ≤ |A x + D t| →
      (fun i => B i y) ⬝ᵥ j x ≤ (fun i => B i (A x + D t)) ⬝ᵥ j x)
    (u : Fin 3 → V) (y : L)
    (hy : ∀ i, |y| ≤ |A (Pi.single i 1) + D (u i)|) : ∀ i, B i y = 0 := by
  intro k
  by_contra hk
  obtain ⟨w, hyw, hAw, hDw⟩ := input_majorant A D y
  let z (i : Fin 3) := A (Pi.single i 1) + D (u i)
  obtain ⟨ε, hε, q, hq, hqw, hBq, hqz⟩ := initial_piece (B k) z hy hyw hk
  obtain ⟨s, hs⟩ := finite_tests j adm hz u ε hε
  obtain ⟨p, hp, hpq, hBp, hps⟩ := test_piece A D (B k) s hq hqw hBq
  have hpne : p ≠ 0 := by
    intro heq
    exact hBp (heq ▸ map_zero (B k))
  obtain ⟨f, hf, hfw, hread⟩ := read_piece hp hpne (hpq.trans hqw)
  let a : V := fun i => f (A (Pi.single i 1))
  let d : V := fun i => f (D (Pi.single i 1))
  let b : V := fun i => B i p
  have hb : b ≠ 0 := fun h => hBp (congrFun h k)
  have hnorm : ‖‖b‖⁻¹ • b‖ = 1 := by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  have heval (x t : V) : a ⬝ᵥ x + d ⬝ᵥ t = f (A x + D t) := by
    rw [map_add, ← input_eval A f x, ← input_eval D f t]
  have hlarge (i : Fin 3) : ε ≤ |a i + d ⬝ᵥ u i| := by
    rw [← dotProduct_single_one a i, heval]
    exact read_large f hfw hread (Or.imp (hpq.trans ·) (hpq.trans ·) (hqz i))
  obtain ⟨c, hc, hδ, hbad⟩ := hs a d (‖b‖⁻¹ • b) (input_bound A f hf hfw hAw)
    (input_bound D f hf hfw hDw) hnorm hlarge
  rw [heval] at hδ
  rw [heval, smul_dotProduct, smul_eq_mul, mul_left_comm] at hbad
  have hmax : ∀ r : L, |r| ≤ |A c.x + D c.t| →
      coordForm B (j c.x) r ≤ coordForm B (j c.x) (A c.x + D c.t) := by
    intro r hr
    rw [coordForm_eval, coordForm_eval]
    exact hm c.x c.t c.ok r hr
  have hgood := compatible_test hp (coordForm B (j c.x)) f hmax hf hfw hread (hps c hc) hδ
  rw [coordForm_eval] at hgood
  exact hbad.not_ge (mul_nonneg (by positivity) hgood)

/-- The concrete ℓp version for p strictly larger than two. The input
bounds and the left inverse identity are only needed when the second
argument is small in the maximum norm. -/
theorem no_common_mass_lp {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [CompleteSpace L] [Lattice L] [IsOrderedAddMonoid L] [PosSMulMono ℝ L] [HasSolidNorm L]
    (p : ℝ) (hp : 2 < p)
    (A D : V →ₗ[ℝ] L) (B : Fin 3 → L →L[ℝ] ℝ)
    (hc : ∀ y, lpNorm p (fun i => B i y) ≤ ‖y‖)
    (hv : ∀ x t : V, 4 * ‖t‖ < ‖x‖ → ‖A x + D t‖ ≤ lpNorm p x)
    (hb : ∀ x t : V, 4 * ‖t‖ < ‖x‖ → (fun i => B i (A x + D t)) = x)
    (u : Fin 3 → V) (y : L)
    (hy : ∀ i, |y| ≤ |A (Pi.single i 1) + D (u i)|) : ∀ i, B i y = 0 := by
  refine no_common_mass A D B (j p) (fun x t => 4 * ‖t‖ < ‖x‖)
    (sign_constraint p hp) ?_ u y hy
  intro x t h z hz
  rw [hb x t h]
  exact lpNorm_dot_le hp ((hc z).trans ((norm_le_norm_of_abs_le_abs hz).trans (hv x t h)))

end

end BL.R7
