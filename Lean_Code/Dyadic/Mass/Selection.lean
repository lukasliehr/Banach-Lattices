import Lean_Code.Dyadic.Mass.Weak

/-!
# Thin events satisfying finitely many constraints at once

At level l we keep exactly δ times the mass of D in each cell. The sum
is δ times the mass of D, without a lower bound on l or a differentiation
argument. Every selected index can meet additional eventual constraints
depending on each earlier index.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q3
open Q8

theorem subset_of_mass {D : Set I} (hD : MeasurableSet D)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ volume.real D) :
    ∃ A : Set I, MeasurableSet A ∧ A ⊆ D ∧ volume.real A = r := by
  let f := fun t : I => volume.real (D ∩ Iic t)
  have he {u v : I} (h : u ≤ v) : dist (f v) (f u) ≤ dist v u := by
    have hu : D ∩ Iic u ⊆ D ∩ Iic v :=
      inter_subset_inter_right D (Iic_subset_Iic.mpr h)
    have hm : f u ≤ f v := measureReal_mono hu
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm)]
    unfold f
    rw [← measureReal_sdiff hu (hD.inter measurableSet_Iic), ← inter_sdiff_distrib_left,
      Iic_sdiff_Iic]
    apply (measureReal_mono (μ := volume) inter_subset_right).trans_eq
    rw [measureReal_def, unitInterval.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (show (u : ℝ) ≤ v from h)),
      Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (u : ℝ) ≤ v from h))]
  have hc : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    refine ⟨ε,hε,fun y hy => lt_of_le_of_lt ?_ hy⟩
    rcases le_total x y with h | h
    · exact he h
    · rw [dist_comm, dist_comm y x]; exact he h
  have h0 : f 0 ≤ r := by
    have h := measureReal_mono (μ := volume) (inter_subset_right (s := D) (t := Iic (0 : I)))
    exact h.trans (by simpa [measureReal_def, unitInterval.volume_Iic] using hr)
  have h1 : r ≤ f 1 := by
    have he : D ∩ Iic (1 : I) = D := inter_eq_left.mpr fun x _ => x.property.2
    simpa only [f, he] using hr'
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc (show r ∈ Icc (f 0) (f 1) from ⟨h0,h1⟩)
  exact ⟨D ∩ Iic t, hD.inter measurableSet_Iic, inter_subset_left, ht⟩

private theorem select_many {ι : Type*} [Fintype ι]
    (B : ℕ → Set I) (hB : ∀ i, MeasurableSet (B i))
    (R : ℕ → ℕ → Prop) (hR : ∀ i, ∀ᶠ j in atTop, R i j)
    (D : Set I) (α : ℝ) (hα : 0 < α) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (h : ∀ A : Set I, MeasurableSet A → A ⊆ D →
      ∀ᶠ i in atTop, α * volume.real A ≤ volume.real (A ∩ B (φ i)))
    (T : ι → Set I) (hT : ∀ i, MeasurableSet (T i)) (hs : ∀ i, T i ⊆ D) (m : ℕ) :
    ∃ (s : Finset ℕ) (G : ι → Set I), s.card = m ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → R i j) ∧
      ∀ i, MeasurableSet (G i) ∧ G i ⊆ T i ∧ (∀ j ∈ s, G i ⊆ B j) ∧
        α^m * volume.real (T i) ≤ volume.real (G i) := by
  induction m with
  | zero =>
    exact ⟨∅, T, rfl, by simp, fun i => ⟨hT i, Subset.rfl, by simp, by simp⟩⟩
  | succ m ih =>
    obtain ⟨s,G,hcard,hrel,hG⟩ := ih
    have h₁ : ∀ᶠ j in atTop, ∀ i, α * volume.real (G i) ≤ volume.real (G i ∩ B (φ j)) :=
      eventually_all.mpr fun i => h _ (hG i).1 ((hG i).2.1.trans (hs i))
    have h₂ : ∀ᶠ j in atTop, ∀ i ∈ s, i < φ j ∧ R i (φ j) :=
      (eventually_all_finset s).mpr (fun i _ =>
        hφ.tendsto_atTop.eventually ((eventually_gt_atTop i).and (hR i)))
    obtain ⟨j,hj,hj'⟩ := (h₁.and h₂).exists
    have hne : φ j ∉ s := fun hmem => (hj' _ hmem).1.false
    refine ⟨insert (φ j) s, fun i => G i ∩ B (φ j), by rw [Finset.card_insert_of_notMem hne, hcard],
      ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hj' _ ((Finset.mem_insert.mp ha).resolve_left hab.ne)).2
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ((hj' _ hb).1.not_ge hab.le).elim
        · exact hrel a ha b hb hab
    · intro i
      refine ⟨(hG i).1.inter (hB _), inter_subset_left.trans (hG i).2.1, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact inter_subset_right
        · exact inter_subset_left.trans ((hG i).2.2.1 a ha)
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hG i).2.2.2 hα.le).trans (hj i)

private theorem local_selection (B : ℕ → Set I) (hB : ∀ i, MeasurableSet (B i))
    (R : ℕ → ℕ → Prop) (hR : ∀ i, ∀ᶠ j in atTop, R i j)
    (D : Set I) (hD : MeasurableSet D) (α : ℝ) (hα : 0 < α) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (h : ∀ A : Set I, MeasurableSet A → A ⊆ D →
      ∀ᶠ i in atTop, α * volume.real A ≤ volume.real (A ∩ B (φ i)))
    (m l : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ α^m) :
    ∃ (A : Set I) (s : Finset ℕ), MeasurableSet A ∧ volume.real D * δ ≤ volume.real A ∧
      (∀ i : Node l, volume.real (A ∩ region ⟨l,i⟩) ≤ δ * volume.real (region ⟨l,i⟩)) ∧
      s.card = m ∧ (∀ i ∈ s, A ⊆ B i) ∧ (∀ i ∈ s, ∀ j ∈ s, i < j → R i j) := by
  let T (i : Node l) := D ∩ region ⟨l,i⟩
  have hT (i) : MeasurableSet (T i) := hD.inter (region_measurable _)
  have hTd : Pairwise (Function.onFun Disjoint T) := fun _ _ he =>
    (region_disjoint l he).mono inter_subset_right inter_subset_right
  obtain ⟨s,G,hcard,hrel,hG⟩ := select_many B hB R hR D α hα φ hφ h T hT
    (fun _ => inter_subset_left) m
  choose A hA using fun i => subset_of_mass (hG i).1
    (mul_nonneg hδ (measureReal_nonneg (μ := volume) (s := T i)))
    ((mul_le_mul_of_nonneg_right hδ' measureReal_nonneg).trans (hG i).2.2.2)
  have hsub (i) : A i ⊆ T i := (hA i).2.1.trans (hG i).2.1
  have hdis : Pairwise (Function.onFun Disjoint A) :=
    fun i j he => (hTd he).mono (hsub i) (hsub j)
  refine ⟨⋃ i, A i, s, MeasurableSet.iUnion (fun i => (hA i).1), ?_, ?_, hcard, ?_, hrel⟩
  · have hcov : ⋃ i, T i = D := by rw [show (⋃ i, T i) = _ from (inter_iUnion D _).symm,
      region_cover, inter_univ]
    rw [measureReal_iUnion_fintype hdis (fun i => (hA i).1)]
    calc
      _ = ∑ i, δ * volume.real (T i) := by
        rw [← Finset.mul_sum, ← measureReal_iUnion_fintype hTd hT, hcov, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (hA i).2.2.ge)
  · intro i
    have he : (⋃ j, A j) ∩ region ⟨l,i⟩ ⊆ A i := by
      rintro x ⟨hx,hi⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact unique_index (hsub j hj).2 hi ▸ hj
    exact (measureReal_mono he).trans ((hA i).2.2.trans_le (mul_le_mul_of_nonneg_left
      (measureReal_mono inter_subset_right) hδ))
  · intro j hj
    exact iUnion_subset fun i => (hA i).2.1.trans ((hG i).2.2.1 j hj)

/-- Thin-set selection, uniformly in the chosen depth and number of
intersections. Only an eventual relation on each earlier index is needed. -/
theorem thin_selection (B : ℕ → Set I) (hB : ∀ i, MeasurableSet (B i))
    (hmeasure : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ volume.real (B i))
    (R : ℕ → ℕ → Prop) (hR : ∀ i, ∀ᶠ j in atTop, R i j)
    (m l : ℕ → ℕ) (_hm : ∀ k, 0 < m k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∃ (A : Set I) (s : Finset ℕ),
      MeasurableSet A ∧ c * (1 / ((k : ℝ) + 2)) ^ m k ≤ volume.real A ∧
      (∀ i : Node (l k), volume.real (A ∩ region ⟨l k,i⟩) ≤
        (1 / ((k : ℝ) + 2)) ^ m k * volume.real (region ⟨l k,i⟩)) ∧
      s.card = m k ∧ (∀ i ∈ s, A ⊆ B i) ∧ (∀ i ∈ s, ∀ j ∈ s, i < j → R i j) := by
  obtain ⟨D, α, φ, hD, hd, hα, hφ, h⟩ := persistent_set B hB hmeasure
  refine ⟨volume.real D, hd, ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / α)
  filter_upwards [eventually_ge_atTop n] with k hk
  apply local_selection B hB R hR D hD α hα φ hφ h (m k) (l k) (by positivity)
  have hle : (n : ℝ) ≤ k := Nat.cast_le.mpr hk
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < (k : ℝ)+2)).mpr
  nlinarith [(div_lt_iff₀ hα).mp hn]

end BL.Q3
