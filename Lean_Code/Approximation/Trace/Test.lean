import Lean_Code.Approximation.Trace.Representation

/-!
# Compact tests for a nuclear series

A slow reweighting controls the pairing uniformly in all bounded operators.
The estimate only tests a compact set of vectors, so it remains valid when
one has no uniform bound on the norms of the operators.
-/

open Filter Topology Set

namespace BL.A2

variable {ι : Type*}

private theorem small_tail (d : ι → ℝ) (k : ℕ) : ∃ s : Finset ι,
    (∑' i, (s : Set ι)ᶜ.indicator d i) < (1/2 : ℝ)^k / (k + 1 : ℝ) := by
  obtain ⟨s, h⟩ := ((tendsto_tsum_compl_atTop_zero d).eventually
    (gt_mem_nhds (show (0 : ℝ) < (1/2 : ℝ)^k / (k + 1 : ℝ) by positivity))).exists
  exact ⟨s, by rwa [← tsum_subtype]⟩

private theorem weighted_tails (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) :
    ∃ a : ℕ × ι → ℝ, 0 ≤ a ∧ Summable a ∧
      ∀ k : ℕ, ∀ᶠ i in cofinite, (k + 1 : ℝ) * d i = a (k, i) := by
  classical
  choose F hF using small_tail d
  let a : ℕ × ι → ℝ := fun p => (p.1 + 1 : ℝ) * (F p.1 : Set ι)ᶜ.indicator d p.2
  have hnonneg : 0 ≤ a := by
    intro p
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun i _ => hd i) _)
  have hrow (k : ℕ) : Summable (fun i => a (k, i)) :=
    (hs.indicator (F k : Set ι)ᶜ).mul_left (k + 1 : ℝ)
  have ha : Summable a := by
    refine (summable_prod_of_nonneg hnonneg).mpr ⟨hrow, ?_⟩
    refine summable_geometric_two.of_nonneg_of_le (fun k => tsum_nonneg
      (fun i => hnonneg (k, i))) ?_
    intro k
    simp only [a]
    rw [(hs.indicator (F k : Set ι)ᶜ).tsum_mul_left]
    exact ((lt_div_iff₀' (by positivity : 0 < (k : ℝ) + 1)).mp (hF k)).le
  refine ⟨a, hnonneg, ha, ?_⟩
  intro k
  filter_upwards [(F k).eventually_cofinite_notMem] with i hi
  simp [a, hi]

/-- Dominate a summable family by another summable family with ratio tending
to zero off finite sets. At a zero of the majorant the ratio is defined as zero. -/
private theorem summable_majorant (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : Summable d) :
    ∃ b : ι → ℝ, Summable b ∧ (∀ i, d i ≤ b i) ∧
      Tendsto (fun i => d i / b i) cofinite (𝓝 0) := by
  obtain ⟨a, hnonneg, ha, hF⟩ := weighted_tails d hd hs
  let b := fun i => d i + ∑' k, a (k, i)
  have hdb (i : ι) : d i ≤ b i :=
    le_add_of_nonneg_right (tsum_nonneg (fun k => hnonneg (k, i)))
  refine ⟨b, hs.add ha.prod_symm.prod, hdb, ?_⟩
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall (fun i => hr.trans_le (div_nonneg (hd i) ((hd i).trans (hdb i))))
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hF k] with i hi
    have hu : a (k, i) ≤ b i := by
      exact ((ha.prod_symm.prod_factor i).le_tsum k (fun j _ => hnonneg (j,i))).trans
        (le_add_of_nonneg_left (hd i))
    have hki := hi.trans_le hu
    rcases ((hd i).trans (hdb i)).eq_or_lt with hzero | hpos
    · simpa [← hzero] using hε
    · refine lt_of_le_of_lt ?_ hk
      rw [div_le_div_iff₀ hpos (by positivity : 0 < (k : ℝ) + 1), one_mul, mul_comm]
      exact hki

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Representation

/-- A nuclear pairing is controlled by one null family of nonnegative
rescalings of the original vectors. -/
theorem compact_control (D : Representation X ι) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ Tendsto (fun i => c i • D.g i) cofinite (𝓝 0) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ (T : X →L[ℝ] X) (δ : ℝ), 0 ≤ δ →
        (∀ i, ‖T (c i • D.g i)‖ ≤ δ) → |D.pair T| ≤ M * δ := by
  obtain ⟨b, hb, hdb, ht⟩ := summable_majorant (fun i => ‖D.φ i‖ * ‖D.g i‖)
    (fun i => by positivity) D.cost
  have hb₀ (i : ι) : 0 ≤ b i := le_trans (by positivity) (hdb i)
  let c (i : ι) := ‖D.φ i‖ / b i
  have hc (i : ι) : 0 ≤ c i := div_nonneg (norm_nonneg _) (hb₀ i)
  refine ⟨c, hc, ?_, 1 + ∑' i, b i, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hb₀), ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine ht.congr' (Eventually.of_forall (fun i => ?_))
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (hc i)]
    exact (div_mul_eq_mul_div _ _ _).symm
  · intro T δ hδ hT
    have hterm (i : ι) : ‖D.φ i (T (D.g i))‖ ≤ b i * δ := by
      apply ((D.φ i).le_opNorm _).trans
      by_cases hz : b i = 0
      · calc
          _ ≤ ‖D.φ i‖ * (‖T‖ * ‖D.g i‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
          _ = ‖T‖ * (‖D.φ i‖ * ‖D.g i‖) := mul_left_comm _ _ _
          _ ≤ ‖T‖ * b i := mul_le_mul_of_nonneg_left (hdb i) (norm_nonneg _)
          _ = b i * δ := by simp [hz]
      · have h := mul_le_mul_of_nonneg_left (hT i) (hb₀ i)
        rw [map_smul, norm_smul, Real.norm_of_nonneg (hc i), ← mul_assoc,
          show b i * c i = ‖D.φ i‖ from mul_div_cancel₀ _ hz] at h
        exact h
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (D.summable_pair T).norm).trans ?_
    refine ((D.summable_pair T).norm.tsum_le_tsum hterm (hb.mul_right δ)).trans ?_
    rw [hb.tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) hδ

end Representation

/-- A negative trace pairing which is nonnegative on a class of operators
prevents that class from approximating the identity on one compact set. -/
theorem compact_obstruction [PartialOrder X] [PosSMulMono ℝ X]
    (D : Representation X ι) (hg : ∀ i, 0 ≤ D.g i)
    (htrace : D.trace < 0) (P : (X →L[ℝ] X) → Prop)
    (hP : ∀ S, P S → 0 ≤ D.pair S) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Ici (0 : X) ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ S, P S → ∃ x ∈ K, δ ≤ ‖S x - x‖ := by
  obtain ⟨c, hc, ht, M, hM, hbound⟩ := D.compact_control
  let z := fun i => c i • D.g i
  let δ := -D.trace / (2 * M)
  have hδ : 0 < δ := div_pos (neg_pos.mpr htrace) (by positivity)
  refine ⟨insert 0 (range z), ht.isCompact_insert_range_of_cofinite, ?_, δ, hδ, ?_⟩
  · rintro x (rfl | ⟨i, rfl⟩)
    · exact le_rfl
    · exact smul_nonneg (hc i) (hg i)
  · intro S hS
    by_contra! hsmall
    have h := hbound (S - ContinuousLinearMap.id ℝ X) δ hδ.le
      (fun i => (hsmall (z i) (Set.mem_insert_of_mem _ (mem_range_self i))).le)
    rw [D.pair_sub, D.pair_id] at h
    have he : M * δ = -D.trace / 2 := by unfold δ; field_simp
    linarith [(abs_le.mp h).2, hP S hS]

/-- Uniform-on-compact approximation by finite-rank operators suffices for
trace uniqueness, even without any bound on the approximating norms. -/
theorem trace_unique_of_ap [CompleteSpace X] {κ : Type*}
    (hap : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ S : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range S.toLinearMap) ∧
        ∀ x ∈ K, ‖S x - x‖ < ε)
    {D : Representation X ι} {E : Representation X κ} (he : D.op = E.op) :
    D.trace = E.trace := by
  obtain ⟨c, _, ht, M, hM, hb⟩ := D.compact_control
  obtain ⟨d, _, ht', N, hN, hb'⟩ := E.compact_control
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |D.trace - E.trace| / (2 * (M + N))
  have hε : 0 < ε := div_pos hp (by positivity)
  obtain ⟨S, hfin, hs⟩ := hap _ (ht.isCompact_insert_range_of_cofinite.union
    ht'.isCompact_insert_range_of_cofinite) ε hε
  have hD := hb (S - ContinuousLinearMap.id ℝ X) ε hε.le
    (fun i => (hs _ (Or.inl (mem_insert_of_mem _ (mem_range_self i)))).le)
  have hE := hb' (S - ContinuousLinearMap.id ℝ X) ε hε.le
    (fun i => (hs _ (Or.inr (mem_insert_of_mem _ (mem_range_self i)))).le)
  rw [D.pair_sub, D.pair_id, pair_finite_rank he S hfin] at hD
  rw [E.pair_sub, E.pair_id] at hE
  have heq : (M + N) * ε = |D.trace - E.trace| / 2 := by
    have := add_pos hM hN
    unfold ε
    field_simp
  have hu : |D.trace - E.trace| ≤ (M + N) * ε := by
    rw [add_mul]
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hD).1, (abs_le.mp hD).2,
      (abs_le.mp hE).1, (abs_le.mp hE).2])
  linarith

end BL.A2
