import Lean_Code.Dyadic.Quadratic

/-! # Continuity of finite tests and automatic decay of tails -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8

theorem continuous_test (s : Finset Cell) : Continuous (test s) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  let g (a : Cell → ℝ) := Real.sqrt (∑ c ∈ s, (a c - b c)^2)
  have hc : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝 b) (𝓝 0) := by simpa [g] using hc.tendsto b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro a
  rw [Real.norm_eq_abs]
  exact (test_lip s a b).trans (Real.sqrt_le_sqrt (W_upper s (a-b)))

/-- The partial sums of positive successive blocks with a lower norm
bound tend to infinity. The even-rank estimate suffices. -/
theorem blocks_grow {x : ℕ → Vec} (hx : Blocks x) (hp : Positive x) (hl : Lower x) :
    Tendsto (fun n => gauge (∑ i ∈ range n, x i)) atTop atTop := by
  obtain ⟨a,ha,hh⟩ := hl
  apply tendsto_atTop.mpr
  intro C
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (Tree.W_atTop.eventually (eventually_ge_atTop (C / a)))
  let s := 2 * (m + 1)
  have hs : 0 < s := by unfold s; omega
  have hw := Tree.W_pos s
  have hca := (div_le_iff₀ ha).mp (hm s (by unfold s; omega))
  let N := Tree.cap s
  have hn : C ≤ gauge (∑ i ∈ range N, x i) := by
    apply le_of_mul_le_mul_left _ hw
    calc
      _ ≤ Tree.W s * (Tree.W s * a) := mul_le_mul_of_nonneg_left hca hw.le
      _ ≤ (N:ℝ) * a := by
        rw [← mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_right (Tree.cap_real hs) ha.le
      _ = ∑ _i ∈ range N, a := by simp
      _ ≤ _ := (sum_le_sum fun i _ => hh i).trans
        (free_lower hs (even_two_mul _) (card_range _).le (hx.on _))
  filter_upwards [eventually_ge_atTop N] with n h
  exact hn.trans (gauge_mono (sum_nonneg fun i _ => hp i)
    (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hp i)))

theorem automatic_tail (b : Cell → ℝ) (M : ℝ) (hb : ∀ s, test s b ≤ M)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Finset Cell,
      (∀ i ∈ s, N ≤ i.1) → test s b ≤ ε := by
  by_contra! h
  obtain ⟨s,hs,horder⟩ := Tree.history_late
    (fun s : Finset Cell => s.sup level + 1) (fun n s => ∀ c ∈ s, n ≤ level c)
    (fun _ _ _ hij hs c hc => hij.trans (hs c hc))
    (fun _ _ t => ε < test t b)
    (fun _ _ n => by obtain ⟨t,ht,ht'⟩ := h n; exact ⟨t,ht',ht⟩)
    (fun _ _ _ _ _ h => h)
  let x (i : ℕ) := W (s i) b
  have he {i j : ℕ} (hij : i < j) : ∀ c ∈ s i, ∀ d ∈ s j, c.1 < d.1 :=
    fun c hc d hd => lt_of_le_of_lt (Finset.le_sup (f := level) hc) (horder i j hij d hd)
  have hx : Blocks x := fun i j hij => W_before _ _ fun c hc d hd =>
    key_lt_of_level_lt (he hij c hc d hd)
  have hdis : ∀ i j, i ≠ j → Disjoint (s i) (s j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro c hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt_irrefl _ (he h c hi c hj)
    · exact lt_irrefl _ (he h c hj c hi)
  have hl : Lower x := by
    refine ⟨ε^2,by positivity,fun i => ?_⟩
    exact (pow_le_pow_left₀ hε.le (hs i).le 2).trans_eq (test_sq _ _)
  obtain ⟨n,hn⟩ := ((blocks_grow hx (fun i => W_nonneg _ _) hl).eventually
    (eventually_gt_atTop (M^2))).exists
  have hu : W ((range n).biUnion s) b = ∑ i ∈ range n, x i :=
    sum_biUnion (fun i _ j _ hij => hdis i j hij)
  have hle := pow_le_pow_left₀ (test_nonneg _ _) (hb ((range n).biUnion s)) 2
  rw [test_sq,hu] at hle
  exact hn.not_ge hle

end BL.Q8
end
