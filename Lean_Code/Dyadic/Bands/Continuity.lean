import Lean_Code.Dyadic.Bands.Unit

/-! # Small positive evaluations on an order interval imply small norm -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {φ : StrongDual ℝ Y}

/-- For each tail take the supremum of its partial sums truncated by
the common upper bound. These suprema decrease, and their limit has
zero evaluation under the strictly positive functional. -/
private theorem summable_test (hr : Q8.Reflexive Y) (hφ : StrictPositive φ)
    (x : ℕ → Y) (w : Y) (hp : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ w)
    (hs : Summable (fun i => φ (x i))) : Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
  let s (k n : ℕ) := ∑ i ∈ range n, x (i+k)
  let t (k n : ℕ) := w ⊓ s k n
  have hw := (hp 0).trans (hu 0)
  have ht (k n) : 0 ≤ t k n := le_inf hw (sum_nonneg fun _ _ => hp _)
  have hm (k) : Monotone (t k) := fun _ _ h => inf_le_inf_left _
    (sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => hp _)
  have hb (k n) : ‖t k n‖ ≤ ‖w‖ :=
    norm_le_norm_of_abs_le_abs ((abs_of_nonneg (ht k n)).le.trans (inf_le_left.trans
      (le_abs_self w)))
  choose u hsup hlim using fun k => hr.increasing (t k) (hm k) ‖w‖ (hb k)
  have hu₀ (k) : x k ≤ u k := by
    have he : t k 1 = x k := by simp [t, s, inf_eq_right.mpr (hu k)]
    exact he.ge.trans ((hsup k).1 (Set.mem_range_self 1))
  have hu₁ (k) : 0 ≤ u k := (hp k).trans (hu₀ k)
  have hu₂ (k) : u k ≤ w := (hsup k).2 (by rintro _ ⟨n,rfl⟩; exact inf_le_left)
  have ha : Antitone u := by
    apply antitone_nat_of_succ_le
    intro k
    apply (hsup (k+1)).2
    rintro _ ⟨n, rfl⟩
    refine le_trans ?_ ((hsup k).1 (Set.mem_range_self (n+1)))
    apply inf_le_inf_left
    unfold s
    rw [sum_range_succ']
    simp only [zero_add, Nat.add_right_comm _ 1 k, Nat.add_assoc]
    exact le_add_of_nonneg_right (hp _)
  obtain ⟨z, _, hzt⟩ := hr.increasing (fun k => -u k) (fun _ _ h => neg_le_neg (ha h))
    ‖w‖ (fun k => by
      rw [norm_neg]
      exact norm_le_norm_of_abs_le_abs ((abs_of_nonneg (hu₁ k)).le.trans ((hu₂ k).trans (le_abs_self _))))
  have hzu : Tendsto u atTop (𝓝 (-z)) := by simpa only [neg_neg] using hzt.neg
  have hz₀ : 0 ≤ -z := ge_of_tendsto hzu (Eventually.of_forall hu₁)
  have hz₁ : φ (-z) ≤ 0 := by
    apply le_of_tendsto_of_tendsto ((φ.continuous.tendsto _).comp hzu)
      (tendsto_sum_nat_add (fun j => φ (x j)))
    filter_upwards with k
    apply le_of_tendsto ((φ.continuous.tendsto _).comp (hlim k))
    filter_upwards with n
    apply (hφ.1 (show t k n ≤ s k n from inf_le_right)).trans
    unfold s
    rw [map_sum]
    exact ((summable_nat_add_iff k).mpr hs).sum_le_tsum (range n)
      (fun i _ => dual_nonneg_iff.mp (dual_mono_iff.mp hφ.1) _ (hp _))
  have hz : -z = 0 := hφ.eq_zero hz₀
    (le_antisymm hz₁ (dual_nonneg_iff.mp (dual_mono_iff.mp hφ.1) _ hz₀))
  rw [hz] at hzu
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_le_norm_of_abs_le_abs ((abs_of_nonneg (hp n)).le.trans
      ((hu₀ n).trans (le_abs_self _)))) (tendsto_zero_iff_norm_tendsto_zero.mp hzu)

theorem StrictPositive.order_null (hφ : StrictPositive φ) (hr : Q8.Reflexive Y)
    (x : ℕ → Y) (w : Y) (hp : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ w)
    (ht : Tendsto (fun i => φ (x i)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖x n‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hn
  have hbad := not_eventually.mp hn
  have hsel (n : ℕ) : ∃ k, ε ≤ ‖x k‖ ∧ φ (x k) ≤ (1/2 : ℝ)^n := by
    obtain ⟨k, hk, hφk⟩ := (hbad.and_eventually
      (ht.eventually (gt_mem_nhds (show (0 : ℝ) < (1/2 : ℝ)^n by positivity)))).exists
    exact ⟨k, by simpa [Real.dist_eq] using hk, hφk.le⟩
  choose k h₁ h₂ using hsel
  have hs : Summable (fun n => φ (x (k n))) := Summable.of_nonneg_of_le
    (fun i => dual_nonneg_iff.mp (dual_mono_iff.mp hφ.1) _ (hp _)) h₂ summable_geometric_two
  have h := summable_test hr hφ (x ∘ k) w (fun _ => hp _) (fun _ => hu _) hs
  exact hε.not_ge (ge_of_tendsto h (Eventually.of_forall h₁))

theorem StrictPositive.interval_small (hφ : StrictPositive φ) (hr : Q8.Reflexive Y)
    (w : Y) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x : Y, 0 ≤ x → x ≤ w → φ x ≤ δ → ‖x‖ < ε := by
  by_contra! h
  choose x hp hu hb hl using fun n : ℕ =>
    h ((1/2 : ℝ)^n) (by positivity)
  have ht := squeeze_zero
    (fun n => dual_nonneg_iff.mp (dual_mono_iff.mp hφ.1) _ (hp n))
    hb summable_geometric_two.tendsto_atTop_zero
  exact hε.not_ge (ge_of_tendsto (hφ.order_null hr x w hp hu ht) (Eventually.of_forall hl))

end BL.Q3
