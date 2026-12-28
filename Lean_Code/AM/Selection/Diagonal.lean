import Lean_Code.AM.Selection.Rows

/-!
# Sparsifying the diagonal

Assign a disjoint interval to each selected row. Its mass outside that
interval tends to zero, and no other selected index lies inside. This
works for every subsequent choice of colors on the selected set.
-/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

theorem offDiagonal {a : ℕ → Row} {M : ℝ} (ha : Bounded a M)
    (hz : ∀ l, Tendsto (fun n => a n l) atTop (𝓝 0))
    {u : ℕ → ℕ} (hu : StrictMono u) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ y : Row, (∀ l, ‖y l‖ ≤ 1) → (∀ l ∉ range (u ∘ r), y l = 0) →
      Tendsto (fun j => pairing (a (r j)) y - a (r j) (u (r j)) ⬝ᵥ y (u (r j)))
        atTop (𝓝 0) := by
  let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
  have he (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have pick (j l : ℕ) : ∃ n, l ≤ u n ∧ mass (a n) (Iio l) < ε j :=
    ((hu.tendsto_atTop.eventually (eventually_ge_atTop l)).and
      ((mass_initial hz l).eventually_lt_const (he j))).exists
  choose p hp hmass using pick
  have stop (j l : ℕ) :
      ∃ m, u (p j l) < m ∧ mass (a (p j l)) (Ici m) < ε j :=
    ((eventually_gt_atTop (u (p j l))).and
      ((mass_tail (ha.summ (p j l))).eventually_lt_const (he j))).exists
  choose q hq htail using stop
  let L : ℕ → ℕ := Nat.rec 0 (fun j l => q j l)
  let r (j : ℕ) := p j (L j)
  have hl (j : ℕ) : L j ≤ u (r j) := hp _ _
  have hr (j : ℕ) : u (r j) < L (j+1) := hq j (L j)
  have hlm : StrictMono L := strictMono_nat_of_lt_succ fun j => (hl j).trans_lt (hr j)
  have hrm : StrictMono r := strictMono_nat_of_lt_succ fun j =>
    hu.lt_iff_lt.mp ((hr j).trans_le (hl (j+1)))
  refine ⟨r, hrm, ?_⟩
  intro y hy hy0
  have bound (j : ℕ) :
      |pairing (a (r j)) y - a (r j) (u (r j)) ⬝ᵥ y (u (r j))| ≤ 4 * ε j := by
    let g (l : ℕ) := if l = u (r j) then 0 else a (r j) l ⬝ᵥ y l
    have hg (l : ℕ) : ‖g l‖ ≤ 2 * ‖a (r j) l‖ := by
      unfold g
      split
      · rw [norm_zero]; positivity
      · exact dot_unit (hy l)
    have hzero (l : ℕ) (hl' : l ∉ Iio (L j)) (hr' : l ∉ Ici (L (j+1))) : g l = 0 := by
      have h₁ : L j ≤ l := le_of_not_gt hl'
      have h₂ : l < L (j+1) := lt_of_not_ge hr'
      by_cases h : l ∈ range (u ∘ r)
      · obtain ⟨k, rfl⟩ := h
        change L j ≤ u (r k) at h₁
        change u (r k) < L (j+1) at h₂
        have hkj : k = j := by
          rcases lt_trichotomy k j with hkj | hkj | hkj
          · exact ((hr k).not_ge ((hlm.monotone hkj).trans h₁)).elim
          · exact hkj
          · exact (h₂.not_ge ((hlm.monotone hkj).trans (hl k))).elim
        simp [g, hkj]
      · simp [g, hy0 _ h]
    have hsmall := sum_control (ha.summ (r j)) (Iio (L j)) (Ici (L (j+1)))
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)
      (g := g) (fun l _ => hg l) (fun l _ _ => hg l) hzero
    have h₁ : mass (a (r j)) (Iio (L j)) < ε j := hmass _ _
    have h₂ : mass (a (r j)) (Ici (L (j+1))) < ε j := htail j (L j)
    have heq : pairing (a (r j)) y - a (r j) (u (r j)) ⬝ᵥ y (u (r j)) = ∑' l, g l := by
      rw [pairing, (pair_summ (ha.summ (r j)) hy).tsum_eq_add_tsum_ite (u (r j)),
        add_sub_cancel_left]
    rw [heq]
    exact hsmall.trans (by linarith)
  have ht : Tendsto (fun j => 4 * ε j) atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [ht.eventually_lt_const hδ] with j hj
  rw [Real.dist_eq, sub_zero]
  exact (bound j).trans_lt hj

end BL.Q5.Select
