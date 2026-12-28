import Lean_Code.AM.Selection.Defs

/-! # Summable rows and simultaneous convergence -/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

abbrev Row := ℕ → V

/-- A uniformly bounded sequence of absolutely summable rows. -/
structure Bounded (a : ℕ → Row) (M : ℝ) : Prop where
  summ : ∀ n, Summable fun l => ‖a n l‖
  total : ∀ n, (∑' l, ‖a n l‖) ≤ M

theorem Bounded.reindex {a : ℕ → Row} {M : ℝ} (h : Bounded a M) (r : ℕ → ℕ) :
    Bounded (a ∘ r) M := ⟨fun n => h.summ (r n), fun n => h.total (r n)⟩

theorem Bounded.nonneg {a : ℕ → Row} {M : ℝ} (h : Bounded a M) : 0 ≤ M :=
  (tsum_nonneg (fun _ => norm_nonneg _)).trans (h.total 0)

theorem Bounded.coord {a : ℕ → Row} {M : ℝ} (h : Bounded a M) (n i : ℕ) :
    ‖a n i‖ ≤ M :=
  ((h.summ n).le_tsum i (fun _ _ => norm_nonneg _)).trans (h.total n)

theorem dot_bound (x y : V) : ‖x ⬝ᵥ y‖ ≤ 2 * ‖y‖ * ‖x‖ := by
  rw [dotProduct, Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  have h (i : Fin 2) : ‖x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add (h 0) (h 1)).trans_eq (by ring)

theorem dot_unit {x y : V} (hy : ‖y‖ ≤ 1) : ‖x ⬝ᵥ y‖ ≤ 2 * ‖x‖ := by
  refine (dot_bound x y).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hy) (norm_nonneg _)

theorem pair_summ {a y : Row} (ha : Summable fun l => ‖a l‖) {R : ℝ}
    (hy : ∀ l, ‖y l‖ ≤ R) : Summable fun l => a l ⬝ᵥ y l := by
  apply Summable.of_norm_bounded (ha.mul_left (2 * R))
  intro i
  exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hy i) (by norm_num)) (norm_nonneg _))

theorem pair_bound {a y : Row} (ha : Summable fun l => ‖a l‖)
    (hy : ∀ l, ‖y l‖ ≤ 1) : |pairing a y| ≤ 2 * ∑' l, ‖a l‖ := by
  rw [pairing, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (ha.hasSum.mul_left 2) (fun l => dot_unit (hy l))

theorem pair_sub {a b y : Row} (ha : Summable fun l => ‖a l‖)
    (hb : Summable fun l => ‖b l‖) {R : ℝ} (hy : ∀ l, ‖y l‖ ≤ R) :
    pairing (a - b) y = pairing a y - pairing b y := by
  simp only [pairing, Pi.sub_apply, sub_dotProduct]
  exact (pair_summ ha hy).tsum_sub (pair_summ hb hy)

def mass (a : Row) (s : Set ℕ) := ∑' l, s.indicator (fun k => ‖a k‖) l

theorem mass_nonneg (a : Row) (s : Set ℕ) : 0 ≤ mass a s := by
  apply tsum_nonneg
  intro l
  by_cases h : l ∈ s <;> simp [h]

theorem restricted {a : Row} (ha : Summable fun l => ‖a l‖) (s : Set ℕ) :
    Summable (s.indicator fun l => ‖a l‖) :=
  Summable.of_nonneg_of_le (fun l => by by_cases h : l ∈ s <;> simp [h])
    (fun l => by by_cases h : l ∈ s <;> simp [h]) ha

theorem mass_le {a : Row} (ha : Summable fun l => ‖a l‖) (s : Set ℕ) :
    mass a s ≤ ∑' l, ‖a l‖ :=
  (restricted ha s).tsum_le_tsum (fun l => by by_cases h : l ∈ s <;> simp [h]) ha

theorem mass_Iio (a : Row) (m : ℕ) :
    mass a (Iio m) = ∑ l ∈ Finset.range m, ‖a l‖ := by
  have he : Iio m = (Finset.range m : Set ℕ) := by ext; simp
  rw [he, mass, ← sum_eq_tsum_indicator]

theorem mass_tail {a : Row} (ha : Summable fun l => ‖a l‖) :
    Tendsto (fun m => mass a (Ici m)) atTop (𝓝 0) := by
  have he (m : ℕ) : mass a (Ici m) = (∑' l, ‖a l‖) - ∑ l ∈ Finset.range m, ‖a l‖ := by
    rw [← mass_Iio, eq_sub_iff_add_eq, mass, mass,
      ← (restricted ha _).tsum_add (restricted ha _)]
    apply tsum_congr
    intro l
    by_cases h : m ≤ l <;> simp [h, not_lt.mpr, lt_of_not_ge]
  simp_rw [he]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' l, ‖a l‖)).sub ha.hasSum.tendsto_sum_nat

theorem mass_initial {a : ℕ → Row}
    (hz : ∀ l, Tendsto (fun n => a n l) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => mass (a n) (Iio m)) atTop (𝓝 0) := by
  simp_rw [mass_Iio]
  simpa using tendsto_finsetSum (Finset.range m) (fun i _ => (hz i).norm)

/-- Bound a series by a finite initial segment and an arbitrary second set. -/
theorem sum_control {a : Row} (ha : Summable fun l => ‖a l‖)
    (s t : Set ℕ) {u v : ℝ} (_hu : 0 ≤ u) (hv : 0 ≤ v) {g : ℕ → ℝ}
    (hs : ∀ l ∈ s, ‖g l‖ ≤ u * ‖a l‖) (ht : ∀ l ∉ s, l ∈ t → ‖g l‖ ≤ v * ‖a l‖)
    (hz : ∀ l ∉ s, l ∉ t → g l = 0) :
    |∑' l, g l| ≤ u * mass a s + v * mass a t := by
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded
    (((restricted ha s).hasSum.mul_left u).add ((restricted ha t).hasSum.mul_left v)) ?_
  intro l
  by_cases hl : l ∈ s
  · rw [indicator_of_mem hl]
    refine (hs l hl).trans (le_add_of_nonneg_right (mul_nonneg hv ?_))
    by_cases h : l ∈ t <;> simp [h]
  · rw [indicator_of_notMem hl, mul_zero, zero_add]
    by_cases h : l ∈ t
    · rw [indicator_of_mem h]; exact ht l hl h
    · simp [hz l hl h, h]

/-- Simultaneous subsequence selection by compactness of a countable product. -/
theorem diagonal {ι X : Type*} [Countable ι] [NormedAddCommGroup X] [ProperSpace X]
    (g : ℕ → ι → X) {M : ℝ} (h : ∀ n i, ‖g n i‖ ≤ M) :
    ∃ (r : ℕ → ℕ) (a : ι → X), StrictMono r ∧
      ∀ i, Tendsto (fun n => g (r n) i) atTop (𝓝 (a i)) := by
  have hc := isCompact_univ_pi (fun _ : ι => isCompact_closedBall (0 : X) M)
  obtain ⟨a, _, r, hr, ht⟩ := hc.tendsto_subseq (x := g)
    (fun n i _ => by simpa [Metric.mem_closedBall] using h n i)
  exact ⟨r, a, hr, tendsto_pi_nhds.mp ht⟩

end BL.Q5.Select
