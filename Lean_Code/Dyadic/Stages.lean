import Lean_Code.Dyadic.Space.Chains

/-!
# Sparse windows of active dyadic levels

Only one window of levels in each of a sequence of groups is active.
The widths may grow arbitrarily fast. A slowly decaying sequence of
base coefficients controls the mean at the end of the preceding window.
-/

open Filter Topology Finset
open scoped Classical
noncomputable section
namespace BL.Q8.Stage

def height (k : ℕ) : ℝ := (k+1).factorial

theorem height_succ (k : ℕ) : height (k+1) = ((k:ℝ)+2) * height k := by
  simp only [height, Nat.factorial_succ (k+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem height_ge (k : ℕ) : 1 ≤ height k := by
  unfold height
  exact_mod_cast (show 1 ≤ (k+1).factorial from Nat.factorial_pos _)

theorem height_pos (k : ℕ) : 0 < height k := zero_lt_one.trans_le (height_ge _)

theorem height_grow (k : ℕ) : 2 * height k ≤ height (k+1) := by
  rw [height_succ]
  gcongr
  · exact (height_pos _).le
  · simp

theorem height_tendsto : Tendsto height atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro k
  induction k with
  | zero => simp [height]
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith [height_ge k,height_grow k]

theorem height_sum (k : ℕ) : ∑ j ∈ range (k+1), height j ^ 2 ≤ 2 * height k ^ 2 := by
  induction k with
  | zero => simp [height]
  | succ k ih =>
    rw [sum_range_succ]
    nlinarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) (height_pos k).le)
      (height_grow k) 2]

theorem mesh_le (k : ℕ) : mesh k ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)

theorem mesh_anti : Antitone mesh :=
  antitone_nat_of_succ_le fun n => by rw [mesh_succ]; linarith [mesh_pos n]

theorem mesh_sum (s : Finset ℕ) (k : ℕ) (hs : ∀ i ∈ s, k ≤ i) :
    ∑ i ∈ s, mesh i ≤ 2 * mesh k := by
  have he (m : ℕ) : ∑ j ∈ range m, mesh (k+j) = 2 * mesh k - 2 * mesh (k+m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, ← Nat.add_assoc, mesh_succ]; ring
  let m := s.sup id + 1
  let t := (range m).image (k + ·)
  have ht : s ⊆ t := by
    intro i hi
    have hu : i ≤ s.sup id := le_sup (f := id) hi
    exact mem_image.mpr ⟨i-k, mem_range.mpr (by unfold m; omega), Nat.add_sub_of_le (hs i hi)⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg ht fun i _ _ => (mesh_pos i).le) ?_
  unfold t
  rw [sum_image (add_right_injective k).injOn, he]
  exact sub_le_self _ (mul_nonneg (by norm_num) (mesh_pos _).le)


private def widthMin (k : ℕ) :=
  ⌈height k ^ 2 / (mesh k * mesh (k+1)^2)⌉₊ + 1

def width (k : ℕ) := ∑ j ∈ range (k+1), widthMin j

theorem width_pos (k : ℕ) : 0 < width k := by
  rw [width,sum_range_succ]
  exact Nat.add_pos_right _ (Nat.succ_pos _)

theorem width_strict : StrictMono width := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold width
  rw [sum_range_succ _ (k+1)]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem width_bound (k : ℕ) :
    height k ^ 2 ≤ (width k : ℝ) * (mesh k * mesh (k+1)^2) := by
  have hw : widthMin k ≤ width k := by rw [width,sum_range_succ]; omega
  apply (div_le_iff₀ (mul_pos (mesh_pos _) (pow_pos (mesh_pos _) _))).mp
  exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hw)

def first (k : ℕ) := start (width k)
def stop (k : ℕ) := first k + width k
def levels (k : ℕ) := Ico (first k) (stop k)

theorem first_strict : StrictMono first := start_strict.comp width_strict

theorem first_pos (k : ℕ) : 0 < first k := (width_pos k).trans_le (start_strict.id_le _)

theorem first_lt_stop (k : ℕ) : first k < stop k := Nat.lt_add_of_pos_right (width_pos k)

theorem stop_le (k : ℕ) : stop k ≤ start (width k + 1) := by
  have hw : width k ≤ start (width k) := start_strict.id_le _
  exact (Nat.add_le_add_left hw _).trans (by unfold first; rw [← two_mul]; exact start_double _)

theorem ordered {k j : ℕ} (h : k < j) : stop k ≤ first j :=
  (stop_le k).trans (start_strict.monotone (width_strict h))


theorem levels_card (k : ℕ) : (levels k).card = width k := by
  simp [levels, stop]

theorem levels_group {k n : ℕ} (hn : n ∈ levels k) : group n = width k :=
  group_eq.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.trans_le (stop_le _)⟩

theorem unique {k j n : ℕ} (hk : n ∈ levels k) (hj : n ∈ levels j) : k = j :=
  width_strict.injective ((levels_group hk).symm.trans (levels_group hj))

theorem pos_of_level {k n : ℕ} (hn : n ∈ levels k) : 0 < n :=
  (first_pos k).trans_le (mem_Ico.mp hn).1

def factor (k : ℕ) (r : ℝ) := r / Real.sqrt (width k)

theorem factor_sq (k : ℕ) (r : ℝ) : (width k : ℝ) * factor k r ^ 2 = r^2 := by
  rw [factor,div_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel₀]
  exact_mod_cast (width_pos k).ne'

theorem factor_nn (k : ℕ) {r : ℝ} (h : 0 ≤ r) : 0 ≤ factor k r := by
  unfold factor
  positivity

theorem factor_mono (k : ℕ) : Monotone (factor k) :=
  fun _ _ h => div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)


/-- The levels outside the selected windows have zero contribution,
except possibly the single top cell. -/
theorem collect (s : Finset Cell) (F : Cell → ℝ)
    (h : ∀ i ∈ s, F i ≠ 0 → i = root ∨ ∃ k, level i ∈ levels k) :
    ∃ r : Finset ℕ, (∑ i ∈ s, F i) = (if root ∈ s then F root else 0) +
      ∑ k ∈ r, ∑ i ∈ s with level i ∈ levels k, F i := by
  let r := range (s.sup level + 1)
  have he (i : Cell) (hi : i ∈ s) :
      F i = (if i = root then F i else 0) +
      ∑ k ∈ r, if level i ∈ levels k then F i else 0 := by
    by_cases hz : F i = 0
    · simp [hz]
    rcases h i hi hz with rfl | ⟨k,hk⟩
    · have h0 (j) : level root ∉ levels j :=
        fun hj => (lt_irrefl 0) (pos_of_level hj)
      simp [h0]
    · have hne : i ≠ root := by
        rintro rfl
        exact (lt_irrefl 0) (pos_of_level hk)
      have hm : k ∈ r := mem_range.mpr (Nat.lt_succ_iff.mpr
        ((first_strict.id_le k).trans ((mem_Ico.mp hk).1.trans (le_sup hi))))
      rw [if_neg hne, zero_add, sum_eq_single_of_mem k hm, if_pos hk]
      intro j _ hj
      exact if_neg fun ht => hj (unique ht hk)
  refine ⟨r,?_⟩
  rw [sum_congr rfl he, sum_add_distrib, sum_comm (s := s) (t := r)]
  simp only [sum_filter]
  simp

/-- A coefficient bound for one complete active window. -/
theorem sum_window (k : ℕ) (u : Cell → ℝ) (r C : ℝ)
    (h : ∀ n ∈ levels k, ∑ i : Node n, u ⟨n,i⟩ ^ 2 ≤ factor k r ^ 2 * C) :
    ∑ i ∈ cells (levels k), u i ^ 2 ≤ r^2 * C := by
  rw [cells_sum]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const, levels_card, nsmul_eq_mul, ← mul_assoc, factor_sq]

end BL.Q8.Stage

