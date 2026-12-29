import Lean_Code.CM.Base.Evaluation

/-! A near-maximal selector suffices even for infinitely many rows per level. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base

theorem near_max (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i) {C : ℝ} (hb : ∀ i, f i ≤ C) :
    ∃ i, ∀ j, f j ≤ 2*f i := by
  let M := sSup (Set.range f)
  have he (j) : f j ≤ M := le_csSup (show BddAbove (range f) from
    ⟨C, by rintro _ ⟨i,rfl⟩; exact hb _⟩) (mem_range_self j)
  by_cases hm : 0 < M
  · obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (range_nonempty f)
      (show M/2 < M by linarith)
    exact ⟨i,fun j => (he j).trans (by linarith)⟩
  · exact ⟨0,fun j => (he j).trans (by linarith [hn 0])⟩

theorem split_level {x : Y} (hx : Scalar x) (n : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i l, min (weight n) (weight i) * |sc x i l| ≤ M) :
    K inc (weight n) x ≤ 2*M := by
  let a (i l : ℕ) := if i < n then sc x i l else 0
  have ha (i l : ℕ) : weight i * |a i l| ≤ M := by
    unfold a
    split
    next hi => simpa only [min_eq_right (weight_mono hi.le)] using h i l
    next => simpa
  let u := source a hm ha
  have hu : ‖u‖ ≤ M := source_bound _ _ _
  have hv : ‖x - inc u‖ ≤ M / weight n := by
    apply bounds _ (div_nonneg hm (weight_pos _).le)
    · intro i l
      rw [sc_sub,show sc (inc u) i l = a i l from inc_source _ _ _ _ _]
      unfold a
      split
      · simpa only [sub_self,abs_zero] using div_nonneg hm (weight_pos n).le
      next hi =>
        rw [sub_zero, le_div_iff₀' (weight_pos n)]
        simpa only [min_eq_left (weight_mono (not_lt.mp hi))] using h i l
    · intro g q t
      rw [ax_sub,hx g q t,inc_ax,sub_zero,abs_zero]
      exact div_nonneg hm (weight_pos _).le
  apply (k_le inc (weight_pos n) x u).trans
  have hv' := (le_div_iff₀' (weight_pos n)).mp hv
  linarith

theorem envelope {x y : Y} (hx : Scalar x)
    (hdom : ∀ t : ℝ, 0 < t → K inc t y ≤ K inc t x) :
    ∃ (g : Sel) (i : ℕ → ℕ), ∀ n l, weight n * |sc y n l| ≤
      8 * min (weight n) (weight (i n)) * |sc x (i n) (g (i n))| := by
  choose g hg using fun n => near_max (fun l => |sc x n l|) (fun _ => abs_nonneg _) (sc_le x n)
  let f (n j : ℕ) := min (weight n) (weight j) * |sc x j (g j)|
  have hf (n j) : 0 ≤ f n j :=
    mul_nonneg (le_min (weight_pos _).le (weight_pos _).le) (abs_nonneg _)
  have hb (n j) : f n j ≤ weight n * ‖x‖ :=
    mul_le_mul (min_le_left ..) (sc_le _ _ _) (abs_nonneg _) (weight_pos _).le
  choose i hi using fun n => near_max (f n) (hf n) (hb n)
  refine ⟨g,i,fun n l => ?_⟩
  have hd (j k) : min (weight n) (weight j) * |sc x j k| ≤ 4 * f n (i n) := by
    have hh := mul_le_mul_of_nonneg_left (hg j k) (le_min (weight_pos n).le (weight_pos j).le)
    have hu := hi n j
    unfold f at hu ⊢
    linarith
  apply ((k_eval y n l).trans (hdom _ (weight_pos n))).trans
  apply (split_level hx n (mul_nonneg (by norm_num) (hf n _)) hd).trans
  unfold f
  exact le_of_eq (by ring)

structure Coeff where
  g : Sel
  i : ℕ → ℕ
  c : ℕ → ℕ → ℝ
  small : ∀ n l, |c n l| ≤ 8
  weighted : ∀ n l, weight n * |c n l| ≤ 8 * weight (i n)

theorem coefficients {x y : Y} (hx : Scalar x)
    (hdom : ∀ t : ℝ, 0 < t → K inc t y ≤ K inc t x) :
    ∃ d : Coeff, ∀ n l, d.c n l * sc x (d.i n) (d.g (d.i n)) = sc y n l := by
  obtain ⟨g,i,h⟩ := envelope hx hdom
  let b n := sc x (i n) (g (i n))
  let c n l := sc y n l / b n
  have hv n l : weight n * |c n l| ≤ 8 * min (weight n) (weight (i n)) := by
    unfold c
    by_cases hn : b n = 0
    · rw [hn,div_zero,abs_zero,mul_zero]
      exact mul_nonneg (by norm_num) (le_min (weight_pos _).le (weight_pos _).le)
    rw [abs_div,← mul_div_assoc,div_le_iff₀ (abs_pos.mpr hn)]
    exact h _ _
  have hs n l : |c n l| ≤ 8 := by
    apply le_of_mul_le_mul_left _ (weight_pos n)
    rw [mul_comm (weight n) 8]
    exact (hv n l).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
  have hw n l : weight n * |c n l| ≤ 8 * weight (i n) :=
    (hv n l).trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
  refine ⟨⟨g,i,c,hs,hw⟩,fun n l => ?_⟩
  change sc y n l / b n * b n = sc y n l
  by_cases hn : b n = 0
  · rw [hn, mul_zero]
    have hh : weight n * |sc y n l| ≤ 8 * min (weight n) (weight (i n)) * |b n| := h n l
    rw [hn,abs_zero,mul_zero] at hh
    exact (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hh (weight_pos n))).symm
  exact div_mul_cancel₀ _ hn

end BL.CM.Base
