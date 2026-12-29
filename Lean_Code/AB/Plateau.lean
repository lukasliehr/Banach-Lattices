import Lean_Code.AB.Global

/-! # Exact norm values on continuous plateaux -/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace BL.AB

def bump (n : Level) : E :=
  ⟨fun x => max 0 (min 1 (min (4 * theta n x) (2 * (1 - theta n x)))),
    by unfold theta; fun_prop⟩

lemma bump_nonneg (n : Level) : 0 ≤ bump n :=
  ContinuousMap.le_def.mpr fun _ => le_max_left _ _

lemma bump_le (n : Level) : bump n ≤ 1 :=
  ContinuousMap.le_def.mpr fun _ => max_le zero_le_one (min_le_left _ _)

lemma bump_off (n : Level) (x : X) (hx : x ∉ I n.val) : bump n x = 0 := by
  apply max_eq_left
  apply min_le_of_right_le
  by_cases h : d n.val < x.val
  · have hh : 2 * d n.val ≤ x.val := le_of_not_gt fun hu => hx ⟨h, hu⟩
    have ht : 2 ≤ x.val / d n.val := (le_div_iff₀ (d_pos _)).mpr hh
    apply min_le_of_right_le
    unfold theta
    linarith
  · have ht := div_le_one_of_le₀ (le_of_not_gt h) (d_pos _).le
    apply min_le_of_left_le
    unfold theta
    linarith

def plateauCode (r : ℕ) : Code := fun i => if i = 0 then 1 else r

lemma bump_point (n : Level) (r : ℕ) : bump n (point n (plateauCode r)) = 1 := by
  have ht := addr_interval (plateauCode r)
  have he : plateauCode r 0 = 1 := rfl
  rw [he] at ht
  norm_num [d] at ht
  unfold bump
  simp only [ContinuousMap.coe_mk, theta_point]
  apply le_antisymm (max_le zero_le_one (min_le_left _ _))
  exact le_max_of_le_right (le_min le_rfl (le_min (by linarith [ht.1]) (by linarith [ht.2])))

lemma bump_max (n : Level) : localMax n (bump n) = 1 := by
  apply le_antisymm
  · apply localMax_le
    intro v
    rw [abs_of_nonneg (show 0 ≤ bump n _ from ContinuousMap.le_def.mp (bump_nonneg n) _)]
    exact ContinuousMap.le_def.mp (bump_le n) _
  · have h := point_le_max n (bump n) (plateauCode 0)
    rwa [bump_point, abs_one] at h

lemma bump_max_other {n m : Level} (hne : m ≠ n) : localMax m (bump n) = 0 := by
  apply le_antisymm _ (localMax_nonneg _ _)
  apply localMax_le
  intro v
  rw [bump_off n _ (fun hx => hne (I_unique (point_mem m v) hx)), abs_zero]

/-- Every path of positive length is excluded by a sufficiently large
root coordinate. The plateau coordinate is left unchanged. -/
lemma mark_plateau (t : Path) (ht : t ≠ []) :
    ∀ᶠ r in atTop, mark t (plateauCode r) = 0 := by
  induction t with
  | nil => exact (ht rfl).elim
  | cons m t ih =>
    by_cases h : t = []
    · subst t
      filter_upwards [eventually_gt_atTop m] with r hr
      simp only [mark_cons, plateauCode, key, Nat.succ_ne_zero, if_false]
      exact if_neg hr.not_ge
    · filter_upwards [ih h] with r hr
      simp [hr]

variable {L : ℝ} (hL : 1 < L)

include hL

private lemma root_cost (n : Level) (j : ℕ) (l : Entries) :
    ∀ᶠ r in atTop, D L (min n.val j) * eval l (plateauCode r) ≤ cost L n j l := by
  induction l with
  | nil => simp [eval, cost]
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    have ht : ∀ᶠ r in atTop,
        D L (min n.val j) * mark t (plateauCode r) ≤ weight L n j t := by
      by_cases h : t = []
      · subst t; simp
      filter_upwards [mark_plateau t h] with r hr
      rw [hr, mul_zero]
      exact weight_nn hL _ _ _
    filter_upwards [ht, ih] with r hr hl
    unfold eval cost at *
    rw [dot_cons, dot_cons, mul_add, mul_left_comm _ (a:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hr a.property) hl

theorem bump_stage (n : Level) (j : ℕ) : globalNorm L j (bump n) = D L (min n.val j) := by
  apply le_antisymm
  · apply supGauge_le
    intro m
    apply le_trans (piece_root hL m j (bump n))
    by_cases h : m = n
    · subst m; simp [bump_max]
    rw [bump_max_other h, mul_zero]
    exact (D_pos hL _).le
  apply le_trans _ (le_global hL n j (bump n))
  apply le_piece
  intro l hl
  obtain ⟨r, hr⟩ := (root_cost hL n j l).exists
  have hh := hl (plateauCode r)
  rw [bump_point, abs_one] at hh
  exact (le_mul_of_one_le_right (D_pos hL _).le hh).trans hr

theorem bump_minorant (n : Level) : minorant L (bump n) = D L n.val := by
  apply le_antisymm
  · exact (minorant_le hL n.val _).trans_eq (by rw [bump_stage hL, min_self])
  · simpa only [bump_max, mul_one] using le_minorant hL n (bump n)

end BL.AB
