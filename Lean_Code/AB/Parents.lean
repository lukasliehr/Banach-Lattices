import Lean_Code.AB.Global

/-!
# Moving each coefficient to its parent

An estimate for a fixed continuous function and a fixed code only tests
finitely many parents, independently of the covering list.
-/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace BL.AB

def parent : Entries → Path → ℝ
  | [], _ => 0
  | (t,a) :: l, u => (if t.tail = u then (a : ℝ) else 0) + parent l u

lemma parent_nn (l : Entries) (u : Path) : 0 ≤ parent l u := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    rw [parent]
    exact add_nonneg (by split <;> positivity) ih

lemma transfer (l : Entries) (F : Finset Path) (h : Path → ℝ) :
    ∑ u ∈ F, parent l u * h u =
      dot l (fun t => if t.tail ∈ F then h t.tail else 0) := by
  induction l with
  | nil => simp [parent]
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    simp only [parent, add_mul, Finset.sum_add_distrib, ih, dot_cons, ite_mul, zero_mul,
      Finset.sum_ite_eq, mul_ite, mul_zero]

lemma parent_cost {L : ℝ} (hL : 1 < L) (n : Level) (j : ℕ) (l : Entries) (F : Finset Path) :
    ∑ u ∈ F, parent l u * weight L n (j+1) u ≤ cost L n j l := by
  rw [transfer]
  apply dot_mono
  intro t
  split
  · exact weight_parent hL n j t
  · exact weight_nn hL n j t

lemma parent_bound {L : ℝ} (hL : 1 < L) (n : Level) (j : ℕ) (l : Entries) (u : Path) :
    parent l u ≤ cost L n j l / D L n.val := by
  rw [le_div_iff₀ (D_pos hL _)]
  have h := parent_cost hL n j l {u}
  rw [Finset.sum_singleton] at h
  exact (mul_le_mul_of_nonneg_left (weight_min hL _ _ u) (parent_nn l u)).trans h

private def known (k : ℕ) : Finset Path :=
  insert [] ((Set.finite_Iio k).preimage key_inj.injOn).toFinset

private def raise (v : Code) (k R : ℕ) : Code :=
  fun i => if i < k then v i else max (v i) R

private lemma raised_le (v : Code) (k : ℕ) (t : Path) :
    ∀ᶠ R in atTop, mark t (raise v k R) ≤
      if t.tail ∈ known k then mark t.tail v else 0 := by
  cases t with
  | nil => simp [known]
  | cons m t =>
    filter_upwards [eventually_gt_atTop m] with R hR
    change mark (m :: t) (raise v k R) ≤ if t ∈ known k then mark t v else 0
    split_ifs with h
    · have hle : v ≤ raise v k R := by
        intro i
        unfold raise
        split
        · exact le_rfl
        · exact le_max_left _ _
      exact (mark_child t _ _).trans (mark_anti t hle)
    · have hkey : ¬ key t < k := fun ht => h
        (Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr ht))
      have hh : ¬ raise v k R (key t) ≤ m := by
        simp only [raise, if_neg hkey]
        exact (hR.trans_le (le_max_right _ R)).not_ge
      rw [mark_cons, if_neg hh]

private lemma raised_eval (v : Code) (k : ℕ) (l : Entries) :
    ∀ᶠ R in atTop, eval l (raise v k R) ≤ ∑ t ∈ known k, parent l t * mark t v := by
  simp only [transfer]
  induction l with
  | nil => simp [eval]
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    filter_upwards [raised_le v k t, ih] with R hR hl
    unfold eval
    rw [dot_cons, dot_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left hR a.property) hl

/-- The order of quantifiers is crucial. The finite set can be chosen
before either the larger function or its covering coefficients. -/
theorem finite_test (n : Level) (a : E) (v : Code) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset Path, ∀ b : E, a ≤ b → ∀ l, cover n l b →
      a (point n v) - η ≤ ∑ t ∈ F, parent l t * mark t v := by
  obtain ⟨k, hk⟩ := point_cont n v a hη
  refine ⟨known k, fun b hab l hl => ?_⟩
  obtain ⟨R, hR⟩ := (raised_eval v k l).exists
  have hh := hk (raise v k R) (fun i hi => if_pos hi)
  exact hh.trans ((ContinuousMap.le_def.mp hab _).trans
    ((le_abs_self _).trans ((hl _).trans hR)))

end BL.AB
