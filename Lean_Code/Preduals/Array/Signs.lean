import Lean_Code.Preduals.Array.Estimates

/-! # Choosing finite signs to control a diagonal of an array -/

open Finset
open scoped Classical
noncomputable section
namespace BL.A3
variable {D : Coordinate} {K : Type} {c : Coloring D K}

private theorem fourth {a b d : ℝ} (ha : 0 ≤ a) (h : 2*a ≤ b+d) :
    2 * a ^ 4 ≤ b^4 + d^4 := by
  have hh : 2*a^2 ≤ b^2 + d^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (b-d)]
  nlinarith [pow_le_pow_left₀ (by positivity) hh 2, sq_nonneg (b^2 - d^2)]

private theorem fourth_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    2 * ‖x‖^4 ≤ ‖x+y‖^4 + ‖x-y‖^4 := by
  refine fourth (norm_nonneg _) ?_
  have h := norm_add_le (x+y) (x-y)
  rw [show x+y+(x-y) = x+x by abel, ← two_smul ℝ x, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h

private theorem fourth_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    2 * ‖y‖^4 ≤ ‖x+y‖^4 + ‖x-y‖^4 := by
  rw [norm_sub_rev, add_comm x y]
  exact fourth_add y x

namespace Arrays

private theorem choose_sign (r : Finset K) (a : K) (t : K → K) (z y : Arrays c) :
    ∃ b : ℝ, |b| ≤ 1 ∧
      (∑ i ∈ r, ‖z.val (t i)‖^4) + ‖y.val (t a)‖^4 ≤
      (∑ i ∈ r, ‖(z + b • y).val (t i)‖^4) + ‖(z + b • y).val (t a)‖^4 := by
  have h := sum_le_sum (s := r) fun i _ => fourth_add (z.val (t i)) (y.val (t i))
  rw [← mul_sum, sum_add_distrib] at h
  have ha := fourth_sub (z.val (t a)) (y.val (t a))
  by_cases hb : (∑ i ∈ r, ‖z.val (t i)‖^4) + ‖y.val (t a)‖^4 ≤
      (∑ i ∈ r, ‖z.val (t i) + y.val (t i)‖^4) + ‖z.val (t a) + y.val (t a)‖^4
  · exact ⟨1, by simp, by simpa using hb⟩
  · refine ⟨-1, by simp, ?_⟩
    simp only [neg_smul, one_smul, ← sub_eq_add_neg, val_sub, Pi.sub_apply]
    linarith only [h,ha,hb]

private theorem choose_aux (t : K → K) (x : K → Arrays c) (s r : Finset K)
    (hr : Disjoint r s) (z : Arrays c) :
    ∃ e : K → ℝ, (∀ i, |e i| ≤ 1) ∧
      (∑ i ∈ r, ‖z.val (t i)‖^4) + (∑ i ∈ s, ‖(x i).val (t i)‖^4) ≤
      ∑ i ∈ r ∪ s, ‖(z + ∑ j ∈ s, e j • x j).val (t i)‖^4 := by
  induction s using Finset.induction_on generalizing z r with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨hn,hs⟩ := disjoint_insert_right.mp hr
    obtain ⟨b,hb,h⟩ := choose_sign r a t z (x a)
    obtain ⟨e,he,he'⟩ := ih (Insert.insert a r) (disjoint_insert_left.mpr ⟨ha,hs⟩) (z+b • x a)
    refine ⟨Function.update e a b, fun i => ?_, ?_⟩
    · by_cases hi : i = a <;> simp [hi,hb,he]
    rw [sum_insert ha, sum_insert ha, Function.update_self]
    have eq : ∑ j ∈ s, Function.update e a b j • x j = ∑ j ∈ s, e j • x j :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]
    rw [eq, ← add_assoc z, union_insert, ← insert_union]
    rw [sum_insert hn] at he'
    refine le_trans ?_ he'
    linarith only [h]

theorem signs (t : K → K) (x : K → Arrays c) (s : Finset K) :
    ∃ e : K → ℝ, (∀ i, |e i| ≤ 1) ∧
      (∑ i ∈ s, ‖(x i).val (t i)‖^4) ≤
      ∑ i ∈ s, ‖(∑ j ∈ s, e j • x j).val (t i)‖^4 := by
  simpa using choose_aux t x s ∅ (by simp) 0

end Arrays
end BL.A3
