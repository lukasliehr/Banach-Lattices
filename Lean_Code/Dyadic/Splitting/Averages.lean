import Lean_Code.Dyadic.Splitting.Defs

/-! # Algebra of the successive finite averages -/

open Finset
noncomputable section
namespace BL.Q6.Splitting

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : ℕ → X →L[ℝ] X} {c : ℕ → ℕ → ℝ} {s : ℕ → Finset ℕ}

/-- The algebraic hypotheses on a tower and the averages of its levels. -/
structure Data (E : ℕ → X →L[ℝ] X) (c : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ) : Prop where
  tower : ∀ i j x, E i (E j x) = E (min i j) x
  mass : ∀ j, ∑ i ∈ s j, c j i = 1
  order : ∀ j k, j < k → ∀ i ∈ s j, ∀ l ∈ s k, i < l

def prev (A : ℕ → X →L[ℝ] X) : ℕ → X →L[ℝ] X
  | 0 => 0
  | j+1 => A j

def triple (A : ℕ → X →L[ℝ] X) (j : ℕ) : X →L[ℝ] X :=
  prev A j + A j + A (j+1)

def last (s : ℕ → Finset ℕ) (j : ℕ) := (s j).sup id

theorem telescope (E : ℕ → X →L[ℝ] X) (c : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)
    (n : ℕ) (x : X) : ∑ j ∈ range (n+1), diff E c s j x = avg E c s n x := by
  induction n with
  | zero => simp [diff_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, diff_succ, _root_.sub_apply, add_sub_cancel]

theorem triple_diff (E : ℕ → X →L[ℝ] X) (c : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)
    (j : ℕ) : triple (diff E c s) j = avg E c s (j+1) - prev (prev (avg E c s)) j := by
  match j with
  | 0 | 1 | _+2 => simp only [triple,prev,diff]; abel

namespace Data
variable (d : Data E c s)
include d

lemma nonempty (j) : (s j).Nonempty := by
  by_contra hn
  have hh := d.mass j
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hh
  exact zero_ne_one hh

lemma id_le {j i : ℕ} (hi : i ∈ s j) : j ≤ i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    obtain ⟨l,hl⟩ := d.nonempty j
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hl) (d.order j (j+1) (by omega) l hl i hi))

lemma before_last {j k : ℕ} (h : j ≤ k) (i : ℕ) (hi : i ∈ s j) : i ≤ last s k := by
  rcases h.eq_or_lt with rfl | hg
  · exact le_sup (f := id) hi
  obtain ⟨l,hl⟩ := d.nonempty k
  exact (d.order j k hg i hi l hl).le.trans (le_sup (f := id) hl)

lemma avg_fixed {m : ℕ} {x : X} (hx : ∀ n ≥ m, E n x = x) (j : ℕ) (hj : m ≤ j) :
    avg E c s j x = x := by
  rw [avg,_root_.sum_apply]
  calc
    _ = ∑ i ∈ s j, c j i • x := sum_congr rfl fun i hi => by
      rw [_root_.smul_apply,hx i (hj.trans (d.id_le hi))]
    _ = x := by rw [← sum_smul,d.mass,one_smul]

lemma diff_zero_of_fixed {m : ℕ} {x : X} (hx : ∀ n ≥ m, E n x = x)
    (j : ℕ) (hj : m < j) : diff E c s j x = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [diff_succ,_root_.sub_apply,d.avg_fixed hx _ (by omega),
      d.avg_fixed hx _ (by omega),sub_self]

lemma fix_avg {j n : ℕ} (hn : ∀ i ∈ s j, i ≤ n) (x : X) :
    E n (avg E c s j x) = avg E c s j x := by
  rw [avg,_root_.sum_apply,map_sum]
  exact sum_congr rfl fun i hi => by
    rw [_root_.smul_apply,map_smul,d.tower,min_eq_right (hn i hi)]

lemma fix_diff {j n : ℕ} (hn : last s j ≤ n) (x : X) :
    E n (diff E c s j x) = diff E c s j x := by
  have hu (k) (hk : k ≤ j) := d.fix_avg (fun i hi => (d.before_last hk i hi).trans hn) x
  cases j with
  | zero => exact hu 0 le_rfl
  | succ j =>
    rw [diff_succ,_root_.sub_apply,map_sub,hu _ le_rfl,hu j (Nat.le_succ j)]


lemma avg_after {j k : ℕ} (h : j < k) (x : X) :
    avg E c s k (avg E c s j x) = avg E c s j x := by
  let y := avg E c s j x
  change avg E c s k y = y
  rw [avg,_root_.sum_apply]
  calc
    _ = ∑ i ∈ s k, c k i • y := sum_congr rfl fun i hi => by
      rw [_root_.smul_apply]
      exact congrArg (c k i • ·) (d.fix_avg (fun l hl => (d.order j k h l hl i hi).le) x)
    _ = y := by rw [← sum_smul,d.mass,one_smul]

lemma avg_before {j k : ℕ} (h : j < k) (x : X) :
    avg E c s j (avg E c s k x) = avg E c s j x := by
  have he (i) (hi : i ∈ s j) : E i (avg E c s k x) = E i x := by
    rw [avg,_root_.sum_apply,map_sum]
    calc
      _ = ∑ l ∈ s k, c k l • E i x := sum_congr rfl fun l hl => by
        rw [_root_.smul_apply,map_smul,d.tower,min_eq_left (d.order j k h i hi l hl).le]
      _ = _ := by rw [← sum_smul,d.mass,one_smul]
  rw [avg,_root_.sum_apply (s j),_root_.sum_apply (s j)]
  exact sum_congr rfl fun i hi => by rw [_root_.smul_apply,_root_.smul_apply,he i hi]

lemma triple_fixes (j : ℕ) (x : X) :
    triple (diff E c s) j (diff E c s j x) = diff E c s j x := by
  rw [triple_diff,_root_.sub_apply]
  have h₁ : avg E c s (j+1) (diff E c s j x) = diff E c s j x := by
    cases j with
    | zero => exact d.avg_after (Nat.zero_lt_succ _) x
    | succ j =>
      rw [diff_succ,_root_.sub_apply,map_sub,d.avg_after (by omega),d.avg_after (by omega)]
  have h₂ : prev (prev (avg E c s)) j (diff E c s j x) = 0 := by
    match j with
    | 0 | 1 => rfl
    | j+2 =>
      rw [prev,prev,diff_succ,_root_.sub_apply,map_sub,d.avg_before (by omega),
        d.avg_before (by omega),sub_self]
  rw [h₁,h₂,sub_zero]

end Data

end BL.Q6.Splitting
end
