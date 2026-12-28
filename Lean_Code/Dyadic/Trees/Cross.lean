import Lean_Code.Dyadic.Trees.Gauge

/-! # Counting intersections between two successive families -/

open Finset Classical
noncomputable section
namespace BL.Q8.Tree

def hits (x y : Vec) : Prop := ∃ k, k ∈ x.support ∧ k ∈ y.support

private lemma ordered_hits {x y f g : Vec} (hx : Before x y) (hf : Before f g)
    (h : hits y f) (h' : hits x g) : False := by
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj'⟩ := h'
  exact (hx j hj i hi).not_ge (hf i hi' j hj').le

def hitSet (s : Finset ℕ) (x : ℕ → Vec) (f : Vec) :=
  s.filter (fun i => hits (x i) f)

theorem sum_hitSet (s : Finset ℕ) (x : ℕ → Vec) (f : Vec) :
    act f (∑ i ∈ s, x i) = act f (∑ i ∈ hitSet s x f, x i) := by
  rw [map_sum,map_sum]
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi h
  apply act_disjoint
  exact disjoint_left.mpr fun k hk hk' => h (mem_filter.mpr ⟨hi,k,hk',hk⟩)

/-- Count all but the first hit in each row by the input blocks. Such
a later hit can occur in at most one row at each block. -/
theorem crossing_count {s t : Finset ℕ} {x g : ℕ → Vec}
    (hx : Successive s x) (hg : Successive t g) :
    ∑ j ∈ t, (hitSet s x (g j)).card ≤ s.card + t.card := by
  let A (j : ℕ) := hitSet s x (g j)
  let later (j i : ℕ) := ∃ k ∈ A j, k < i
  let both (j i : ℕ) := hits (x i) (g j) ∧ later j i
  have hrow (j : ℕ) : (A j).card ≤ (s.filter (both j)).card + 1 := by
    have hfirst : ((A j).filter (fun i => ¬later j i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi k hk
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      exact le_antisymm (le_of_not_gt (fun h => hi' ⟨k,hk,h⟩))
        (le_of_not_gt (fun h => hk' ⟨i,hi,h⟩))
    rw [← card_filter_add_card_filter_not (s := A j) (later j)]
    apply Nat.add_le_add _ hfirst
    exact card_le_card (by simp only [A, hitSet, filter_filter, both]; exact Subset.rfl)
  have impossible (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ t) (k : ℕ) (hk : k ∈ t)
      (hj' : both j i) (hk' : both k i) (hlt : j < k) : False := by
    obtain ⟨l,hl,hli⟩ := hk'.2
    exact ordered_hits (hx l (mem_filter.mp hl).1 i hi hli)
      (hg j hj k hk hlt) hj'.1 (mem_filter.mp hl).2
  have hcol (i : ℕ) (hi : i ∈ s) : (t.filter (fun j => both j i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact le_antisymm (le_of_not_gt (impossible i hi k hk j hj hk' hj'))
      (le_of_not_gt (impossible i hi j hj k hk hj' hk'))
  have hrest : ∑ j ∈ t, (s.filter (both j)).card ≤ s.card := by
    calc
      _ = ∑ i ∈ s, (t.filter (fun j => both j i)).card := by
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ ∑ _i ∈ s, 1 := sum_le_sum hcol
      _ = _ := by simp
  calc
    _ ≤ ∑ j ∈ t, ((s.filter (both j)).card + 1) := sum_le_sum fun j _ => hrow j
    _ ≤ _ := by simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]; omega

theorem sum_rows_bound {s t : Finset ℕ} {x g : ℕ → Vec}
    (hx : Successive s x) (hg : Successive t g) {L B : ℝ} (hL : 0 ≤ L)
    (h : ∀ j ∈ t, ∀ I ⊆ s, act (g j) (∑ i ∈ I, x i) ≤ I.card * L + B) :
    ∑ j ∈ t, act (g j) (∑ i ∈ s, x i) ≤ (s.card + (t.card : ℝ)) * L + t.card * B := by
  calc
    _ ≤ ∑ j ∈ t, (((hitSet s x (g j)).card : ℝ) * L + B) := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_hitSet]
      exact h j hj _ (filter_subset _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, ← Nat.cast_sum]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast crossing_count hx hg) hL)
        le_rfl

end BL.Q8.Tree
end
