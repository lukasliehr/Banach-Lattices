import Lean_Code.Dyadic.Trees.Stop

/-! # Pairs of positive finite combinations -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8

/-- Two vectors using the same positive coefficients. -/
def Paired (u v : ℕ → Vec) (x y : Vec) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i, 0 ≤ c i) ∧
    x = ∑ i ∈ s, c i • u i ∧ y = ∑ i ∈ s, c i • v i

theorem Paired.base (u v : ℕ → Vec) (i : ℕ) : Paired u v (u i) (v i) :=
  ⟨{i}, fun _ => 1, fun _ => zero_le_one, by simp, by simp⟩

theorem Paired.zero (u v : ℕ → Vec) : Paired u v 0 0 :=
  ⟨∅,fun _ => 0,fun _ => le_rfl,by simp,by simp⟩

theorem Paired.scale {u v : ℕ → Vec} {x y : Vec} (h : Paired u v x y)
    {r : ℝ} (hr : 0 ≤ r) : Paired u v (r • x) (r • y) := by
  obtain ⟨s,c,hc,rfl,rfl⟩ := h
  exact ⟨s,fun i => r*c i,fun i => mul_nonneg hr (hc i),
    by simp only [smul_sum,mul_smul], by simp only [smul_sum,mul_smul]⟩

private lemma combine_coeff (s t : Finset ℕ) (c d : ℕ → ℝ) (u : ℕ → Vec) :
    (∑ i ∈ s, c i • u i) + (∑ i ∈ t, d i • u i) =
      ∑ i ∈ s ∪ t, ((if i ∈ s then c i else 0) + (if i ∈ t then d i else 0)) • u i := by
  simp only [add_smul, ite_smul, zero_smul, sum_add_distrib, sum_ite_mem,
    inter_eq_right.mpr (subset_union_left (s₁ := s) (s₂ := t)),
    inter_eq_right.mpr (subset_union_right (s₁ := s) (s₂ := t))]

theorem Paired.add {u v : ℕ → Vec} {x y z w : Vec} (h : Paired u v x y)
    (h' : Paired u v z w) : Paired u v (x+z) (y+w) := by
  obtain ⟨s,c,hc,rfl,rfl⟩ := h
  obtain ⟨t,d,hd,rfl,rfl⟩ := h'
  refine ⟨s ∪ t, fun i => (if i ∈ s then c i else 0) + (if i ∈ t then d i else 0), ?_,
    combine_coeff _ _ _ _ _, combine_coeff _ _ _ _ _⟩
  intro i
  dsimp only
  exact add_nonneg (by split <;> exact (by first | exact hc _ | exact le_rfl))
    (by split <;> exact (by first | exact hd _ | exact le_rfl))

theorem Paired.sum {u v : ℕ → Vec} {x y : ℕ → Vec} {s : Finset ℕ}
    (h : ∀ i ∈ s, Paired u v (x i) (y i)) :
    Paired u v (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Paired.zero u v
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem InSet.scale {x : Vec} {S : Set ℕ} (h : InSet S x) (c : ℝ) : InSet S (c • x) :=
  fun i hi => h i (Finsupp.support_smul hi)

theorem InSet.sum {x : ℕ → Vec} {s : Finset ℕ} {S : Set ℕ} (h : ∀ i ∈ s, InSet S (x i)) :
    InSet S (∑ i ∈ s, x i) := by
  intro k hk
  obtain ⟨i,hi,hk⟩ := supp_sum hk
  exact h i hi k hk

theorem After.scale {x : Vec} {n : ℕ} (h : After n x) (c : ℝ) : After n (c • x) :=
  h.subset Finsupp.support_smul

theorem After.sum {x : ℕ → Vec} {s : Finset ℕ} {n : ℕ} (h : ∀ i ∈ s, After n (x i)) :
    After n (∑ i ∈ s, x i) := by
  intro k hk
  obtain ⟨i,hi,hk⟩ := supp_sum hk
  exact h i hi k hk

theorem After.weaken {x : Vec} {n m : ℕ} (h : After n x) (hle : m ≤ n) : After m x :=
  fun i hi => hle.trans (h i hi)

theorem InSet.disjoint {x y : Vec} {S : Set ℕ} (hx : InSet S x) (hy : InSet Sᶜ y) :
    Disjoint x.support y.support :=
  Finset.disjoint_left.mpr fun i hi hj => hy i hj (hx i hi)

namespace Tree

structure Good (u v : ℕ → Vec) (S : Set ℕ) (x y : Vec) : Prop where
  paired : Paired u v x y
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  xs : InSet S x
  ys : InSet Sᶜ y

variable {u v : ℕ → Vec} {S : Set ℕ}

theorem Good.scale {x y : Vec} (h : Good u v S x y) {a : ℝ} (ha : 0 ≤ a) :
    Good u v S (a • x) (a • y) :=
  ⟨h.paired.scale ha, smul_nonneg ha h.x0, smul_nonneg ha h.y0, h.xs.scale _, h.ys.scale _⟩

theorem Good.sum {x y : ℕ → Vec} {s : Finset ℕ} (h : ∀ i ∈ s, Good u v S (x i) (y i)) :
    Good u v S (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
  ⟨Paired.sum fun i hi => (h i hi).paired, sum_nonneg fun i hi => (h i hi).x0,
   sum_nonneg fun i hi => (h i hi).y0, InSet.sum fun i hi => (h i hi).xs,
   InSet.sum fun i hi => (h i hi).ys⟩

/-- Supply of paired vectors sufficiently far out, with a prescribed bound
against every row up to an arbitrarily high rank. -/
def Pool (u v : ℕ → Vec) (S : Set ℕ) (a C : ℝ) : Prop :=
  ∀ n : ℕ, ∃ x y : Vec, Good u v S x y ∧ After n x ∧ After n y ∧ a < gauge x ∧
    gauge y ≤ C ∧ ∀ t f, Row t f → 0 < t → t < n → act f y ≤ 2 * C / W t

end Tree
end BL.Q8
end
