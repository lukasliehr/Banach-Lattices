import Lean_Code.Dyadic.Averages.Defs
import Lean_Code.Dyadic.Splitting.Defs
import Lean_Code.Dyadic.Stages

/-!
# Scalar coefficients of finite signed sums of successive differences

We pad the signs by zeros and collect adjacent differences. Each stage
belongs to one block. The tail mass of a block increases with the block
index, so partial summation bounds every tail of the transform by one.
-/

open Finset
noncomputable section

namespace BL.Q6
open BL.Q8

namespace Averages

def prev {V : Type*} [Zero V] (f : ℕ → V) : ℕ → V
  | 0 => 0
  | j+1 => f j

theorem collect {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : ℕ → ℝ) (f : ℕ → V) (n : ℕ) (hn : u n = 0) :
    ∑ j ∈ range n, u j • (f j - prev f j) =
      ∑ j ∈ range n, (u j - u (j+1)) • f j := by
  let a := fun j => u j • prev f j
  have he (j) : u j • (f j - prev f j) =
      (u j - u (j+1)) • f j + (a (j+1) - a j) := by
    simp only [a,prev,smul_sub,sub_smul]
    abel
  simp only [he,sum_add_distrib,Finset.sum_range_sub]
  simp [a,prev,hn]

def weight (k j : ℕ) := ∑ m ∈ block j with k ≤ m, coeff j m

theorem weight_nonneg (k j : ℕ) : 0 ≤ weight k j :=
  sum_nonneg fun _ _ => coeff_nonneg _ _

theorem weight_le (k j : ℕ) : weight k j ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => coeff_nonneg _ _)).trans_eq
    (block_sum j)

theorem weight_mono (k : ℕ) : Monotone (weight k) := by
  intro i j hij
  rcases hij.eq_or_lt with he | h
  · rw [he]
  by_cases hu : ∃ m ∈ block i, k ≤ m
  · obtain ⟨m,hm,hk⟩ := hu
    have hh : weight k j = 1 := by
      unfold weight
      rw [filter_eq_self.mpr fun l hl => hk.trans (block_order i j h m hm l hl).le,block_sum]
    exact (weight_le k i).trans_eq hh.symm
  · have hh : weight k i = 0 := by
      have hzero : (block i).filter (k ≤ ·) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun m hm => hu ⟨m,mem_filter.mp hm⟩
      rw [weight,hzero,sum_empty]
    exact hh.le.trans (weight_nonneg _ _)

theorem tail_weight (k n : ℕ) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (hn : u n = 0) :
    |∑ j ∈ range n, (u j - u (j+1)) * weight k j| ≤ 1 := by
  let t := prev (weight k)
  have ht (i : ℕ) : t i ≤ t (i+1) := by
    cases i with
    | zero => exact weight_nonneg k 0
    | succ i => exact weight_mono k (Nat.le_succ i)
  have hb : t n ≤ 1 := by
    cases n with
    | zero => exact zero_le_one
    | succ n => exact weight_le k n
  have he : ∑ j ∈ range n, u j * (t (j+1) - t j) =
      ∑ j ∈ range n, (u j - u (j+1)) * weight k j := collect u (weight k) n hn
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range n, (t (j+1) - t j) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (ht j))]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (ht j)) (hu j)
    _ ≤ 1 := by rw [sum_range_sub,show t 0 = 0 from rfl,sub_zero]; exact hb

def stages (n : ℕ) := (range n).biUnion block

def scalar (u : ℕ → ℝ) (m : ℕ) :=
  (u (Nat.log 2 m) - u (Nat.log 2 m + 1)) * coeff (Nat.log 2 m) m

theorem scalar_eq (u : ℕ → ℝ) {j m : ℕ} (hm : m ∈ block j) :
    scalar u m = (u j - u (j+1)) * coeff j m := by rw [scalar,block_log hm]

theorem tail (n : ℕ) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (hn : u n = 0) (k : ℕ) :
    |∑ m ∈ stages n with k ≤ m, scalar u m| ≤ 1 := by
  suffices he : ∑ m ∈ stages n with k ≤ m, scalar u m =
      ∑ j ∈ range n, (u j - u (j+1)) * weight k j from
    he ▸ tail_weight k n u hu hn
  rw [sum_filter,stages,sum_biUnion (block_disjoint _)]
  refine sum_congr rfl fun j _ => ?_
  rw [weight,mul_sum,← sum_filter]
  exact sum_congr rfl fun m hm => scalar_eq u (mem_filter.mp hm).1

theorem squares (n : ℕ) (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    ∑ m ∈ stages n, scalar u m ^ 2 ≤ 8 := by
  have he (j : ℕ) : ∑ m ∈ block j, scalar u m ^ 2 ≤ 4 * mesh j := by
    have hh : |u j - u (j+1)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hu j,hu (j+1)])
    have hb : (u j - u (j+1)) ^ 2 ≤ 4 := by
      simpa only [sq_abs,show (2 : ℝ)^2 = 4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) hh 2
    calc
      _ = ∑ m ∈ block j, ((u j - u (j+1))^2 * mesh j) * coeff j m := by
        refine sum_congr rfl fun m hm => ?_
        rw [scalar_eq u hm,coeff]
        ring
      _ = (u j - u (j+1))^2 * mesh j := by rw [← mul_sum,block_sum,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (mesh_pos _).le
  have hm := Stage.mesh_sum (range n) 0 (fun _ _ => Nat.zero_le _)
  rw [show mesh 0 = 1 by simp [mesh]] at hm
  rw [stages,sum_biUnion (block_disjoint _)]
  apply (sum_le_sum (fun j _ => he j)).trans
  rw [← mul_sum]
  linarith

end Averages

open Averages
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every finite scalar combination of the differences with coefficients
in the real unit ball is a dyadic transform with bounded tails and a
uniform square sum bound. -/
theorem tails (E : ℕ → X →L[ℝ] X) (t : Finset ℕ) (e : ℕ → ℝ) (he : ∀ j, |e j| ≤ 1) :
    ∃ (s : Finset ℕ) (d : ℕ → ℝ),
      (∀ k, |∑ m ∈ s with k ≤ m, d m| ≤ 1) ∧ (∑ m ∈ s, d m ^ 2 ≤ 8) ∧
      ∑ j ∈ t, e j • diff E coeff block j = ∑ m ∈ s, d m • E m := by
  let n := t.sup id + 1
  let u := fun j => if j ∈ t then e j else 0
  have hu (j) : |u j| ≤ 1 := by unfold u; split <;> simp [he]
  have hsub : t ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have hn : u n = 0 := if_neg fun h => lt_irrefl n (mem_range.mp (hsub h))
  refine ⟨stages n,scalar u,tail n u hu hn,squares n u hu,?_⟩
  let F := avg E coeff block
  have hd (j) : diff E coeff block j = F j - prev F j := by
    cases j with
    | zero => exact (sub_zero _).symm
    | succ j => rfl
  calc
    _ = ∑ j ∈ range n, u j • (F j - prev F j) := by
      rw [← sum_subset hsub]
      · exact sum_congr rfl fun j hj => by rw [hd]; simp only [u,if_pos hj]
      · intro j _ hj
        simp [u,hj]
    _ = ∑ j ∈ range n, (u j - u (j+1)) • F j := collect u F n hn
    _ = _ := by
      rw [stages,sum_biUnion (block_disjoint _)]
      refine sum_congr rfl fun j _ => ?_
      unfold F avg
      rw [Finset.smul_sum]
      exact sum_congr rfl fun m hm => by rw [scalar_eq u hm,smul_smul]

end BL.Q6
