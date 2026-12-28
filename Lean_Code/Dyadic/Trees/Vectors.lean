import Mathlib

/-! # Finite vectors and successive supports -/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q8

abbrev Vec := ℕ →₀ ℝ

def Before (x y : Vec) : Prop :=
  ∀ i ∈ x.support, ∀ j ∈ y.support, i < j

def Blocks (x : ℕ → Vec) : Prop :=
  ∀ i j, i < j → Before (x i) (x j)

def Successive (s : Finset ℕ) (x : ℕ → Vec) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → Before (x i) (x j)

def After (k : ℕ) (x : Vec) : Prop := ∀ i ∈ x.support, k ≤ i

def InSet (A : Set ℕ) (x : Vec) : Prop := ∀ i ∈ x.support, i ∈ A

def unit (i : ℕ) : Vec := Finsupp.single i 1

@[simp] theorem unit_supp (i : ℕ) : (unit i).support = {i} :=
  Finsupp.support_single _ one_ne_zero

theorem unit_nonneg (i : ℕ) : 0 ≤ unit i := by
  intro j
  change 0 ≤ (unit i) j
  by_cases he : j = i <;> simp [unit,he]

theorem unit_blocks : Blocks unit := by
  intro i j h l hl k hk
  simp only [unit_supp,mem_singleton] at hl hk
  exact hl.symm ▸ hk.symm ▸ h

theorem Blocks.on {x : ℕ → Vec} (h : Blocks x) (s : Finset ℕ) : Successive s x :=
  fun i _ j _ => h i j

theorem Before.subset {x y u v : Vec} (h : Before x y)
    (hu : u.support ⊆ x.support) (hv : v.support ⊆ y.support) : Before u v :=
  fun i hi j hj => h i (hu hi) j (hv hj)

theorem Before.disjoint {x y : Vec} (h : Before x y) : Disjoint x.support y.support :=
  Finset.disjoint_left.mpr fun i hi hj => lt_irrefl _ (h i hi i hj)

theorem After.subset {x y : Vec} {k : ℕ} (h : After k x) (hy : y.support ⊆ x.support) :
    After k y := fun i hi => h i (hy hi)

theorem after_top (x : Vec) (y : Vec) (hy : After (x.support.sup id + 1) y) :
    Before x y := by
  intro i hi j hj
  exact lt_of_le_of_lt (Finset.le_sup (f := id) hi) (hy j hj)

theorem Blocks.after {x : ℕ → Vec} (h : Blocks x) (hne : ∀ i, x i ≠ 0) :
    ∀ i, After i (x i) := by
  intro i
  induction i with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ i ih =>
    obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr (hne i)
    intro l hl
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih j hj) (h i (i+1) (by omega) _ hj _ hl))

theorem Successive.disjoint {s : Finset ℕ} {x : ℕ → Vec}
    (h : Successive s x) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    Disjoint (x i).support (x j).support := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h i hi j hj hlt).disjoint
  · exact (h j hj i hi hgt).disjoint.symm

theorem supp_sum {s : Finset ℕ} {x : ℕ → Vec} {k : ℕ}
    (hk : k ∈ (∑ i ∈ s, x i).support) : ∃ i ∈ s, k ∈ (x i).support :=
  mem_biUnion.mp (Finsupp.support_finsetSum hk)

theorem supp_sum_smul {s : Finset ℕ} {x : ℕ → Vec} {c : ℕ → ℝ} {k : ℕ}
    (hk : k ∈ (∑ i ∈ s, c i • x i).support) : ∃ i ∈ s, k ∈ (x i).support := by
  obtain ⟨i,hi,hk⟩ := supp_sum hk
  exact ⟨i,hi,Finsupp.support_smul hk⟩

theorem coordinate_single {s : Finset ℕ} {x : ℕ → Vec} (h : Successive s x)
    {i k : ℕ} (hi : i ∈ s) (hk : k ∈ (x i).support) :
    (∑ j ∈ s, x j) k = x i k := by
  rw [Finsupp.finsetSum_apply]
  exact sum_eq_single_of_mem i hi fun j hj hji =>
    Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp (h.disjoint hi hj hji.symm) hk)

@[simp] theorem abs_coord (x : Vec) (i : ℕ) : |x| i = |x i| := rfl

@[simp] theorem supp_abs (x : Vec) : |x|.support = x.support := by
  ext i
  simp only [Finsupp.mem_support_iff, abs_coord, ne_eq, abs_eq_zero]

theorem abs_scale (c : ℝ) (x : Vec) : |c • x| = |c| • |x| := by
  ext i
  simp only [abs_coord, Finsupp.smul_apply, smul_eq_mul, abs_mul]

theorem abs_sum {s : Finset ℕ} {x : ℕ → Vec} (h : Successive s x) :
    |∑ i ∈ s, x i| = ∑ i ∈ s, |x i| := by
  ext k
  rw [abs_coord]
  by_cases he : ∃ i ∈ s, k ∈ (x i).support
  · obtain ⟨i,hi,hk⟩ := he
    rw [coordinate_single h hi hk, Finsupp.finsetSum_apply,
      sum_eq_single_of_mem i hi]
    · rfl
    · intro j hj hji
      have hz := Finsupp.notMem_support_iff.mp
        (Finset.disjoint_left.mp (h.disjoint hi hj hji.symm) hk)
      simp [hz]
  · push Not at he
    have hz (i) (hi : i ∈ s) := Finsupp.notMem_support_iff.mp (he i hi)
    rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, sum_eq_zero hz, abs_zero]
    exact (sum_eq_zero fun i hi => by simp [hz i hi]).symm

theorem abs_mix {s : Finset ℕ} {x : ℕ → Vec} (h : Successive s x) (c : ℕ → ℝ) :
    |∑ i ∈ s, c i • x i| = ∑ i ∈ s, |c i| • |x i| := by
  have hs : Successive s (fun i => c i • x i) :=
    fun i hi j hj hij => (h i hi j hj hij).subset Finsupp.support_smul Finsupp.support_smul
  rw [abs_sum hs]
  simp only [abs_scale]

end BL.Q8
end
