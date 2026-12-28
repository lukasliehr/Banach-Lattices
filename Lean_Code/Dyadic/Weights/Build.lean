import Lean_Code.Dyadic.Weights.Cells
import Lean_Code.Dyadic.Trees

/-! # Successive blocks attached to the dyadic cells -/

open Finset Classical
noncomputable section
namespace BL.Q8

namespace Build

def width (j : ℕ) := 2 ^ start (j+1) * count j

private theorem unit_ne (i : ℕ) : unit i ≠ 0 :=
  fun h => by have he := gauge_unit i; rw [h,gauge_zero] at he; exact zero_ne_one he

private def pick (j M : ℕ) : ℕ → Vec :=
  (finite_blocks unit unit_blocks unit_nonneg unit_ne M (width j)).choose

private theorem pick_spec (j M : ℕ) : Family unit M (width j) (pick j M) :=
  (finite_blocks unit unit_blocks unit_nonneg unit_ne M (width j)).choose_spec

/-- Start the next group entirely beyond the supports used so far. -/
def first : ℕ → ℕ
  | 0 => 0
  | j+1 => max (first j+1)
    ((range (width j)).sup fun i => (pick j (first j) i).support.sup id + 1)

def atom (j : ℕ) : ℕ → Vec := pick j (first j)

theorem atom_family (j : ℕ) : Family unit (first j) (width j) (atom j) :=
  pick_spec j _

theorem first_strict : StrictMono first := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [first]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)

theorem atom_after (j i : ℕ) (hi : i < width j) : After (first j) (atom j i) :=
  ((atom_family j).good i hi).2.2.after (unit_blocks.after unit_ne)

theorem atom_before (j i : ℕ) (hi : i < width j) (k) (hk : k ∈ (atom j i).support) :
    k < first (j+1) := by
  rw [first]
  refine lt_of_lt_of_le ?_ (le_max_right ..)
  apply lt_of_lt_of_le _ (Finset.le_sup
    (f := fun i => (pick j (first j) i).support.sup id + 1) (mem_range.mpr hi))
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)

def slot (c : Cell) (i : ℕ) := key c * count (group c.1) + i

theorem slot_end {c : Cell} {i : ℕ} (hi : i < count (group c.1)) :
    slot c i < (key c + 1) * count (group c.1) := by
  rw [add_mul,one_mul]
  exact Nat.add_lt_add_left hi _

theorem slot_lt {c d : Cell} (he : group c.1 = group d.1) (hk : key c < key d)
    {i : ℕ} (hi : i < count (group c.1)) (l : ℕ) : slot c i < slot d l := by
  refine (slot_end hi).trans_le ?_
  rw [he]
  exact (Nat.mul_le_mul_right _ hk).trans (Nat.le_add_right _ _)

theorem slot_mem {c : Cell} {i : ℕ} (hi : i < count (group c.1)) :
    slot c i < width (group c.1) := by
  have hc : key c < 2 ^ start (group c.1 + 1) :=
    key_level.2.trans_le (Nat.pow_le_pow_right (by decide) (group_lt c.1))
  exact (slot_end hi).trans_le (Nat.mul_le_mul_right _ hc)

end Build

open BL.Q8.Build

def pieces (c : Cell) (i : ℕ) : Vec := atom (group c.1) (slot c i)

def weight (c : Cell) : Vec := mean (pieces c) (count (group c.1))

theorem piece_nonneg (c : Cell) {i : ℕ} (hi : i < count (group c.1)) : 0 ≤ pieces c i :=
  ((atom_family _).good _ (slot_mem hi)).1

theorem gauge_piece (c : Cell) {i : ℕ} (hi : i < count (group c.1)) :
    gauge (pieces c i) = 1 := ((atom_family _).good _ (slot_mem hi)).2.1

theorem pieces_successive (c : Cell) :
    Successive (range (count (group c.1))) (pieces c) := by
  intro i hi j hj hij
  exact (atom_family _).successive _ (mem_range.mpr (slot_mem (mem_range.mp hi))) _
    (mem_range.mpr (slot_mem (mem_range.mp hj))) (Nat.add_lt_add_left hij _)

theorem pieces_before {c d : Cell} (hk : key c < key d)
    {i l : ℕ} (hi : i < count (group c.1)) (hl : l < count (group d.1)) :
    Before (pieces c i) (pieces d l) := by
  have hs := group_mono (level_le_of_key_le hk.le)
  rcases hs.eq_or_lt with he | hlt
  · have him : slot c i < width (group d.1) := he ▸ slot_mem hi
    unfold pieces
    rw [he]
    exact (atom_family _).successive _ (mem_range.mpr him) _ (mem_range.mpr (slot_mem hl))
      (slot_lt he hk hi l)
  · intro j hj k hk'
    exact (atom_before _ _ (slot_mem hi) j hj).trans_le
      ((first_strict.monotone hlt).trans (atom_after _ _ (slot_mem hl) k hk'))

theorem weight_average (c : Cell) : Average (weight c) (count (group c.1)) 1 :=
  ⟨count_pos _,pieces c,pieces_successive c,fun _ hi =>
    ⟨piece_nonneg c hi,(gauge_piece c hi).le⟩,rfl⟩

theorem weight_nonneg (c : Cell) : 0 ≤ weight c := (weight_average c).positive
theorem weight_bound (c : Cell) : gauge (weight c) ≤ 1 := (weight_average c).bound

theorem weight_before {c d : Cell} (hk : key c < key d) :
    Before (weight c) (weight d) := by
  intro j hj k hk'
  obtain ⟨i,hi,hj⟩ := supp_sum (Finsupp.support_smul hj)
  obtain ⟨l,hl,hk'⟩ := supp_sum (Finsupp.support_smul hk')
  exact pieces_before hk (mem_range.mp hi) (mem_range.mp hl) _ hj _ hk'

theorem weight_disjoint {c d : Cell} (hne : c ≠ d) :
    Disjoint (weight c).support (weight d).support := by
  rcases lt_or_gt_of_ne (key_injective.ne hne) with h | h
  · exact (weight_before h).disjoint
  · exact (weight_before h).disjoint.symm

end BL.Q8
end
