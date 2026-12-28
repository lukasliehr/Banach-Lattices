import Mathlib

/-! # Dyadic cells and groups of consecutive levels -/

open Finset
noncomputable section
namespace BL.Q8

abbrev Cell := Σ n : ℕ, Fin (2 ^ n)

abbrev level (c : Cell) := c.1

def key (c : Cell) := 2 ^ c.1 + c.2.val

def cells (s : Finset ℕ) : Finset Cell := s.sigma fun _ => univ

@[simp] theorem mem_cells {s : Finset ℕ} {c : Cell} : c ∈ cells s ↔ c.1 ∈ s := by
  simp [cells]

theorem cells_mono {s t : Finset ℕ} (h : s ⊆ t) : cells s ⊆ cells t :=
  fun _ hc => mem_cells.mpr (h (mem_cells.mp hc))

theorem cells_sum {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f : Cell → M) :
    ∑ c ∈ cells s, f c = ∑ n ∈ s, ∑ i : Fin (2^n), f ⟨n,i⟩ :=
  Finset.sum_sigma _ _ f

theorem key_level {c : Cell} : 2 ^ c.1 ≤ key c ∧ key c < 2 ^ (c.1+1) := by
  unfold key
  rw [pow_succ]
  have := c.2.isLt
  omega

theorem key_lt_of_level_lt {c d : Cell} (h : c.1 < d.1) : key c < key d :=
  key_level.2.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans key_level.1)

theorem level_le_of_key_le {c d : Cell} (h : key c ≤ key d) : c.1 ≤ d.1 :=
  le_of_not_gt fun h' => h.not_gt (key_lt_of_level_lt h')

theorem key_injective : Function.Injective key := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  have he : n = m := le_antisymm (level_le_of_key_le h.le) (level_le_of_key_le h.ge)
  subst m
  have hij : i = j := Fin.ext (Nat.add_left_cancel h)
  rw [hij]

/-- Level zero is grouped with level one. Starting at level two each next
endpoint is the fourth power of the preceding endpoint. -/
def start : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | j+2 => start (j+1) ^ 4

@[simp] theorem start_zero : start 0 = 0 := rfl
@[simp] theorem start_one : start 1 = 2 := rfl
theorem start_step (j : ℕ) : start (j+2) = start (j+1) ^ 4 := rfl

theorem start_ge (j : ℕ) : 2 ≤ start (j+1) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [start_step]
    exact (by decide : 2 ≤ (2:ℕ)^4).trans (Nat.pow_le_pow_left ih _)

theorem start_double (j : ℕ) : 2 * start j ≤ start (j+1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [start_step]
    have h := start_ge j
    refine le_trans (b := start (j+1)^2) (by nlinarith) ?_
    exact Nat.pow_le_pow_right (by omega) (by decide)

theorem start_strict : StrictMono start := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := start_double j
  have := start_ge j
  omega

private theorem next_exists (n : ℕ) : ∃ j, n < start (j+1) :=
  ⟨n,lt_of_lt_of_le (Nat.lt_succ_self _) (start_strict.id_le _)⟩

def group (n : ℕ) := Nat.find (next_exists n)

theorem group_lt (n : ℕ) : n < start (group n + 1) := Nat.find_spec (next_exists n)

theorem group_le (n : ℕ) : start (group n) ≤ n := by
  by_cases h : group n = 0
  · rw [h, start_zero]
    exact Nat.zero_le _
  · have hh : ¬ n < start (group n - 1 + 1) := Nat.find_min (next_exists n)
      (m := group n - 1) (show group n - 1 < group n by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ group n)] at hh
    exact le_of_not_gt hh

theorem group_eq {j n : ℕ} : group n = j ↔ start j ≤ n ∧ n < start (j+1) := by
  constructor
  · rintro rfl
    exact ⟨group_le n,group_lt n⟩
  · rintro ⟨h,h'⟩
    exact le_antisymm (Nat.find_min' (next_exists n) h')
      (Nat.le_of_lt_succ (start_strict.lt_iff_lt.mp (h.trans_lt (group_lt n))))

theorem group_mono : Monotone group :=
  fun _ j h => Nat.find_min' (next_exists _) (h.trans_lt (group_lt j))

/-- A doubled window of levels meets at most two of the groups. -/
theorem group_window {m n : ℕ} (h : m ≤ n) (h' : n < 2*m) :
    group n = group m ∨ group n = group m + 1 := by
  have h₁ := group_mono h
  have h₂ : group n ≤ group m+1 := Nat.find_min' (next_exists n)
    (lt_of_lt_of_le (by have := group_lt m; omega) (start_double (group m + 1)))
  omega

/-- Number of successive constituents in a cell at group j. -/
def count (j : ℕ) := max 1 (start j)

theorem count_pos (j : ℕ) : 0 < count j := lt_of_lt_of_le zero_lt_one (le_max_left ..)

theorem count_succ (j : ℕ) : count (j+1) = start (j+1) :=
  max_eq_right (by have := start_ge j; omega)

end BL.Q8
end
