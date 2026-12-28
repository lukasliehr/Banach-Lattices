import Mathlib

/-! # Sparse arities and injective codes for finite histories -/

open Finset Filter Topology
noncomputable section

namespace BL.Q8.Tree

def m (s : ℕ) : ℕ := 2 ^ 2 ^ (s-1)
def W (s : ℕ) : ℝ := m s

theorem m_ge (s : ℕ) : s < m s := by
  have hlo : s ≤ 2 ^ (s-1) := by
    have h := Nat.lt_two_pow_self (n := s-1)
    omega
  exact hlo.trans_lt Nat.lt_two_pow_self

theorem m_two (s : ℕ) : 2 ≤ m s := by
  unfold m
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ 2 ^ (s-1) from Nat.one_le_pow (s-1) 2 (by decide))

theorem m_succ (s : ℕ) (hs : 0 < s) : m (s+1) = m s ^ 2 := by
  rw [m,m,show s+1-1 = (s-1)+1 by omega,pow_succ,Nat.pow_mul]

theorem m_mono : Monotone m := fun _ _ h => Nat.pow_le_pow_right (by decide)
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h _))

theorem W_two (s : ℕ) : 2 ≤ W s := by unfold W; exact_mod_cast m_two s

theorem W_pos (s : ℕ) : 0 < W s := lt_of_lt_of_le (by norm_num) (W_two _)

theorem W_mono : Monotone W := fun _ _ h => Nat.cast_le.mpr (m_mono h)

theorem W_succ (s : ℕ) (hs : 0 < s) : W (s+1) = W s ^ 2 := by
  simp only [W, m_succ s hs, Nat.cast_pow]

theorem W_atTop : Tendsto W atTop atTop :=
  tendsto_natCast_atTop_iff.mpr (tendsto_atTop_mono (fun n => (m_ge n).le) tendsto_id)

/-- An upper bound for the additive error of the stopping argument at a
given depth. -/
def budget (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + a * (budget a d + 3)

theorem budget_pos (a d : ℕ) : 0 < budget a d := by cases d <;> simp [budget]

private theorem scales : ∃ n : ℕ → ℕ, n 0 = 1 ∧ ∀ s,
    n s < n (s+1) ∧ m (s+1)^2 * budget (n s) (m (s+1)^2) ≤ n (s+1) ∧
    2 ^ m (s+1+2) ≤ n (s+1) := by
  let step (s a : ℕ) := a + 1 + m (s+1)^2 * budget a (m (s+1)^2) + 2 ^ m (s+1+2)
  let n : ℕ → ℕ := Nat.rec 1 step
  refine ⟨n,rfl,?_⟩
  intro s
  rw [show n (s+1) = step s (n s) from rfl]
  unfold step
  exact ⟨le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _), Nat.le_add_left _ _⟩

/-- Arity is chosen above the entire stopping budget at the preceding
arity. Selecting the witness keeps the very large integers abstract. -/
def cap : ℕ → ℕ := scales.choose

theorem cap_zero : cap 0 = 1 := scales.choose_spec.1

theorem cap_strict : StrictMono cap :=
  strictMono_nat_of_lt_succ fun s => (scales.choose_spec.2 s).1

theorem cap_pos (s : ℕ) : 0 < cap s :=
  lt_of_lt_of_le (show 0 < cap 0 by rw [cap_zero]; decide) (cap_strict.monotone (Nat.zero_le _))

theorem cap_large {s : ℕ} (hs : 0 < s) : 2 ^ m (s+2) ≤ cap s := by
  cases s with
  | zero => omega
  | succ s => exact (scales.choose_spec.2 s).2.2

theorem cap_budget {s : ℕ} (hs : 0 < s) :
    m s ^ 2 * budget (cap (s-1)) (m s ^ 2) ≤ cap s := by
  cases s with
  | zero => omega
  | succ s => exact (scales.choose_spec.2 s).2.1

theorem cap_real {s : ℕ} (hs : 0 < s) : W s ^ 2 ≤ (cap s : ℝ) := by
  have h := (Nat.le_mul_of_pos_right (m s ^ 2) (budget_pos _ _)).trans (cap_budget hs)
  unfold W
  exact_mod_cast h

/-- A special child records its position and the union of all earlier
supports. The code need only be injective within each fixed outer rank. -/
def code (J i : ℕ) (a : Finset ℕ) : ℕ :=
  2 * (cap J ^ 2 + Nat.pair i (Encodable.encode a) + 1)

theorem code_pos (J i : ℕ) (a : Finset ℕ) : 0 < code J i a := by unfold code; omega

theorem code_even (J i : ℕ) (a : Finset ℕ) : Even (code J i a) := by
  unfold code
  exact even_two_mul _

theorem code_large (J i : ℕ) (a : Finset ℕ) :
    (cap J : ℝ) ^ 2 ≤ W (code J i a) := by
  have h : cap J ^ 2 ≤ m (code J i a) :=
    le_trans (show cap J ^ 2 ≤ code J i a by unfold code; omega) (m_ge _).le
  unfold W
  exact_mod_cast h

theorem code_inj {J i j : ℕ} {a b : Finset ℕ} (h : code J i a = code J j b) :
    i = j ∧ a = b := by
  unfold code at h
  have hp : Nat.pair i (Encodable.encode a) = Nat.pair j (Encodable.encode b) := by omega
  exact ⟨(Nat.pair_eq_pair.mp hp).1, Encodable.encode_injective (Nat.pair_eq_pair.mp hp).2⟩

end BL.Q8.Tree
end
