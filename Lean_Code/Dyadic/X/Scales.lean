import Lean_Code.Dyadic.Stages

/-!
# Thresholds for the first function lattice

At each stage a concentration test bounds the integral on small sets.
Choose the next threshold after the current bound and sample size are
known. The later tests of a thin indicator will then be negligible.
-/

open Filter Topology
noncomputable section
namespace BL.Q8.First
open Stage

def cutoff (k : ℕ) (u : ℝ) : ℝ := 2 / (u * mesh (stop k))
def sample (k : ℕ) (u : ℝ) := ⌈(cutoff k u * height k)^2⌉₊ + 1
def density (k : ℕ) (u : ℝ) := (1 / ((k:ℝ)+2)) ^ sample k u

def limit : ℕ → ℝ
  | 0 => 1
  | k+1 => mesh (k+1)^2 * (limit k * density k (limit k)) / height (k+1)^2

def M (k : ℕ) := cutoff k (limit k)
def m (k : ℕ) := sample k (limit k)
def δ (k : ℕ) := density k (limit k)

theorem δ_pos (k : ℕ) : 0 < δ k := by unfold δ density; positivity
theorem δ_le (k : ℕ) : δ k ≤ 1 :=
  pow_le_one₀ (by positivity) (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show (1:ℝ) ≤ (k:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) k]) |>.trans_eq (by norm_num))

theorem limit_pos (k : ℕ) : 0 < limit k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    rw [limit]
    exact div_pos (mul_pos (pow_pos (mesh_pos _) _) (mul_pos ih (δ_pos k)))
      (pow_pos (height_pos _) _)

theorem M_pos (k : ℕ) : 0 < M k :=
  div_pos (by norm_num) (mul_pos (limit_pos k) (mesh_pos _))

theorem m_ge (k : ℕ) : 1 ≤ m k := Nat.succ_pos _

theorem m_bound (k : ℕ) : (M k * height k)^2 ≤ (m k : ℝ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem rec_eq (k : ℕ) :
    height (k+1)^2 * limit (k+1) = mesh (k+1)^2 * (limit k * δ k) := by
  nth_rw 1 [limit]
  exact mul_div_cancel₀ _ (pow_pos (height_pos _) _).ne'


theorem limit_step (k : ℕ) : limit (k+1) ≤ limit k * δ k := by
  calc
    _ ≤ height (k+1)^2 * limit (k+1) :=
      le_mul_of_one_le_left (limit_pos _).le (one_le_pow₀ (height_ge _))
    _ = _ := rec_eq k
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (limit_pos _).le (δ_pos _).le)
      (pow_le_one₀ (mesh_pos _).le (mesh_le _))

theorem limit_anti : Antitone limit :=
  antitone_nat_of_succ_le fun k =>
    (limit_step k).trans (mul_le_of_le_one_right (limit_pos _).le (δ_le _))

theorem limit_le (k : ℕ) : limit k ≤ 1 := limit_anti (Nat.zero_le k)

theorem scale_bound (k : ℕ) : height k ^ 2 * limit k ≤ mesh k ^ 2 := by
  cases k with
  | zero => simp [height,limit,mesh]
  | succ k =>
    rw [rec_eq]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((mul_le_of_le_one_right (limit_pos _).le (δ_le _)).trans (limit_le _))

theorem future {k j : ℕ} (h : k < j) : height j * limit j ≤ mesh j * δ k := by
  have hh : height j ≤ height j ^ 2 := by nlinarith [height_ge j]
  have hw : mesh j ^ 2 ≤ mesh j := by nlinarith [mesh_pos j,mesh_le j]
  refine le_trans (mul_le_mul_of_nonneg_right hh (limit_pos _).le) ?_
  cases j with
  | zero => omega
  | succ j =>
    rw [rec_eq]
    refine mul_le_mul hw ?_ (mul_nonneg (limit_pos _).le (δ_pos _).le) (mesh_pos _).le
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | he
    · exact mul_le_of_le_one_left (δ_pos _).le (limit_le _)
    · exact (mul_le_of_le_one_right (limit_pos _).le (δ_le _)).trans
        ((limit_anti he).trans ((limit_step k).trans
          (mul_le_of_le_one_left (δ_pos _).le (limit_le _))))

end BL.Q8.First
