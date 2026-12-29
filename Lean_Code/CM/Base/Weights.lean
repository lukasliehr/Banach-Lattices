import Lean_Code.CM.Model.Row

/-! All rows occur at every level. The ratio between consecutive
square-root weights is n+2 at level n. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base

def root (n : ℕ) : ℝ := ((n+1).factorial : ℝ)
def weight (n : ℕ) : ℝ := root n * root n

theorem root_pos (n : ℕ) : 0 < root n := by
  unfold root
  exact_mod_cast Nat.factorial_pos _

theorem root_succ (n : ℕ) : root (n+1) = ((n:ℝ)+2) * root n := by
  unfold root
  rw [Nat.factorial_succ (n+1)]
  push_cast
  ring

theorem root_mono : Monotone root := by
  apply monotone_nat_of_le_succ
  intro n
  rw [root_succ]
  have h := root_pos n
  exact le_mul_of_one_le_left h.le (by linarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem root_one (n) : 1 ≤ root n := by
  have hh : root 0 = 1 := by simp [root]
  exact hh.ge.trans (root_mono (Nat.zero_le n))

theorem weight_pos (n) : 0 < weight n := mul_pos (root_pos _) (root_pos _)

theorem weight_mono : Monotone weight :=
  fun _ _ h => mul_le_mul (root_mono h) (root_mono h) (root_pos _).le (root_pos _).le

theorem root_le (n) : root n ≤ weight n := le_mul_of_one_le_right (root_pos n).le (root_one n)
theorem weight_one (n) : 1 ≤ weight n := (root_one n).trans (root_le n)

theorem root_grow : Tendsto root atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  rintro (_|n)
  · simpa using (root_pos 0).le
  rw [root_succ,Nat.cast_succ]
  exact (show (n:ℝ)+1 ≤ n+2 by linarith).trans
    (le_mul_of_one_le_right (by positivity) (root_one n))

theorem weight_grow : Tendsto weight atTop atTop :=
  tendsto_atTop_mono root_le root_grow

theorem consecutive (n : ℕ) : root n / root (n+1) = 1 / ((n:ℝ)+2) := by
  rw [root_succ]
  have h := root_pos n
  field_simp

theorem ratio_root : Tendsto (fun n => root n / root (n+1)) atTop (𝓝 0) := by
  simp_rw [consecutive,one_div]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun _ => by simp)
      tendsto_natCast_atTop_atTop)

theorem ratio_weight : Tendsto (fun n => weight n / weight (n+1)) atTop (𝓝 0) := by
  simpa only [weight,div_mul_div_comm,mul_zero] using ratio_root.mul ratio_root

theorem decay {f : ℕ → ℝ} {C : ℝ} (h : ∀ n, |f n| ≤ C / weight n) :
    Tendsto f atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp weight_grow
  have hu : Tendsto (fun n => C / weight n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using ht.const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu.eventually_lt_const hε] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (h n).trans_lt hn

abbrev Ω := ℕ × ℕ
abbrev Sel := ℕ → ℕ
abbrev Aux := Sel × Orbit × Pt

def cell (h : Sel) (m : ℕ) := {n | h n = m + 1}

def rowOf (h : Sel) : ℕ :=
  if g : ∃ m, cell h m ∈ base.val then g.choose else 0

def first : Sel := fun _ => 0

theorem first_row : rowOf first = 0 := by
  apply dif_neg
  rintro ⟨m,hm⟩
  obtain ⟨n,hn⟩ := Ultrafilter.nonempty_of_mem hm
  simp [cell,first] at hn

theorem row_mem {h m} (hm : cell h m ∈ base.val) : rowOf h = m := by
  have he : ∃ j, cell h j ∈ base.val := ⟨m,hm⟩
  rw [rowOf,dif_pos he]
  obtain ⟨n,hn,hn'⟩ := Ultrafilter.nonempty_of_mem
    (show cell h he.choose ∩ cell h m ∈ base.val from inter_mem he.choose_spec hm)
  exact Nat.succ.inj ((Eq.symm hn).trans hn')

end BL.CM.Base
