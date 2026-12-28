import Lean_Code.Dyadic.Stages
import Lean_Code.Dyadic.Mass

/-! # The increasing exponents and the normalized Lᵖ cell readings -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BL.Q6
open Q8

def power (k : ℕ) : ℝ := 3/2 - mesh k / 4

theorem power_le (k : ℕ) : power k ≤ 3/2 := by unfold power; linarith [mesh_pos k]
theorem power_ge (k : ℕ) : 5/4 ≤ power k := by unfold power; linarith [Stage.mesh_le k]
theorem power_one (k : ℕ) : 1 < power k := by linarith [power_ge k]
theorem power_pos (k : ℕ) : 0 < power k := zero_lt_one.trans (power_one k)
theorem power_lt (k : ℕ) : power k < power (k+1) := by
  rw [power,power,mesh_succ]
  linarith [mesh_pos k]

abbrev HasPower (p : ℝ) (x : IntegrableSpace) : Prop := MemLp (⇑x) (ENNReal.ofReal p) μI

def localMass (p : ℝ) (c : Cell) (x : IntegrableSpace) : ℝ :=
  Real.sqrt (mesh c.1) *
    ((∫ t in region c, ‖x t‖ ^ p ∂μI) / mesh c.1) ^ (1 / p)

theorem localMass_nn (p : ℝ) (c : Cell) (x : IntegrableSpace) : 0 ≤ localMass p c x := by
  have hn : 0 ≤ ∫ t in region c, ‖x t‖ ^ p ∂μI := integral_nonneg fun _ => by positivity
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_nonneg hn (mesh_pos _).le) _)

def levelEnergy (p : ℝ) (x : IntegrableSpace) (n : ℕ) :=
  ∑ i : Node n, localMass p ⟨n,i⟩ x ^ 2

end BL.Q6
