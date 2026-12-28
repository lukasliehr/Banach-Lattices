import Lean_Code.AM.Profile
import Lean_Code.AM.Cubes
import Lean_Code.AM.Assign
import Lean_Code.AM.Lower
import Lean_Code.AM.Sum

/-! # Q1. Uniform factorization and unbounded AM-space costs -/

noncomputable section
namespace BL.Q1

theorem unbounded_cost (M : ℝ) :
    ∃ n : ℕ, M < Real.sqrt (↑(n+1 : ℕ)) / (4 * Real.sqrt 2 * (1 + Real.sqrt 2)) := by
  let d : ℝ := 4 * Real.sqrt 2 * (1 + Real.sqrt 2)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((M * d)^2)
  refine ⟨n, (lt_div_iff₀ hd).mpr ?_⟩
  have he : (M*d)^2 < ((n+1 : ℕ) : ℝ) := hn.trans (by simp)
  have := Real.sqrt_lt_sqrt (sq_nonneg _) he
  rw [Real.sqrt_sq_eq_abs] at this
  exact (le_abs_self _).trans_lt this

theorem exclude_sum.{v} (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℝ (E n)]
    (h : ∀ n, CostLower.{v} (E n) (n+1)) : ExcludesAM.{v} (C0 E) := by
  rintro Y _ _ _ _ _ _ _ hy ⟨T, R, he⟩
  obtain ⟨n, hn⟩ := unbounded_cost (‖T‖ * ‖R‖)
  obtain ⟨J, B, hj, hb⟩ := C0.coordinate_factor E n T R he
  exact hn.not_ge ((h n Y hy J B hj).trans hb)

def selected (n : ℕ) : Patterns (n+1) := (assign _ (Nat.succ_pos n)).choose

/-- The family for Q1 is indexed by n ≥ 0, with N = n+1 in the estimates. -/
abbrev Example (n : ℕ) := X (selected n)

/-- One family supplies the full quantitative bounds and the counterexample
on the c₀ sum. In particular every finite-dimensional subspace of the sum
admits exact containment in a cube of distortion at most two. -/
theorem main.{v} :
    ∃ (E : ℕ → Type) (_ : ∀ n, NormedAddCommGroup (E n))
      (_ : ∀ n, NormedSpace ℝ (E n)) (_ : ∀ n, CompleteSpace (E n)),
      (∀ n, LocalCubes (E n) ∧ Factors (E n) ∧ CostLower.{v} (E n) (n+1)) ∧
      LocalCubes (C0 E) ∧ Factors (C0 E) ∧ ExcludesAM.{v} (C0 E) := by
  have hf (n : ℕ) : Factors (Example n) := factorSpace (Nat.succ_pos _) _
  have hl (n : ℕ) : CostLower.{v} (Example n) (n+1) :=
    lower (selected n) (Nat.succ_pos _) (assign _ (Nat.succ_pos n)).choose_spec
  exact ⟨Example, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun n => ⟨localCubes _, hf n, hl n⟩, sum_localCubes selected,
    sumFactor Example hf, exclude_sum Example hl⟩

end BL.Q1

