import Lean_Code.Dyadic.Weights
import Lean_Code.Core.Order

/-!
# Quadratic estimates on finite families of dyadic cells

Each norming row of the sequence lattice supplies a weighted Euclidean
seminorm. All bounds below are independent of the chosen finite set.
-/

open Finset Classical
noncomputable section
namespace BL.Q8

theorem W_smul (s : Finset Cell) (b : Cell → ℝ) (r : ℝ) :
    W s (r • b) = r ^ 2 • W s b := by
  simp only [W, Pi.smul_apply, smul_eq_mul, mul_pow, smul_sum, mul_smul]

theorem test_smul (s : Finset Cell) (b : Cell → ℝ) (r : ℝ) :
    test s (r • b) = |r| * test s b := by
  rw [test, W_smul, gauge_smul, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem W_abs (s : Finset Cell) (b : Cell → ℝ) : W s (fun c => |b c|) = W s b := by
  simp only [W,sq_abs]

theorem test_abs (s : Finset Cell) (b : Cell → ℝ) : test s (fun c => |b c|) = test s b := by
  rw [test,W_abs]
  rfl

theorem W_eval (s : Finset Cell) (a : Cell → ℝ) (f : Vec) :
    act f (W s a) = ∑ c ∈ s, a c ^ 2 * act f (weight c) := by
  simp only [W,map_sum,map_smul,smul_eq_mul]

private theorem weighted_squares {t : ℕ} {f : Vec} (hf : Tree.Row t f)
    (s : Finset Cell) (a : Cell → ℝ) :
    ∑ c ∈ s, (a c * Real.sqrt (act f (weight c))) ^ 2 = act f (W s a) := by
  rw [W_eval]
  exact sum_congr rfl fun c _ => by
    rw [mul_pow,Real.sq_sqrt (act_nonneg hf.nonneg (weight_nonneg _))]

theorem weighted_cauchy {t : ℕ} {f : Vec} (hf : Tree.Row t f)
    (s : Finset Cell) (a b : Cell → ℝ) :
    ∑ c ∈ s, a c * b c * act f (weight c) ≤ test s a * test s b := by
  let e (c : Cell) := Real.sqrt (act f (weight c))
  calc
    _ = ∑ c ∈ s, (a c * e c) * (b c * e c) := by
      refine sum_congr rfl fun c _ => ?_
      have he : e c ^ 2 = act f (weight c) :=
        Real.sq_sqrt (act_nonneg hf.nonneg (weight_nonneg c))
      rw [← he]
      ring
    _ ≤ _ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      unfold e
      rw [weighted_squares hf, weighted_squares hf]
      exact mul_le_mul (Real.sqrt_le_sqrt (act_le hf _)) (Real.sqrt_le_sqrt (act_le hf _))
        (Real.sqrt_nonneg _) (test_nonneg _ _)

theorem test_add (s : Finset Cell) (a b : Cell → ℝ) :
    test s (a+b) ≤ test s a + test s b := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (test_nonneg _ _) (test_nonneg _ _), ?_⟩
  apply gauge_le_pos (W_nonneg _ _)
  intro t f hf
  have he : act f (W s (a+b)) = act f (W s a) + act f (W s b) +
      2 * ∑ c ∈ s, a c * b c * act f (weight c) := by
    rw [W_eval,W_eval,W_eval,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun c _ => by rw [Pi.add_apply]; ring
  rw [he]
  have h₁ : act f (W s a) ≤ test s a ^ 2 := by rw [test_sq]; exact act_le hf _
  have h₂ : act f (W s b) ≤ test s b ^ 2 := by rw [test_sq]; exact act_le hf _
  linarith only [weighted_cauchy hf s a b,h₁,h₂]

theorem test_sum {ι : Type*} (s : Finset Cell) (F : Finset ι) (x : ι → Cell → ℝ) :
    test s (∑ i ∈ F, x i) ≤ ∑ i ∈ F, test s (x i) :=
  Finset.le_sum_of_subadditive (test s) (test_zero _).le (test_add s) F x

theorem mixed_bound (s : Finset Cell) (a b : Cell → ℝ) :
    gauge (∑ c ∈ s, (a c * b c) • weight c) ≤ test s a * test s b := by
  apply gauge_le
  intro t f hf
  refine (act_mono hf.nonneg (BL.abs_sum_le s (fun c => (a c * b c) • weight c))).trans ?_
  have h := weighted_cauchy hf s (fun c => |a c|) (fun c => |b c|)
  rw [test_abs,test_abs] at h
  rw [map_sum]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro c _
  rw [abs_scale,abs_of_nonneg (weight_nonneg c),map_smul,smul_eq_mul,abs_mul]

/-- Difference estimate for the quadratic coordinate map. -/
theorem W_lip (s : Finset Cell) (a b : Cell → ℝ) :
    gauge (W s a - W s b) ≤ (test s a + test s b) * test s (a-b) := by
  have he : W s a - W s b = ∑ c ∈ s, ((a+b) c * (a-b) c) • weight c := by
    rw [W,W, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sub_smul, Pi.add_apply, Pi.sub_apply, sq_sub_sq]
  rw [he]
  exact (mixed_bound s _ _).trans
    (mul_le_mul_of_nonneg_right (test_add ..) (test_nonneg _ _))

theorem test_lip (s : Finset Cell) (a b : Cell → ℝ) :
    |test s a - test s b| ≤ test s (a-b) := by
  have h₁ := test_add s (a-b) b
  have h₂ := test_add s (b-a) a
  rw [sub_add_cancel] at h₁ h₂
  rw [← neg_sub a b, ← neg_one_smul ℝ (a-b), test_smul,abs_neg,abs_one,one_mul] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BL.Q8
end
