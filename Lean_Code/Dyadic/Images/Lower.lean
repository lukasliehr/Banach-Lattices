import Lean_Code.Core.Signs

/-! # The finite ℓ² lower estimate for unconditional families -/

open Finset
noncomputable section
namespace BL.Q8

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

theorem signed_lower (y : ℕ → Y) (φ : StrongDual ℝ Y) (hφ : Monotone φ)
    {ε : ℝ} (hε : 0 < ε) (hlo : ∀ i, ε ≤ φ |y i|) (s : Finset ℕ) (a : ℕ → ℝ)
    (M : ℝ) (h : ∀ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) →
      ‖∑ i ∈ s, (e i * a i) • y i‖ ≤ M) :
    ε * Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ 2 * ‖φ‖ * M := by
  have hb (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
      ‖∑ i ∈ s, e i • (a i • y i)‖ ≤ M := by
    simpa only [smul_smul] using h e he
  refine le_trans ?_ (BL.Q7.square_lower (fun i => a i • y i) s M hb φ hφ)
  rw [← Real.sqrt_sq hε.le,← Real.sqrt_mul (sq_nonneg _), mul_sum]
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  rw [BL.Q7.smul_modulus,map_smul,smul_eq_mul,mul_pow,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (hlo i) 2) (sq_nonneg _)

/-- Lower ℓ² estimate when the moduli of the basis vectors are uniformly
detected by a single positive functional. -/
theorem basis_lower (y : ℕ → Y) (φ : StrongDual ℝ Y) (hφ : Monotone φ)
    {ε : ℝ} (hε : 0 < ε) (hlo : ∀ i, ε ≤ φ |y i|) (K : ℝ)
    (hK : ∀ (s : Finset ℕ) (a e : ℕ → ℝ), (∀ i, |e i| ≤ 1) →
      ‖∑ i ∈ s, (e i * a i) • y i‖ ≤ K * ‖∑ i ∈ s, a i • y i‖)
    (s : Finset ℕ) (a : ℕ → ℝ) :
    ε * Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ 2 * ‖φ‖ * K * ‖∑ i ∈ s, a i • y i‖ := by
  rw [mul_assoc (2 * ‖φ‖)]
  exact signed_lower y φ hφ hε hlo s a _ (hK s a)

end BL.Q8
end
