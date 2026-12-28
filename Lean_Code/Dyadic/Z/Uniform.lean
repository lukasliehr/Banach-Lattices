import Lean_Code.Dyadic.Z.Uniform.Operator
import Lean_Code.Dyadic.Z.Transform
import Lean_Code.Dyadic.Averages
import Lean_Code.Dyadic.Splitting

/-! # The uniform transform estimate and complemented embedding for Z -/

open Finset MeasureTheory
open scoped BL
noncomputable section
namespace BL.Q6
open Q8 Q8.Stage Q8.Spec Q8.Spec.Space

variable {P : Spec} (h : P.SquareBound) (hr : P.Regular)
    (hroot : ∀ x : P.Space, x.b root = ‖x.val‖)
    (hoff : ∀ (x : P.Space) (c : Cell), x.b c ≠ 0 → c = root ∨ ∃ k, level c ∈ levels k)
    (hb : ∀ (x : P.Space) (c : Cell) (k : ℕ), level c ∈ levels k →
      x.b c = factor k (mesh k) * localMass (power k) c x.val)
    (hp : ∀ (k : ℕ) (x : P.Space), HasPower (power k) x.val ∧
      (∫ t, ‖x.val t‖ ^ (power k) ∂μI) ≤ (2 * ‖x‖ / mesh k) ^ (power k))
    (he : ∀ (x : P.Space) (i : ℕ),
      Real.sqrt (energy x.val (stop i)) ≤ 2 * ‖x‖ / mesh (i+1))

include h hroot hoff hb hp he

/-- Bounded signed tails and bounded sum of squares give a common
operator bound on the model space. -/
theorem z_uniform (s : Finset ℕ) (d : ℕ → ℝ)
    (ht : ∀ k, |∑ m ∈ s with k ≤ m, d m| ≤ 1) (hd : ∑ m ∈ s, d m ^ 2 ≤ 8)
    (x : P.Space) : ‖∑ m ∈ s, d m • Uniform.E h m x‖ ≤ 301 * ‖x‖ := by
  refine Uniform.norm_bound s d hd x (Uniform.T h s d x) ?_ (hoff _) ?_
  · exact Uniform.root_bound h s d x hroot (hp 0)
      (late_bound_of_le 0 root (Nat.zero_le _) s d ht x.val (hp 0 x).1)
  intro k n hn
  exact Uniform.active h s d x hb k n hn
    (fun i => late_bound k ⟨n,i⟩ hn s d ht x.val (hp k x).1)
    (early_bound k n hn s d x.val (2 * ‖x‖) (by positivity) (he x))

include hr in
/-- Combining the stage bounds with the countable cell frame gives a
complemented copy inside a space with a 1-unconditional basis. -/
theorem z_embed : Embeds P.Space :=
  split h hr (Uniform.E h) (Uniform.E_val h) coeff block block_sum block_order
    301 (by norm_num) (uniform _ _ (z_uniform h hroot hoff hb hp he))

end BL.Q6
end
