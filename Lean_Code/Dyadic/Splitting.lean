import Lean_Code.Dyadic.Splitting.Frame
import Lean_Code.Dyadic.Basis.Embedding

/-! # Complemented embedding by rank-one splitting of dyadic averages -/

open scoped BL
namespace BL.Q6
open Q8 Splitting

/-- Successive probability averages with uniformly bounded signed
differences give a complemented embedding in a space with a
1-unconditional basis. The proof uses only the total masses of the
weights, the order of the blocks and the signed bound. -/
theorem split {P : Spec} (h : P.SquareBound) (hr : P.Regular)
    (E : ℕ → P.Space →L[ℝ] P.Space)
    (hE : ∀ n x, (E n x).val = dyadic (Stage.stop n) x.val)
    (c : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)
    (hs : ∀ j, ∑ i ∈ s j, c j i = 1)
    (ho : ∀ j k, j < k → ∀ i ∈ s j, ∀ l ∈ s k, i < l)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ t : Finset ℕ, ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → ∀ x : P.Space,
      ‖∑ j ∈ t, e j • diff E c s j x‖ ≤ C * ‖x‖) : Embeds P.Space := by
  have d : Data E c s := ⟨tower E hE, hs, ho⟩
  apply embedding (vec h E c s) (form E c s) _
    (show 0 ≤ 12 * C^2 by positivity) (frame_bound h E c s hE d C hC hbound)
  apply (dense_fixed h E hE hr).mono
  rintro x ⟨m,hx⟩
  exact expansion h E c s hE d x hx

end BL.Q6
