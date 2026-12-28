import Lean_Code.Core.Dual
import Lean_Code.Core.Band

/-! # The order hypotheses for the general reflexivity argument -/

open Filter Topology
open scoped BL
noncomputable section

namespace BL.Q8

abbrev Dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := StrongDual ℝ X
abbrev Bidual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := Dual (Dual X)

abbrev incl (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  NormedSpace.inclusionInDoubleDual ℝ X

def Reflexive (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Function.Surjective (incl X)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

def IntervalLift (w : X) : Prop :=
  ∀ ξ : Bidual X, 0 ≤ ξ → ξ ≤ incl X w → ∃ x : X, incl X x = ξ

def NullTest (φ : Dual X) : Prop :=
  ∀ x : ℕ → X, (∀ n, 0 ≤ x n) → (∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) →
    Tendsto (fun n => φ (x n)) atTop (𝓝 0) →
    ∀ f : Dual X, Tendsto (fun n => f (x n)) atTop (𝓝 0)

def SubsumNull (X : Type*) [NormedAddCommGroup X] [Lattice X] : Prop :=
  ∀ x : ℕ → X, (∀ n, 0 ≤ x n) →
    (∃ C : ℝ, ∀ s : Finset ℕ, ‖∑ i ∈ s, x i‖ ≤ C) →
    Tendsto (fun n => ‖x n‖) atTop (𝓝 0)

def UniformTail (w : X) (φ : Dual X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x : X, 0 ≤ x → ‖x‖ ≤ 1 → φ ((x - M • w)⁺) ≤ ε

omit [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem incl_norm (x : X) : ‖incl X x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map x

theorem incl_le_iff (x y : X) : incl X x ≤ incl X y ↔ x ≤ y := by
  have hn (z : X) : 0 ≤ incl X z ↔ 0 ≤ z := by
    constructor
    · intro hz
      have he : incl X |z| = incl X z := (bidual_abs z).trans (abs_of_nonneg hz)
      have hi : Function.Injective (incl X) := (NormedSpace.inclusionInDoubleDualLi ℝ).injective
      exact (abs_nonneg z).trans_eq (hi he)
    · intro hz
      exact dual_nonneg_iff.mpr fun f hf => hf z hz
  rw [← sub_nonneg, ← map_sub, hn, sub_nonneg]

theorem incl_nonneg (x : X) : 0 ≤ incl X x ↔ 0 ≤ x := by
  simpa only [map_zero] using incl_le_iff 0 x

end BL.Q8
