import Lean_Code.Core.Band.Defs

/-!
# Order of the continuous real dual

Use `open scoped BL` outside the namespace to activate the dual order.
The order only tests nonnegative vectors.
-/

namespace BL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X]

/-- Equality of bounded linear forms can be tested on the positive cone. -/
theorem dual_ext {f g : StrongDual ℝ X} (h : ∀ x : X, 0 ≤ x → f x = g x) :
    f = g := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← posPart_sub_negPart x, map_sub, map_sub, h _ (posPart_nonneg _), h _ (negPart_nonneg _)]

scoped instance dualOrder : PartialOrder (StrongDual ℝ X) where
  le f g := ∀ x : X, 0 ≤ x → f x ≤ g x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h g x hx := (h x hx).trans (g x hx)
  le_antisymm _ _ h g := dual_ext (fun x hx => le_antisymm (h x hx) (g x hx))

theorem dual_le_iff {f g : StrongDual ℝ X} :
    f ≤ g ↔ ∀ x : X, 0 ≤ x → f x ≤ g x := Iff.rfl

theorem dual_nonneg_iff {f : StrongDual ℝ X} :
    0 ≤ f ↔ ∀ x : X, 0 ≤ x → 0 ≤ f x := Iff.rfl

theorem dual_mono_iff {f : StrongDual ℝ X} : Monotone f ↔ 0 ≤ f := by
  constructor
  · intro hm
    exact dual_nonneg_iff.mpr fun x hx => by simpa only [map_zero] using hm hx
  · intro h x y hxy
    simpa only [map_sub, sub_nonneg] using dual_nonneg_iff.mp h (y - x) (sub_nonneg.mpr hxy)

scoped instance dualOrdered : IsOrderedAddMonoid (StrongDual ℝ X) where
  add_le_add_left _ _ h f x hx := add_le_add_left (h x hx) (f x)
  add_le_add_right _ _ h f x hx := add_le_add_right (h x hx) (f x)

scoped instance dualPositive : PosSMulMono ℝ (StrongDual ℝ X) where
  smul_le_smul_of_nonneg_left _ hr _ _ h x hx := mul_le_mul_of_nonneg_left (h x hx) hr

end BL
