import Lean_Code.Dyadic.Bands.Defs

/-! # A nonuniform Calderón couple with an order dense ideal -/

open Filter Topology Set
namespace BL.Targets

def cm : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X)
    (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
    (_ : Lattice Y) (_ : IsOrderedAddMonoid Y) (_ : PosSMulMono ℝ Y) (_ : HasSolidNorm Y)
    (ι : X →L[ℝ] Y),
    let K := fun (t : ℝ) (x : Y) => sInf (Set.range fun u : X => ‖u‖ + t * ‖x - ι u‖)
    let Sends := fun (x y : Y) (U : X →L[ℝ] X) (V : Y →L[ℝ] Y) =>
      (∀ u, V (ι u) = ι (U u)) ∧ V x = y
    BL.IsAMSpace X ∧ BL.IsAMSpace Y ∧ Function.Injective ι ∧ ‖ι‖ ≤ 1 ∧
    (∀ x, ι |x| = |ι x|) ∧ BL.IsLatticeIdeal ι.range ∧
    (∀ y : Y, 0 < y → ∃ x : X, 0 < ι x ∧ ι x ≤ y) ∧
    (∃ x : X, BL.Q3.WeakUnit (ι x)) ∧ (∃ y : Y, y ∉ closure (Set.range ι)) ∧
    (∀ x y : Y, (∀ t : ℝ, 0 < t → K t y ≤ K t x) → ∃ U V, Sends x y U V) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ x y : Y,
      (∀ t : ℝ, 0 < t → K t y = K t x) ∧
      ∀ U V, Sends x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖

end BL.Targets
