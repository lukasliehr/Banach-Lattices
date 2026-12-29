import Lean_Code.CM.Density.Transfer

/-! # The order dense Calderón couple -/

open Filter Topology Set
noncomputable section
namespace BL.CM
open Enlargement

/-- Adjoin a uniformly convergent auxiliary sequence that tends to the right
coordinates of the large endpoint. The smaller endpoint uses the null sequences.
The K-functional on constant lifts and the quantitative obstructions are unchanged. -/
theorem enlarge {Ω Γ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (S : Spec (Ω ⊕ Γ)) (ι : X →L[ℝ] El S)
    (hx : BL.IsAMSpace X) (hi : Function.Injective ι) (hn : ‖ι‖ ≤ 1)
    (ha : ∀ x, ι |x| = |ι x|) (hideal : BL.IsLatticeIdeal ι.range)
    (hz : ∀ x j, El.val (ι x) (.inr j) = 0)
    (hp : ∃ x, ∀ i, 0 < El.val (ι x) (.inl i))
    (hr : ∀ z : El S, ∀ C : ℝ, (∀ t : ℝ, 0 < t → K ι t z ≤ C) → z ∈ Set.range ι)
    (hproper : ∃ y : El S, y ∉ closure (Set.range ι))
    (hcal : ∀ x y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) → ∃ U V, Sends ι x y U V)
    (hlower : ∀ m : ℕ, 1 ≤ m → ∃ x y : El S,
      (∀ t : ℝ, 0 < t → K ι t y = K ι t x) ∧
      ∀ U V, Sends ι x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖) : BL.Targets.cm := by
  have hw := weak_unit ι hz hp
  have hid := ideal ι hideal
  exact ⟨X × D Γ,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,solid,
    Y S,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inc ι,
    am hx,El.isAM _,inj ι hi hz,norm_inc ι hn hz,modulus ι ha hz,hid,
    order_dense ι hid hw,hw,proper ι hproper,calderon ι hn hz hr hcal,lower ι hlower⟩

end BL.CM
