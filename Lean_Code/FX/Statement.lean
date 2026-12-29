import Lean_Code.Dyadic.Bands.Defs

/-! # A Levi lattice with a Fatou norm uncomplemented in its bidual -/

open Filter Topology Set
namespace BL.Targets

def fx.{v} : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (_ : Lattice E) (_ : IsOrderedAddMonoid E) (_ : PosSMulMono ℝ E) (_ : HasSolidNorm E),
    let PosDir := fun A : Set E =>
      A.Nonempty ∧ DirectedOn (· ≤ ·) A ∧ ∀ x ∈ A, 0 ≤ x
    let Sizes := fun A : Set E => (fun x : E => ‖x‖) '' A
    BL.IsDedekindComplete E ∧ (∃ e : E, BL.Q3.WeakUnit e) ∧
    (∀ A, PosDir A → (∀ x ∈ A, ‖x‖ ≤ 1) → ∃ y, IsLUB A y ∧ 0 ≤ y ∧ ‖y‖ ≤ 1) ∧
    (∀ A, PosDir A → BddAbove (Sizes A) → ∃ y, IsLUB A y) ∧
    (∀ A, PosDir A → ∀ y, IsLUB A y → IsLUB (Sizes A) ‖y‖) ∧
    (¬ ∃ P : BL.Q8.Bidual E →L[ℝ] E, ∀ x, P (BL.Q8.incl E x) = x) ∧
    ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
      ¬ BL.IsComplementedIn E (StrongDual ℝ Z)

end BL.Targets
