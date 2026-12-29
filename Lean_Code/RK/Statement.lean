import Lean_Code.Core.Band.Defs

/-! # The operator lattice and failure of the Riesz–Kantorovich formula -/

open Filter Topology Set
namespace BL.Targets

def rk : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (_ : Lattice E) (_ : IsOrderedAddMonoid E) (_ : PosSMulMono ℝ E) (_ : HasSolidNorm E)
    (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
    (_ : Lattice F) (_ : IsOrderedAddMonoid F) (_ : PosSMulMono ℝ F) (_ : HasSolidNorm F),
    let Pos := fun T : E →L[ℝ] F => ∀ x, 0 ≤ x → 0 ≤ T x
    let Reg := {T : E →L[ℝ] F | ∃ U V, Pos U ∧ Pos V ∧ T = U - V}
    let le := fun S T : E →L[ℝ] F => ∀ x, 0 ≤ x → S x ≤ T x
    let sup := fun S T U => U ∈ Reg ∧ le S U ∧ le T U ∧
      ∀ V ∈ Reg, le S V → le T V → le U V
    let inf := fun S T U => U ∈ Reg ∧ le U S ∧ le U T ∧
      ∀ V ∈ Reg, le V S → le V T → le V U
    let Vanishes (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G] :=
      ∀ p : Seminorm ℝ G, Continuous p →
        (∀ a b : G, |a| ≤ |b| → p a ≤ p b) →
        (∀ (A : Set G) (x : G), A.Nonempty → DirectedOn (· ≤ ·) A →
          (∀ a ∈ A, 0 ≤ a) → IsLUB A x → IsLUB (p '' A) (p x)) → p = 0
    (∀ x : E, ¬BL.IsLatticeAtom x) ∧ (∀ y : F, ¬BL.IsLatticeAtom y) ∧
    (∀ a b : E, TopologicalSpace.IsSeparable (Set.Icc a b)) ∧
    (∀ a b : F, TopologicalSpace.IsSeparable (Set.Icc a b)) ∧
    ¬ BL.IsDedekindSigmaComplete E ∧ ¬ BL.IsDedekindSigmaComplete F ∧
    Vanishes E ∧ Vanishes F ∧
    (∀ S ∈ Reg, ∀ T ∈ Reg, (∃ U, sup S T U) ∧ (∃ L, inf S T L)) ∧
    ∃ P₀ ∈ Reg, ∃ P₁ ∈ Reg, ∃ x : E,
      Pos P₀ ∧ Pos P₁ ∧ ‖P₀‖ ≤ 1 ∧ ‖P₁‖ ≤ 1 ∧
      (∀ y, P₀ |y| = |P₀ y|) ∧ (∀ y, P₁ |y| = |P₁ y|) ∧
      inf P₀ P₁ 0 ∧ sup (P₀-P₁) (-(P₀-P₁)) (P₀+P₁) ∧ sup (P₀-P₁) 0 P₀ ∧
      0 < x ∧ P₀ x = P₁ x ∧ 0 < P₀ x ∧
      (∀ y, |y| ≤ x → P₀ y = P₁ y) ∧
      IsLUB ((fun y => (P₀-P₁) y) '' {y : E | |y| ≤ x}) 0 ∧ 0 < (P₀+P₁) x

end BL.Targets
