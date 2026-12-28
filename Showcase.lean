import Lean_Code.Dyadic.Basis.Defs
import Lean_Code.Dyadic.Codimension
import Lean_Code.Dyadic.Statements
import Lean_Code.AM.Statements
import Lean_Code.Approximation.Trace.Positive
import Lean_Code.Approximation.Properties
import Lean_Code.Free.Sufficient.Range
import Lean_Code.Core.Projection
import Lean_Code.Approximation.Compact
import Lean_Code.Free.Universal
import Lean_Code.Free.Convex
import Lean_Code.Free.Statements

/-!
# Problems in Banach lattice theory · formal statements

Numbering follows `Results/results.pdf`. The proofs are in `Showcase_WithProofs.lean`.
The blue names in the PDF link to the propositions in `BL.Statements` below.

All scalars are real. A Banach lattice uses the norm and order on the same
carrier. The compatibility hypotheses are `IsOrderedAddMonoid`,
`PosSMulMono ℝ`, and `HasSolidNorm`. Complementation makes no order assumption
on the maps. See `BL.IsComplementedIn` and `BL.IsContractiveRange`.
-/

open scoped ENNReal
namespace BL.Statements

/-- Theorem 1.1 (Q1). Use N = n+1. Every block has a controlled factorization through a
real Banach lattice. The lower bound on the cost through any AM-space grows
as √N. The c₀ sum consequently excludes every AM-space factorization. -/
def q1.{v} : Prop :=
  ∃ (E : ℕ → Type) (_ : ∀ n, NormedAddCommGroup (E n))
    (_ : ∀ n, NormedSpace ℝ (E n)) (_ : ∀ n, CompleteSpace (E n)),
    (∀ n, Q1.LocalCubes (E n) ∧ Q1.Factors (E n) ∧ Q1.CostLower.{v} (E n) (n+1)) ∧
    Q1.LocalCubes (Q1.C0 E) ∧ Q1.Factors (Q1.C0 E) ∧ Q1.ExcludesAM.{v} (Q1.C0 E)

/-- Theorem 1.2 (Q5). The ambient compact space is part of the construction. The excluded
compact spaces can have arbitrary weight and live in any universe. -/
def q5.{w} : Prop :=
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      IsAMSpace X ∧
      (∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
        IsComplementedIn X C(K, ℝ)) ∧
      ∀ (L : Type w) [TopologicalSpace L] [CompactSpace L] [T2Space L],
        ¬ Nonempty (X ≃L[ℝ] C(L, ℝ))

/-- Theorem 1.3 (Q7). The separable Banach lattice C[0,1] has MAP and admits no complemented
embedding into any Dedekind σ-complete real Banach lattice. -/
def q7.{v} : Prop :=
  TopologicalSpace.SeparableSpace C(Set.Icc (0 : ℝ) 1, ℝ) ∧
  HasMetricApproximationProperty C(Set.Icc (0 : ℝ) 1, ℝ) ∧
  ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X],
    IsDedekindSigmaComplete X → ¬ IsComplementedIn C(Set.Icc (0 : ℝ) 1, ℝ) X

/-- Theorem 1.4 (Q8). A reflexive function lattice on the unit interval with no
complemented closed span of an infinite disjoint sequence. -/
def q8 : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X

/-- Theorem 1.5 (Q3). For the Q8 witness every isomorphic Banach lattice is
atomless, and finite positive codimension excludes every lattice model. -/
def q3.{v} : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X ∧
    Q3.AllAtomless.{v} X ∧ Q3.NoFiniteCodim.{v} X

/-- Theorem 1.6 (Q6). The ambient basis has unconditional constant one. In the
complemented subspace even unique unconditional expansions are impossible. -/
def q6.{v} : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X ∧
    Q6.Embeds X ∧ (∀ (ι : Type v) (u : ι → X), ¬Q6.basis u) ∧
    ∀ ι : Type v, IsEmpty (UnconditionalSchauderBasis ι ℝ X)

/-- Theorem 1.7 (R7). One space admits isomorphisms onto Banach lattices with distortions
tending to one. An isometry onto a contractively projected range is impossible.
The set of norms of bounded linear left inverses of the canonical map into the
free lattice is nonempty and has unattained infimum one. -/
def r7.{v} : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
    TopologicalSpace.SeparableSpace E ∧ R7.Almost E ∧
    (∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
      ¬ IsContractiveRange E Y) ∧
    (R7.leftInverseNorms E).Nonempty ∧ sInf (R7.leftInverseNorms E) = 1 ∧
    1 ∉ R7.leftInverseNorms E

/-- Theorem 1.8 (F1). The witness comes before the exponent. The ordinary free lattice and
the free lattices for the entire closed range [1,∞] are WCG as Banach spaces.
The block decomposition uses the Hilbert space ℓ²(ℕ) at every branch. -/
def f1 : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
    ¬ F1.WCG E ∧ F1.HilbertBlocks E ∧ F1.WCG (F1.Free.{0,0} E) ∧
    ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], F1.WCG (F1.FreeP p E) ∧ F1.LWCG (F1.FreeP p E)

/-- Theorem 1.9 (F8). Weak Lindelöf determination of the ordinary free lattice, common
countable supports, and the separable range criterion. In the converse it
suffices to test measures on carriers of the input universe. Necessity allows
any carrier universe, even for the common witness property. -/
def f8.{u,v} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    (F8.WLD (F1.Free.{u,u} E) ↔ F8.WLDAndSeparable.{u,u} E) ∧
    (F8.WLDAndSeparable.{u,u} E ↔ F8.CommonSupport.{u,u} E) ∧
    (F8.WLD (F1.Free.{u,u} E) → F8.CommonSupport.{u,v} E) ∧
    (F1.WCG (F1.Free.{u,u} E) → F8.WLDAndSeparable.{u,v} E)

/-- Theorem 1.10 (A1). A fixed positive compact test set excludes even positive compact
approximants with no common operator norm bound. -/
def a1 : Prop :=
  ∀ p : ℝ, 2 < p →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      A1.IsLpL2Sublattice p X ∧ TopologicalSpace.SeparableSpace X ∧ UniformConvexSpace X ∧
      HasSequentialMAP X ∧ HasMetricApproximationProperty X ∧
      A1.CompactObstruction X ∧ ¬ HasPositiveApproximationProperty X

/-- Corollary 1.11 (A2). The same space has all the properties in A1.
Every nuclear expansion yields trace -1. -/
def a2 : Prop :=
  ∀ p : ℝ, 2 < p →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      A1.IsLpL2Sublattice p X ∧ TopologicalSpace.SeparableSpace X ∧ UniformConvexSpace X ∧
      HasSequentialMAP X ∧ HasMetricApproximationProperty X ∧
      A1.CompactObstruction X ∧ ¬ HasPositiveApproximationProperty X ∧
      ∃ U : X →L[ℝ] X, Monotone U ∧ A2.nuclear U ∧ A2.HasTrace U (-1)

/-- Theorem 1.12 (A3). This nonseparable lattice admits an isometric Banach-space predual.
No Banach lattice has an isomorphic dual, in any universe. -/
def a3.{v} : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X)
    (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G),
    ¬ TopologicalSpace.SeparableSpace X ∧ Nonempty (X ≃ₗᵢ[ℝ] StrongDual ℝ G) ∧
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
      ¬ Nonempty (X ≃L[ℝ] StrongDual ℝ Y)

end BL.Statements
