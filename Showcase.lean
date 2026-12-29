import Lean_Code.Dyadic.Basis.Defs
import Lean_Code.Dyadic.Codimension
import Lean_Code.Dyadic.Statements
import Lean_Code.Dyadic.Bands.Defs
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
The PDF links to each statement here and its matching theorem in `BL.Showcase`.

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
def unbounded_AM_factorization_cost.{v} : Prop :=
  ∃ (E : ℕ → Type) (_ : ∀ n, NormedAddCommGroup (E n))
    (_ : ∀ n, NormedSpace ℝ (E n)) (_ : ∀ n, CompleteSpace (E n)),
    (∀ n, Q1.LocalCubes (E n) ∧ Q1.Factors (E n) ∧ Q1.CostLower.{v} (E n) (n+1)) ∧
    Q1.LocalCubes (Q1.C0 E) ∧ Q1.Factors (Q1.C0 E) ∧ Q1.ExcludesAM.{v} (Q1.C0 E)

/-- Theorem 1.2 (Q5). The ambient compact space is part of the construction. The excluded
compact spaces can have arbitrary weight and live in any universe. -/
def complemented_AM_space_not_isomorphic_to_any_CK.{w} : Prop :=
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      IsAMSpace X ∧
      (∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
        IsComplementedIn X C(K, ℝ)) ∧
      ∀ (L : Type w) [TopologicalSpace L] [CompactSpace L] [T2Space L],
        ¬ Nonempty (X ≃L[ℝ] C(L, ℝ))

/-- Theorem 1.3 (Q7). The separable Banach lattice C[0,1] has MAP and admits no complemented
embedding into any Dedekind σ-complete real Banach lattice. -/
def C01_not_complemented_in_sigma_complete_lattices.{v} : Prop :=
  TopologicalSpace.SeparableSpace C(Set.Icc (0 : ℝ) 1, ℝ) ∧
  HasMetricApproximationProperty C(Set.Icc (0 : ℝ) 1, ℝ) ∧
  ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X],
    IsDedekindSigmaComplete X → ¬ IsComplementedIn C(Set.Icc (0 : ℝ) 1, ℝ) X

/-- Theorem 1.4 (Q8). A reflexive function lattice on the unit interval with no
complemented closed span of an infinite disjoint sequence. -/
def reflexive_lattice_without_complemented_disjoint_spans : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X

/-- Theorem 1.5 (Q3). For the Q8 witness every isomorphic Banach lattice is
atomless, and finite positive codimension excludes every lattice model. -/
def lattice_with_no_hyperplane_isomorphic_to_a_lattice.{v} : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X ∧
    Q3.AllAtomless.{v} X ∧ Q3.NoFiniteCodim.{v} X

/-- Theorem 1.6 (Q6). The ambient basis has unconditional constant one. In the
complemented subspace even unique unconditional expansions are impossible. -/
def complemented_subspace_without_unconditional_basis.{v} : Prop :=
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
def free_lattice_left_inverse_infimum_not_attained.{v} : Prop :=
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
def non_WCG_space_with_WCG_free_lattices : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
    ¬ F1.WCG E ∧ F1.HilbertBlocks E ∧ F1.WCG (F1.Free.{0,0} E) ∧
    ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], F1.WCG (F1.FreeP p E) ∧ F1.LWCG (F1.FreeP p E)

/-- Theorem 1.9 (F8). Weak Lindelöf determination of the ordinary free lattice, common
countable supports, and the separable range criterion. In the converse it
suffices to test measures on carriers of the input universe. Necessity allows
any carrier universe, even for the common witness property. -/
def free_lattice_WLD_iff_WLD_and_separable_L1_ranges.{u,v} : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    (F8.WLD (F1.Free.{u,u} E) ↔ F8.WLDAndSeparable.{u,u} E) ∧
    (F8.WLDAndSeparable.{u,u} E ↔ F8.CommonSupport.{u,u} E) ∧
    (F8.WLD (F1.Free.{u,u} E) → F8.CommonSupport.{u,v} E) ∧
    (F1.WCG (F1.Free.{u,u} E) → F8.WLDAndSeparable.{u,v} E)

/-- Theorem 1.10 (A1). A fixed positive compact test set excludes even positive compact
approximants with no common operator norm bound. -/
def metric_approximation_without_positive_approximation : Prop :=
  ∀ p : ℝ, 2 < p →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      A1.IsLpL2Sublattice p X ∧ TopologicalSpace.SeparableSpace X ∧ UniformConvexSpace X ∧
      HasSequentialMAP X ∧ HasMetricApproximationProperty X ∧
      A1.CompactObstruction X ∧ ¬ HasPositiveApproximationProperty X

/-- Corollary 1.11 (A2). The same space has all the properties in A1.
Every nuclear expansion yields trace -1. -/
def positive_nuclear_operator_with_trace_neg_one : Prop :=
  ∀ p : ℝ, 2 < p →
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
      A1.IsLpL2Sublattice p X ∧ TopologicalSpace.SeparableSpace X ∧ UniformConvexSpace X ∧
      HasSequentialMAP X ∧ HasMetricApproximationProperty X ∧
      A1.CompactObstruction X ∧ ¬ HasPositiveApproximationProperty X ∧
      ∃ U : X →L[ℝ] X, Monotone U ∧ A2.nuclear U ∧ A2.HasTrace U (-1)

/-- Theorem 1.12 (A3). This nonseparable lattice admits an isometric Banach-space predual.
No Banach lattice has an isomorphic dual, in any universe. -/
def dual_space_not_isomorphic_to_any_lattice_dual.{v} : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X)
    (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G),
    ¬ TopologicalSpace.SeparableSpace X ∧ Nonempty (X ≃ₗᵢ[ℝ] StrongDual ℝ G) ∧
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
      ¬ Nonempty (X ≃L[ℝ] StrongDual ℝ Y)

open Filter Topology Set

/-- Theorem 1.13 (RK). The entire regular operator space is a vector lattice.
Two disjoint contractive lattice homomorphisms agree on a nonzero order
interval, witnessing failure of the Riesz–Kantorovich formula. -/
def riesz_kantorovich_fails_in_regular_operator_lattice : Prop :=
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

/-- Theorem 1.14 (CM). A nested Calderón couple of AM-spaces with no uniform
bound for realizing operators, even on pairs with equal K-functionals. -/
def nonuniform_calderon_couple_of_AM_spaces : Prop :=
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

/-- Theorem 1.15 (FX). A Dedekind complete Levi lattice with a weak unit
and a Fatou norm is uncomplemented in its bidual. The same witness
excludes complementation in any dual, in an arbitrary universe. -/
def levi_fatou_lattice_uncomplemented_in_its_bidual.{v} : Prop :=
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

/-- Theorem 1.16 (AB). An incomplete lattice norm on C[0,1] with prescribed
optimal weak Fatou constant. Its greatest Fatou minorant also dominates
every sequentially Fatou lattice norm lying below the constructed norm. -/
def prescribed_weak_fatou_constant_without_fatou_renorming : Prop :=
  ∀ L : ℝ, 1 < L →
    let X := Set.Icc (0 : ℝ) 1
    let E := C(X, ℝ)
    let LatticeNorm := fun r : E → ℝ =>
      (∀ f, 0 ≤ r f) ∧ (∀ f g, r (f + g) ≤ r f + r g) ∧
      (∀ (a : ℝ) f, r (a • f) = |a| * r f) ∧
      (∀ f g, |f| ≤ |g| → r f ≤ r g) ∧ (∀ f, r f = 0 → f = 0)
    let Weak := fun (positive : Prop) (r : E → ℝ) (K : ℝ) =>
      1 ≤ K ∧ ∀ (A : Set E) (f : E), A.Nonempty → DirectedOn (· ≤ ·) A →
        (positive → ∀ g ∈ A, 0 ≤ g) → IsLUB A f →
        ∀ M : ℝ, (∀ g ∈ A, r g ≤ M) → r f ≤ K * M
    let Seq := fun (r : E → ℝ) (K : ℝ) =>
      1 ≤ K ∧ ∀ (u : ℕ → E) (f : E), Monotone u → (∀ i, 0 ≤ u i) →
        IsLUB (Set.range u) f → ∀ M : ℝ, (∀ i, r (u i) ≤ M) → r f ≤ K * M
    let Complete := fun r : E → ℝ =>
      ∀ u : ℕ → E, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, r (u i - u j) < ε) →
        ∃ f : E, Tendsto (fun i => r (u i - f)) atTop (𝓝 0)
    let I := fun n : ℕ => {x : X | (1/2 : ℝ)^n < x.val ∧ x.val < 2*(1/2 : ℝ)^n}
    let q := fun f : E => sSup (Set.range (fun n : {j : ℕ // 1 ≤ j} =>
      (L⁻¹)^n.val * sSup ((fun x => |f x|) '' I n.val)))
    ∃ p : E → ℝ, LatticeNorm p ∧ ¬Complete p ∧
      IsLeast {K : ℝ | Weak True p K} L ∧ IsLeast {K : ℝ | Weak False p K} L ∧
      IsLeast {K : ℝ | Seq p K} L ∧
      IsGreatest {r : E → ℝ | LatticeNorm r ∧ Weak True r 1 ∧ r ≤ p} q ∧
      IsGreatest {r : E → ℝ | LatticeNorm r ∧ Seq r 1 ∧ r ≤ p} q ∧
      (¬ ∃ (r : E → ℝ) (a b : ℝ), LatticeNorm r ∧ Seq r 1 ∧
        0 < a ∧ 0 < b ∧ ∀ f, a * p f ≤ r f ∧ r f ≤ b * p f) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ f : E, 0 ≤ f ∧ f ≤ 1 ∧
        (∀ x ∉ I n, f x = 0) ∧ p f = 1 ∧ q f = (L⁻¹)^n

/- Compatibility with the original problem codes. -/
alias q1 := unbounded_AM_factorization_cost
alias q5 := complemented_AM_space_not_isomorphic_to_any_CK
alias q7 := C01_not_complemented_in_sigma_complete_lattices
alias q8 := reflexive_lattice_without_complemented_disjoint_spans
alias q3 := lattice_with_no_hyperplane_isomorphic_to_a_lattice
alias q6 := complemented_subspace_without_unconditional_basis
alias r7 := free_lattice_left_inverse_infimum_not_attained
alias f1 := non_WCG_space_with_WCG_free_lattices
alias f8 := free_lattice_WLD_iff_WLD_and_separable_L1_ranges
alias a1 := metric_approximation_without_positive_approximation
alias a2 := positive_nuclear_operator_with_trace_neg_one
alias a3 := dual_space_not_isomorphic_to_any_lattice_dual
alias rk := riesz_kantorovich_fails_in_regular_operator_lattice
alias cm := nonuniform_calderon_couple_of_AM_spaces
alias fx := levi_fatou_lattice_uncomplemented_in_its_bidual
alias ab := prescribed_weak_fatou_constant_without_fatou_renorming

end BL.Statements
