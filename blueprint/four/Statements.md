# Four statement checks

These four expanded propositions are independent checks of the [public statements](../../Showcase.lean). Both `make verify-complete` and `make four-interfaces` ask Lean to prove each equality by `rfl` and to check the construction and showcase proofs at these types. FX keeps the universe of the possible predual arbitrary.

```lean
import Showcase_WithProofs

open Filter Topology Set
open scoped BL
universe v
```

## RK

Use separate suprema and infima in the operator order on all regular maps. A least upper bound in this order need not be the pointwise supremum. The last condition on an interval is an actual least upper bound in the codomain. The same two spaces witness the vanishing of every continuous Fatou lattice seminorm, as in the [chapter](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/blueprint/src/four/rk.tex).

```lean
#check (show Prop from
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
      IsLUB ((fun y => (P₀-P₁) y) '' {y : E | |y| ≤ x}) 0 ∧ 0 < (P₀+P₁) x)
```

## CM

For nested couples the larger endpoint is the sum space. Keep the smaller endpoint's own norm. A realization uses commuting endpoint maps, allowing arbitrary signs. The lower bound concerns the same pair of equal functionals for all realizing maps. The Calderón assertion ensures that at least one such map exists.

```lean
#check (show Prop from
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
      ∀ U V, Sends x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖)
```

## FX

The positive unit ball condition is written with both Levi and Fatou consequences. A retraction has no positivity requirement. The final quantifier over duals has an independent universe. For the quantitative theorem and the separate triangle example see [FX.md](FX.md).

```lean
#check (show Prop from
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
      ¬ BL.IsComplementedIn E (StrongDual ℝ Z))
```

## AB

The order and topology on the argument of a gauge are the ordinary ones on continuous functions. The alternative norms are real-valued functions. The family version quantifies over real upper bounds, so it remains meaningful on signed families with no norm bound. The smaller class of sequence tests suffices to exclude all equivalent Fatou norms.

```lean
#check (show Prop from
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
        (∀ x ∉ I n, f x = 0) ∧ p f = 1 ∧ q f = (L⁻¹)^n)
```
