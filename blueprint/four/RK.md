# Riesz–Kantorovich · original proof plan

> Lean proof available in [`BL.RK.main`](../../Lean_Code/RK/Main.lean). See the [implementation guide](README.md#lean-constructions) for the actual proof route. These design notes preserve the earlier mathematical plan and its suggested interfaces.

The [annotated chapter](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/blueprint/src/four/rk.tex) covers [Problem 1](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L52), [the theorem](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L125) and [the final seminorm assertion](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L894). Its 76 names under `BL.RK` are proposed declarations. [RK.json](RK.json) lists literal source anchors checked in the workspace.

## Public statement

Use real scalars and the existing Banach lattice classes. The notation below describes Lean interfaces. A bundle `Space` carries a type `X : Type` and the following instances.

```lean
[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
[Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
```

A `CoeSort` for `Space` and instance projections permit quantification over `E F : Space`. Use `Positive T := ∀ x, 0 ≤ x → 0 ≤ T x` on linear maps. First prove automatic continuity in `solid`. Then represent a regular operator by a new type `Reg E F` with a field `val : E →L[ℝ] F` and the property

```lean
∃ U V : E →L[ℝ] F, Positive U ∧ Positive V ∧ val = U - V
```

Transport vector operations from the submodule of these maps. For closure under real scaling, swap the positive witnesses when the scalar is negative. Use an injective projection to continuous linear maps. Give the new type its own order, with
`R ≤ S ↔ ∀ x, 0 ≤ x → R.val x ≤ S.val x`.
Prove antisymmetry by decomposing each argument into positive and negative parts. Comparison on all signed inputs would give a different order.

A suitable public interface for `problem` and `properties` is

```lean
PairLattice (R : Type) [PartialOrder R] :=
  ∀ a b : R, (∃ s, IsLUB ({a,b} : Set R) s) ∧ (∃ t, IsGLB ({a,b} : Set R) t)
Values (B : Reg E F) (x : E) := B.val '' {y : E | |y| ≤ x}
Formula (E F : Space) :=
  ∀ B M : Reg E F, IsLUB {B,-B} M →
    ∀ x : E, 0 ≤ x → IsLUB (Values B x) (M.val x)
Hom (P : Reg E F) := ∀ x : E, P.val |x| = |P.val x|
Fatou (p : Seminorm ℝ X) :=
  ∀ (A : Set X) (x : X), A.Nonempty → DirectedOn (· ≤ ·) A →
    (∀ a ∈ A, 0 ≤ a) → IsLUB A x → IsLUB (p '' A) (p x)
Props (X : Space) :=
  (∀ x : X, ¬ BL.IsLatticeAtom x) ∧
  (∀ a b : X, TopologicalSpace.IsSeparable (Set.Icc a b)) ∧
  ¬ BL.IsDedekindSigmaComplete X ∧
  ∀ p : Seminorm ℝ X, Continuous p →
    (∀ a b, |a| ≤ |b| → p a ≤ p b) → Fatou p → p = 0
```

The proposed statement of `BL.RK.main` is

```lean
∃ E F : Space, Props E ∧ Props F ∧ PairLattice (Reg E F) ∧ ¬ Formula E F ∧
  ∃ (P₀ P₁ : Reg E F) (x : E),
    0 ≤ P₀ ∧ 0 ≤ P₁ ∧ Hom P₀ ∧ Hom P₁ ∧
    ‖P₀.val‖ ≤ 1 ∧ ‖P₁.val‖ ≤ 1 ∧
    0 < x ∧ P₀.val x = P₁.val x ∧ 0 < P₀.val x ∧
    IsGLB {P₀,P₁} 0 ∧
    (∀ y : E, |y| ≤ x → P₀.val y = P₁.val y) ∧
    let B := P₀ - P₁
    IsLUB {B,-B} (P₀ + P₁) ∧ IsLUB {B,0} P₀ ∧
    IsLUB (Values B x) 0 ∧ 0 < (P₀ + P₁).val x
```

`PairLattice` is stated on the same operator order throughout. The pair witnesses uniquely specify the operations. They supply a local `Lattice` using choice and the defining `IsLUB` and `IsGLB` inequalities. This avoids imposing a lattice instance on regular operators for arbitrary spaces. The zero supremum and strictly positive evaluated modulus contradict `Formula` by uniqueness.

## Module order

Stage future files under `Lean_Code/RK/`. Each range lists chapter declarations in order. A declaration may be an aggregate theorem with local helper lemmas.

| Proposed module | Nodes | Immediate inputs | Output |
|---|---|---|---|
| `Order` | `problem` through `series` | `Lean_Code.Core.Band.Defs` | Positive and regular maps, solidity, finite tail tests |
| `Forest` | `forest` through `masks` | `Order` | The finite-test norm and pointwise closure |
| `Roots` | `roots` through `interpolate` | `Forest` | Closed span, recognition and cuts |
| `Matrix` | `weight` through `matrix` | `Roots` | Scalar positive series, matrix action and domination |
| `Arrays` | `letters` through `overlap` | `Forest`, finite fields and cardinal arithmetic | Path-indexed averaging supports |
| `Pieces` | `pieces` through `meets` | `Arrays`, `Roots` | Row masks, common sublattice and ideal |
| `Coefficients` | `coeff` through `copies` | `Pieces`, real geometric Hahn–Banach | Coefficients, interval truncations, coordinate maps |
| `Requests` | `requests` through `candidateBounds` | `Matrix`, `Coefficients` | Three request types and candidate answers |
| `Choice` | `ad` through `exactOccurrence` | `Requests`, ultrafilter compactness, cardinal arithmetic | One well-founded choice for all tests |
| `Off` | `noOff` through `off` | `Choice` | Vanishing off-diagonal row tails |
| `Diagonal` | `twoPieces` through `diag` | `Off` | Three scalars, domination and their relation |
| `Factors` | `columns` through `factorLattice` | `Coefficients`, quotient and extension results | Column and quotient factors |
| `Decomposition` | `remainder` through `operatorOrder` | `Diagonal`, `Factors` | Positive cone and order isomorphism |
| `Properties` | `properties` through `fatou` | `Coefficients`, `children` from `Diagonal` | Atomlessness, sequence witness, deep suprema |
| `Main` | `main` | `Decomposition`, `Properties` | Existential example and formula failure |

## Forest and matrix interfaces

Use an inductive type `Src` with names `A, B₀, B₁` and `Tgt` with names `A, B`. Parameterize the common forest by `C : Type`, `[Fintype C] [Nonempty C]`. The row numbering in print begins at one. Store a row by its predecessor, so `n : ℕ` denotes printed row `n+1`. A cutoff through printed row `N` keeps exactly indices in `Finset.range N`.

```lean
P (r : ℕ) := 2 ^ (4 ^ r)
K (n : ℕ) := Fin (P (n+1))
Edge      := Σ n : ℕ, K n
Vertex C  := C × List Edge
child     : Vertex C → (n : ℕ) → K n → Vertex C
pi        : Vertex Src → Vertex Tgt
Test      : Vertex C → Finset (Vertex C) → Prop
finite    : Submodule ℝ (Vertex C → ℝ)
Y C       := ↥(finite C)
coord     : Vertex C → Y C →L[ℝ] ℝ
mask      : Set (Vertex C) → Y C →L[ℝ] Y C
row       : Vertex C → ℕ → Y C →L[ℝ] Y C
root      : Vertex C → Y C
U         : Submodule ℝ (Y C)
shell     : Vertex C → ℕ → ↥(U C)
```

Use `List.IsPrefix` on the word component. Give `Test` constructors for the empty set, singleton, and a row with child family `D : K n → Finset (Vertex C)` and hypotheses `∀ i, Test (child t n i) (D i)`. Its result uses `Finset.univ.biUnion D`. Prove containment in the cone before the disjoint-union sum identity. The empty constructor makes heredity and the singleton extension literal. The predicate of `finite C` only quantifies over finite tests at roots and a real common bound. Use an `AddGroupNorm` on a type alias for this submodule, defined by `sSup` of test values. [Dyadic/Space/Norm.lean](../../Lean_Code/Dyadic/Space/Norm.lean) provides the norm and lattice instance pattern. Use separate raw function definitions for roots and pieces, prove their test bounds and then package membership.

Define `U` by `(Submodule.span ℝ (Set.range root)).topologicalClosure`. Prove `recognition` with the quantified local estimate

```lean
∀ d t ε, 0 < ε → ∃ g ∈ U C, coneRestrict t g = g ∧
  ‖coneRestrict t y - g‖ ≤ ‖depthBelow t d y‖ + ε
```

before using global depth convergence. In `functional`, prove first that all finite weighted sums over a cone are bounded by the value of the functional there. Form the residual positive functional after subtracting the scalar series. The finite-level approximation applies to the residual, whose shell weights vanish. In particular it never requires convergence in norm of the sums of all rows of a root.

```lean
Table := Vertex Tgt → Vertex Src → ℝ
BddTable (m : Table) :=
  (∀ q p, 0 ≤ m q p) ∧
  ∃ (col : Vertex Src → Y Tgt) (C : ℝ), 0 ≤ C ∧
    (∀ q p, coord q (col p) = m q p) ∧
    ∀ (y : Y Src) (J : Finset (Vertex Src)), 0 ≤ y →
      ‖∑ p ∈ J, coord p y • col p‖ ≤ C * ‖y‖
act    : {m : Table // BddTable m} → Y Src →L[ℝ] Y Tgt
offTab : {m : Table // BddTable m} → {m : Table // BddTable m}
```

The witnesses `col` and `C` belong inside a proposition. This keeps the cardinal estimate for the request type a calculation about real tables. Expose `HasSum (fun p ↦ m q p * coord p y) (coord q (act M y))`. The pointwise limit lemma for a dominated sequence uses real tail control for each fixed target coordinate. The generic `matrix` theorem takes submodules `X W` in the two ambients with closedness, modulus closure and `U ≤ X`, `U ≤ W` in their respective forests. Its domination clause additionally assumes `BL.IsLatticeIdeal ((U Src).comap X.subtype)`.

## Arrays, generators and the simultaneous choice

```lean
Bits      := ℕ → Bool
Letter    := Set ℕ × ((n : ℕ) → K n → ℝ≥0) × Bits
Path      := List Letter
support   : Path → (n : ℕ) → Finset (K n)
weightAt  : Path → (n : ℕ) → K n → ℝ
Cut t n i := {z : Y C // z ∈ U C ∧ 0 ≤ z ∧ z ≤ root (child t n i)}
```

* Define the supports by a left fold with state `(m,D)` carrying the level and all row supports. Maintain the invariant `∀ n, (D n).Nonempty → m ≤ n + 1 ∧ (D n).card = P (n + 1 - m)`. A retained row satisfies `m ≤ n`, so its field is `GaloisField 2 (4 ^ (n-m))` with positive exponent. Use `Fintype.equivOfCardEq` on the finite parent subtype and the fourfold product, and on the corresponding bit prefixes and the field. The partition depends only on the parent and row. The line is selected after reading the code of the new letter. A fixed maximizing choice resolves ties.
* Use an injection `Letter ↪ Bits` on the whole triple. It controls disjointness even if two histories first diverge in the scores or allowed rows. At a surviving row the parent weight is the inverse of its support cardinality in ℝ. Set the weight to zero off the support. All natural subtraction in the field exponents is guarded by the row invariant. The estimates on overlap compare ancestor supports by a ratio, and incomparable paths by the one-point intersection after the first differing bit.
* A `Piece C` stores its base, path and dependent cut function. Keep eligibility as a predicate. A `Generator C` stores a positive number of positions bounded by three with a function from that finite type to pieces. Its conditions include the equal-base and strict-ancestor row exclusions. An admissible `Family C I` has an indexed family of generators and the path inequality at distinct positions in `Σ i : I, Fin (length i)` with equal bases. Use `I` for target stages, and a dependent sum of stages with permitted copy choices for the source. Pure B has two choices. Every other stage has one. The designated copy in a request is retained in the data.
* The ambient closed sublattice `V` is defined by two limit predicates. Prove `U ≤ V` and the ideal property there before applying it to individual pieces. Let `X₀` be the sum of `U` and the generator span, `X` its topological closure. Express the finite expansion with `I →₀ ℝ`. A continuous coefficient `φ : Y C →L[ℝ] ℝ` is constructed from one eligible piece by separating `J_a` and `a`. Its positivity is proved only on `X`. For `dominatedTest`, no uniform bound on the norms of the coefficients is needed. A fixed finite support is used after choosing an approximant for the dominating vector.

For `requests`, use a sum of the subtypes of valid off-diagonal and valid separated data, together with a singleton mixed type. Rows can be stored in `ℕ → Finset ℕ`, evaluation tests in `ℕ → Finset (Vertex Tgt)`. The tail and gap conditions are proof fields. Paths are finite words on a type of cardinal at most the continuum. Encode every request by countable real data. In particular the cardinal argument never enumerates ambient dual spaces.

```lean
Rank   := (#Bits).ord.ToType
sched  : Rank → Request
choose : Rank → Bits
cand   : Request → Bits → Candidate
φ L    : Rank → Bits → Y Tgt →L[ℝ] ℝ
```

Take a bijection of `Rank` with `Request × Bits` for `sched`. The support family uses the existing `BL.Q5.Select.path` with its infinitude and finite intersections. Its indices can be used directly on the zero-based Lean side. For `rowTest`, apply `Ultrafilter.of (atTop : Filter ℕ)` to the strictly increasing sequence of selected indices from `path_sequence`. Use the same filter to take all scalar limits. The ambient `L` is set to zero outside off-diagonal requests. The functionals indexed by a candidate depend on that candidate alone.

Let `next i : (∀ j, j < i → Bits) → Bits` avoid each earlier label and two countable exceptions, as specified by `success`. Prove existence for every prospective history. Use `wellFounded_lt.fix` and `WellFounded.fix_eq` as in [AM/Selection/Construction.lean](../../Lean_Code/AM/Selection/Construction.lean). [AM/Selection/Order.lean](../../Lean_Code/AM/Selection/Order.lean) supplies the ordinal model and cardinal argument. Its theorem `fresh` uses that chapter's entry structure, so reproduce its cardinal inequality for the current sets. The order of quantifiers for `exactOccurrence` is

```lean
∀ (T : E →L[ℝ] F) (hT : Positive T), ∀ r : Request, ∃ i : Rank,
  sched i = r ∧ ∀ N : ℕ,
    inclF (T (tailE i N)) = act (matrixOf T hT) (inclE (tailE i N))
```

Here `tailE i 0` is the specified source generator. Inclusion into the ambient space is explicit. The stage can depend on both the operator and the request.

## Finishing the operator theorem

1. **Off-diagonal.** Use the exact occurrence and `dominatedTest` with earlier stages as the exceptional set. If a tail estimate fails, isolate successive finite input blocks before locating target rows. Clip at a fixed depth using the positive image of the whole generator. A single piece may be outside `E`. Do the subsequent row selection in the ambient space. The final thinning ensures each selected target row misses all the other input blocks.
2. **Diagonal.** The conclusion of `cluster` is one scalar per source tree, before universal quantification over all bases and paths in that tree. State `twoPieces` for any ambient approximant and a vector of the generated target space. Apply its uniform bound separately for each deletion level. The generator coefficient can vary with that level. In `diagLower`, hold the shell cutoff fixed while passing to the child limit, and then let it tend to infinity. The mixed request gives equality of the A coefficient with the sum of the two B coefficients.
3. **Columns.** Use `Column := {h : Vertex Src → F // ∀ x : E, 0 ≤ x → Summable (fun p ↦ coord p (inclE x) • |h p|)}`. Give the family its pointwise lattice structure by proving linear and modulus closure. The sum for signed arguments follows by order domination and the finite-tail criterion. Keep `K` ambient until `columnClosed` and `cutAll`. The singleton at a source vertex belongs to the ambient space. Applying an operator defined only on `E` to it would be invalid.
4. **Quotient.** Let `Factor` be the differences of two positive maps each vanishing on `U_E`. Keep both vanishing hypotheses. The normed quotient can be used in `quot` with the submodule inside `E`, using positive parts to lift positive classes. For its operator lattice use the dense finite-expansion submodule directly. Define the prescribed absolute values there. The bound by `G |x|` permits `LinearMap.extendOfNorm` with the dense inclusion. Leastness is tested on generators and transferred to positive limits.
5. **Order isomorphism.** Use a linear map from `(ℝ × ℝ) × Column × Factor` to `Reg E F`. Prove injectivity on signed tuples with the shell limit and the finite groups of immediate children of a B vertex. Surjectivity on positive cones yields surjectivity by subtraction and order reflection by uniqueness. Prove `IsLUB` and `IsGLB` transport by pulling upper and lower bounds back through the bijection.
6. **Further properties.** State the failing increasing sequence with `Finset.range N` filtered by even printed indices. For `deep`, index by finite sets in the subtype of descendants at exactly the indicated distance. Their least upper bound is proved inside the generated space from the child estimate. The raw pointwise supremum in the ambient space has different values above that level. For `fatou` the directed sets of finite sums and of deletions' complements suffice.

## Audit and changes from the manuscript

The audit found no need for additional hypotheses. The following constructive choices and proof changes are explicit in the chapter.

* [Finite tests and the matrix](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L169) use the empty test as an additional constructor. It allows restriction to subsets without changing any supremum, since an empty branch can be completed using arbitrary singleton tests. The span of roots is shown to be a sublattice by recognition. The scalar residual argument supplies all finite-depth approximation steps.
* [The child arrays](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L282) use length-`p` lines in four dimensions over the field of size `p`. This preserves the prescribed support sizes and mean inequality and avoids sorting points on a longer line. Encoding each full letter makes all potential parents available before the recursion. There is no need to skip an occurrence whose parent has yet to be used.
* [The recursion](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L411) uses a scalar ultralimit for a single row functional. Instead of storing row filters for future avoidance, apply the almost disjoint estimate directly to every older ambient functional killing the separable part. Only countably many labels per earlier stage must be excluded. The initial-segment argument remains valid for singular continuum.
* [The off-diagonal contradiction](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L620) uses one finite truncation of the dominating image and coefficient limits on that finite set. This gives the required functional convergence without a separate monotone convergence theorem on the quotient.
* [The diagonal proof](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L686) uses compactness and a finite cover of the allowed scalar interval to select a common cluster value. It includes the zero-norm case. [The quotient factor](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L788) is implemented on the original space and its equivalence with the quotient formulation is proved separately. The signed uniqueness proof reads individual columns using shell convergence.
* The stronger seminorm conclusion from the manuscript is included in `Props`. The existing atom and countable order-completeness predicates are reused with their original meanings.

The source manifest distinguishes existing project files from mathlib paths. Generic library declarations are direct tools. The files on dyadic norms and AM-space selection also serve as implementation examples for new RK structures, whose hypotheses differ from the earlier project.
