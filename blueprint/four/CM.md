# CM · original proof plan

> Lean proof available in [`BL.CM.main`](../../Lean_Code/CM/Main.lean). See the [implementation guide](README.md#lean-constructions) for the actual proof route. These design notes preserve the earlier mathematical plan and its suggested interfaces.

The [chapter](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/blueprint/src/four/cm.tex) treats Problem 2 and the proof on lines 907–1570 of [the manuscript](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex). The main route ends at `BL.CM.main`. The bound for a single fixed input and the complex corollary are separate routes, `BL.CM.fixedInput` and `BL.CM.complex`. Names in the chapter are proposed declaration names. The [source inventory](CM.json) records literal anchors in the existing project and mathlib.

## Public interface

Use `namespace BL.CM` with `open Filter Topology Set` and `open scoped ENNReal`. All witnesses fit in `Type`. Bundle a Banach space `V` with carrier, `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace`. Give the carrier a `CoeSort` and mark the structure fields as instances. Extend that bundle for the real lattice endpoints with `Lattice`, `IsOrderedAddMonoid`, `PosSMulMono ℝ`, `HasSolidNorm`, and a proof of `BL.IsAMSpace` on the same carrier. Expose the following interfaces, shown as signatures and defining predicates. The bundles and their conversions are part of the planned work.

```lean
structure Nested where
  E₀ : AM
  E₁ : AM
  ι : E₀ →L[ℝ] E₁
  inj : Function.Injective ι
  contr : ‖ι‖ ≤ 1
  mapAbs : ∀ u, ι |u| = |ι u|
  ideal : BL.IsLatticeIdeal ι.toLinearMap.range

structure Map (A B : Nested) where
  T₀ : A.E₀ →L[ℝ] B.E₀
  T₁ : A.E₁ →L[ℝ] B.E₁
  comm : ∀ u, T₁ (A.ι u) = B.ι (T₀ u)

def K (A : Nested) (t : ℝ) (x : A.E₁) : ℝ :=
  sInf (Set.range fun u : A.E₀ => ‖u‖ + t * ‖x - A.ι u‖)

def Dominated (A : Nested) (y x : A.E₁) : Prop :=
  ∀ t : ℝ, 0 < t → K A t y ≤ K A t x

def Cost {A B : Nested} (T : Map A B) : ℝ := max ‖T.T₀‖ ‖T.T₁‖

def Calderon (A : Nested) : Prop :=
  ∀ x y, Dominated A y x → ∃ T : Map A A, T.T₁ x = y

def Uniform (A : Nested) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, Dominated A y x →
    ∃ T : Map A A, T.T₁ x = y ∧ Cost T ≤ C
```

The proposed statement of `main` uses the universal inequality over realizing maps. The infimum form follows from nonemptiness by `Calderon` and the lower bound. If both are desired as fields, add the same bound on `sInf` of the set of costs. Use `BL.Q3.WeakUnit` from the existing project or unfold its two clauses with `BL.DisjointVec`.

```lean
∃ A : Nested, Calderon A ∧ ¬ Uniform A ∧
  (∀ y : A.E₁, 0 < y → ∃ u : A.E₀, 0 < A.ι u ∧ A.ι u ≤ y) ∧
  (∃ u : A.E₀, BL.Q3.WeakUnit (A.ι u)) ∧
  (∃ z : A.E₁, z ∉ closure (Set.range A.ι)) ∧
  ∀ m : ℕ, 1 ≤ m → ∃ x y : A.E₁,
    (∀ t : ℝ, 0 < t → K A t x = K A t y) ∧
    ∀ T : Map A A, T.T₁ x = y → (m : ℝ) / 100 ≤ Cost T
```

One couple precedes the quantifier over rows. The larger endpoint is the sum space. The identity map on it and the map `ι` identify both ideals in the same vector lattice. The statement quantifies over arbitrary bounded real linear maps satisfying the two endpoint conditions. A pair of endpoint maps is equivalent to the paper's single map because `ι` is injective and the larger endpoint is the entire sum.

## Module order and data

The following file names are suggestions under a future `Lean_Code/CM/` directory. Every cross-reference below denotes a node of the CM chapter.

| Module | Nodes | Implementation boundary |
| --- | --- | --- |
| `Couple` | `spaces` through `rankOne` | Include `Map.comp`, endpoint restriction, addition, scalar multiplication and rank one maps. Keep the general three-space presentation for `fixedInput`. |
| `Products` | `families` through `finiteSums` | Use `lp V ∞` for an indexed product, the native max product for pairs and `BL.Q1.C0` for natural-index null families. Use the cofinite filter for a general null array. |
| `Free` | `free` through `orbit` | A free point is `{q : Ultrafilter ℕ // (q : Filter ℕ) ≤ cofinite}`. Store an infinite partition and its chosen points in a record `Blocks`. Store the distinguished ultrafilter with `Ultrafilter.bind`. |
| `Cube` | `cube` through `local` | Use `Label q := {A : Set ℕ // A ∉ q.val}`, `Bits q := Label q → Bool` and `Point q := Free × Bits q`. Model `F q` as a closed submodule of `C(Point q, ℝ)`. The short name `local` can be written `«local»` in a declaration. |
| `Row` | `rows`, `rowBounds` | For block data `B`, use an orbit subtype of `Free` and a separate subtype omitting `p`. The bounded product for `Row B m` stores the scalar sequence, all off-`p` functions and the normalized `p` function. |
| `Exhaust` | `charge` through `exhaust` | Define supported submodules by vanishing off a set. Take norms of restrictions by composing with `subtypeL`. Define quantitative tail bounds by eventual inequalities. |
| `Control` | `near` through `control` | Prove joint disjoint-set exhaustion, then finite control for an arbitrary type of tests with `Finset` supports. Instantiate only at the end with the finite points of the cube. |
| `Partition` | `partitions` through `colors` | Real charges, partition infimum, countably additive component, balanced finite colorings. A probability-space API is unnecessary. |
| `Tests` | `diagonalData` through `legal` | Bundle an operator and the two diagonal hypotheses. Choose partition and color data only after restricting its second coordinate to the auxiliary kernel. |
| `Selection` | `cutoff` through `smallBand` | Keep a record of chosen tests, disjoint supports, increasing block numbers and the inequality for every step. Choose the infinite index subset after that sequence. |
| `Lift` | `relaxed` through `obstruction` | Extend to a larger submodule, build the three groups per auxiliary coordinate, estimate on the unit vectors and invoke the diagonal estimate. |
| `Base` | `selectors` through `baseCalderon` | Selector product, weighted inclusion, clipping formula, earlier and later level maps. |
| `Cost` | `insert` through `baseCost` | Contractive insertion, equality of functionals and weighted matrix estimates. |
| `Dense` | `enlargement` through `main` | Embed as a closed range, adjoin convergent sequences, prove the retraction, closure, ideal, weak unit and realization results. |
| `Complex` | `complexModel` through `complex` | Complex function spaces and linear extensions. Obtain lower bounds by real-part restriction. |

Use natural indices from zero in Lean for all positive sequences. In the level formulas write `lev n := n + 1`, `Selector := (n : ℕ) → Fin (n + 2)` and `Omega := Σ n : ℕ, Fin (n + 2)`. Then `w n := (2 : ℝ) ^ ((n+1)^2)`. The row index `m` retains its numerical value, supplied with `1 ≤ m`. Row `m` occurs exactly when `m ≤ lev n`. The forward-map condition remains `n ≤ j n`. Use `Nat.nth` or the increasing order isomorphism of an infinite natural set to reindex a subsequence. Replace `2^{-n}` with `(1/2 : ℝ)^(n+1)` when the paper index starts at one.

## Proof interfaces and audit

**The functional.** For the general presentation use injective `i₀ : A₀ →L[ℝ] E`, `i₁ : A₁ →L[ℝ] E` and surjectivity of addition on the product. Define admissible costs by an existential decomposition. Prove nonemptiness and a zero lower bound before using real `sInf`. For two ideals, `idealSum` derives separation of the sum seminorm from domination by an absolutely convergent series and proves completeness by lifting a summable sequence of differences. Specialize to `i₁ = id` to identify this infimum with `K`. The bound for one input uses a closed submodule of operator triples with the ambient product norm. This avoids assigning a new norm to the space of triples. The ratio space still needs a norm construction. Use a fresh carrier for the subtype of `E` with ratios bounded above and the supremum of the ratios as its norm. Its completeness follows from the uniform Cauchy bound in `fixedInput`. For `closure`, the distance is to a nonempty subspace, where `Metric.infDist_closure` and `IsClosed.notMem_iff_infDist_pos` apply.

**Ultrafilters.** At each bounded function, first take values in its compact closed norm ball. The continuous extension on ultrafilters with this target can be composed with subtype projection. Show independence of the radius by uniqueness of the ambient limit. All operations on traces then follow by limit uniqueness. A point of the orbit is the ultrafilter itself with a membership proof. Using a generating map as the point would duplicate indices whenever two maps have equal images. For the injection into sequences choose one representative for each orbit point, with the equality to that point as its certificate.

**Compact coordinates.** The product model removes a quotient from the implementation. Continuous functions constant on the zero fibre descend to the quotient by its defining universal property. Pullback is an isometry because the quotient map is onto. Independently, the chapter proves everything directly on the product. The bit string alone separates free points, since every distinguishing set or its complement is a usable label. This gives a closed embedding into the bit cube and a Tietze extension constant on the zero fibre. The choice of extension is arbitrary for a lift of one function or for each fixed multiplier. Never choose a separate extension for each varying input of a proposed linear operator. The local formula and the three groups in `lift` provide the needed linearity.

**Normalized storage.** On `Row B m` take the kernel of all equations comparing the scalar trace with each auxiliary trace. On the distinguished coordinate compare it with `(m : ℝ) • τ p z` if `z` denotes the stored value. Give the coordinates read accessors that undo this normalization. This permits identity maps on raw pairs between different values of `m` while keeping the norm instances separate. At the selector level the distinguished stored value is divided by `d h`. Do not require a uniform bound on the unscaled distinguished functions over all selectors. The auxiliary functions in insertion at `p` can use the original input only when the selector chooses row `m` on a member of `p`.

**Additivity and colors.** Take a record `Charge S` with `val : Set S → ℝ`, nonnegativity, zero at the empty set and disjoint binary additivity. For a finite measure add the proposition that the sums on each disjoint sequence have `HasSum` equal to the value on the union. This separates countable additivity from the finite additivity of a restriction norm. The partition infimum proof uses only bounded finite subsums. In the color step use a finite-range moment computed from the level sets of each finite-range simple function. The finite-square expansion proves convergence jointly for a target color that can depend on all the colors. The proof does not assume that a finite measure on the power set of the orbit is supported on countably many points.

**Control.** The proof of `trim` replaces regular Borel representation on the Stone space of the off-`p` indices by finite set differences with a common upper cutoff. It never uses countable additivity of a charge. To form an admissible charge use an ultrafilter refining `atTop` on finite exclusion sets. At a strict inequality the witness set belongs to that ultrafilter. Apply the finite control lemma at half the requested threshold so the supremum of the resulting evaluations satisfies the strict bound stated in the paper. Pairwise disjoint supports imply eventual avoidance of each fixed finite set. This is the only convergence required for a sequence of evaluation differences.

**Selection and extension.** A legal test carries its block index, an infinite subset of that block, the two avoidance properties and its strict evaluation bound. To formalize `good`, negate the assertion with quantifier order `∃ k, ∀ n F h, ∃ test, ...`. This yields a single blocking triple of parameters for each color count. The choice for one count can then exclude all previous supports while retaining failure for its original parameters. The kernel product `M` on the off-`p` orbit has no renorming. In `extendV`, use the isometric inclusion of `M_D` into `Z_D` and Hahn–Banach on each scalar output. Use the resulting definition on the sum of submodules, or choose any decomposition, prove independence, and only then prove additivity and homogeneity. The norm bound on the extension over the whole relaxed space is `2*C+2*η`. On inputs vanishing on `D` the replacement cost drops to `η*‖f‖`.

**Numerical checks.** In `liftCost`, the changed coordinates cost at most `2*η` off the distinguished and omitted coordinates, `4*C/m` at the distinguished coordinate, and `η` on the omitted coordinates. With `η=1/50` and `C/m<1/100` the sum is below `1/10`. Thus the diagonal is greater than `13/20` and in particular greater than `1/2`. The eventual upper bound in `phillips` with tolerance `1/10` is `7/50`. For the matrix recovery, split the absolutely convergent row at the diagonal before comparing the two tails. The lower tail is bounded by `C*i*r(i-1)/r(i)` and the upper tail by `C*r(i)/r(i+1)` in manuscript indices.

**Enlargement.** Define the larger endpoint as the preimage of the closed isometric range of the original larger endpoint under the scalar-and-limit map. The retraction into the original space can use the inverse on that range, with its isometry proved first. The exact clipping formula uses the sum of the two decomposition costs. The equality for row exchanges holds for every positive real parameter. Retraction gives equality after enlargement. To realize a pair in the enlarged closure with zero scalar input use the lower scalar bound at every weight. This establishes that the entire output lies in the smaller endpoint.

**Scope.** The chapter retains the manuscript constants and the distinct claims of order density and proper norm closure. It gives an example in a common vector lattice, leaving the stronger saturated solid function space question open. The complex route uses the real order on the conjugation-fixed part and complex linear operators.
