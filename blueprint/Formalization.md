# Lean formalization

The [results article](../Results/results.pdf) follows the [statement showcase](../Showcase.lean) in order. The [proof showcase](../Showcase_WithProofs.lean) proves each proposition under the matching name in `BL.Showcase`. The [verification report](verification.md) links each numbered result to its formal statement and proof.

## Checking a theorem

With the pinned toolchain and mathlib installed, run `lake build` first. For example, the following query checks the joint Q3 and Q8 conclusion at an arbitrary universe level and reports all axioms used by its proof.

```bash
lake env lean --stdin <<'LEAN'
import Showcase_WithProofs

universe v
example : BL.Statements.lattice_with_no_hyperplane_isomorphic_to_a_lattice.{v} :=
  BL.Showcase.lattice_with_no_hyperplane_isomorphic_to_a_lattice.{v}
#print BL.Statements.lattice_with_no_hyperplane_isomorphic_to_a_lattice
#print axioms BL.Showcase.lattice_with_no_hyperplane_isomorphic_to_a_lattice
LEAN
```

At the repository root, `make verify-complete` checks the inventory and the entire build. The Lean audit inspects the transitive axiom dependencies of each declaration in the project modules. The audit checks every public statement against its theorem with all universe parameters present. It also checks that the original problem codes are working aliases. For the four additional results it uses `rfl` to compare each expanded [blueprint proposition](four/Statements.md) with both the public type and the internal target. It then checks the corresponding proofs against both types. `make replay` runs the kernel again on compiled project declarations in each module's import environment.

## Proof inventories

[The first plan](plan.json) and [the second plan](four/plan.json) preserve the original mathematical dependencies. The source ranges in each refer to the Git revision recorded as `source_revision`. The article and the Lean audit are independent of these archived TeX files. Use `python3 scripts/blueprint.py --target RK` to list a route, or give a label such as `r7:mass` to inspect a single dependency chain.

The [review](Review.md) and [second guide](four/README.md) document how the Lean constructions relate to the mathematical plans. A mathematical step may correspond to several Lean lemmas.

## Mathematical interface

The project uses mathlib revision [db584cd6d4](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) with Lean 4.33.0, matching [Structured Coordinate Systems](https://github.com/lukasliehr/Structured-Coordinate-Systems/blob/main/lake-manifest.json). The [source inventory](mathlib.json) is a list of search strings in that checkout. Its checker compares the commit and finds the strings. The Lake build checks signatures, typeclass synthesis and compatibility with the project definitions.

| Objects | Use from mathlib | Work in this blueprint |
| --- | --- | --- |
| Real Banach lattice | `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`, `Lattice`, `IsOrderedAddMonoid`, `PosSMulMono ℝ`, `HasSolidNorm` | `core:spaces`, `core:lattice`. Use the same additive structure in the norm and order. The order triangle inequality precedes norm estimates. |
| Maps and duals | Continuous linear maps, continuous linear equivalences, `StrongDual ℝ`, `WeakDual ℝ`, `WeakSpace ℝ`, `inclusionInDoubleDualLi` | `core:dual`, `core:band`. Define positivity by testing all positive inputs. For order suprema, quantify over nonempty bounded sets or directed monotone families. |
| Separation and representation | `Module.Dual.exists_extension_of_le_seminorm_real`, geometric separation, weak-star compact balls, `IsCompact.extremePoints_nonempty`, `closure_convexHull_extremePoints` | `core:unit`, `core:calculus`, `core:signs`. For the seminorm extension, prove continuity separately using the ambient norm bound. |
| Function and sequence spaces | Continuous maps, `lp`, `Memℓp`, `MeasureTheory.Lp`, finite sums, absolutely summable families, `Measure.infinitePi` | Verify each new solid norm and its compatibility with order. Take the closure of the specified dense model. For products reduce cylinder integrals to finite restrictions. |
| Measures and compactness | Real Riesz–Markov on compactly supported continuous functions, signed Radon–Nikodym for a sigma-finite reference measure, `IsCompactOperator` | `f8:represent` uses compact spaces. The Lean proof of `q8:reflexive` uses bidual truncations on the unit interval. Convert the compact-operator definition to compact closure of the image of the unit ball by scaling. |
| Bases and operators | `UnconditionalSchauderBasis`, the open mapping theorem, closed complements, Fredholm kernels and ranges | `q6:projections` derives continuity of coordinates. Conversely apply the continuous coordinate maps to any proposed expansion to prove uniqueness. `q3:products` and `q3:path` supply the index identities and stability used here. |
| Set theory | `Cardinal`, ordinal well-orders, countable unions, regularity of infinite successor cardinals | `q5:order`, `f8:closure`, `a3:stationary` through `a3:matrix`. No regularity of the continuum or of an arbitrary density character is assumed. |

**Orders and norms.** The function spaces have their own norms and order on the same carrier. [Dual lattice operations](../Lean_Code/Core/Dual.lean) are instances in the `BL` scope on `StrongDual ℝ X`, with the operator norm. A closed sublattice can be expressed by a closed range and an isometry commuting with modulus. The [A1 definitions](../Lean_Code/Approximation/Properties.lean) show this convention.

**Universes.** The ambient lattice, compact space, proposed predual and measure carrier have independent universe parameters where the assertion quantifies over all such objects. The [free construction](../Lean_Code/Free/Universal/Small.lean) bounds the size of the generated sublattice using sequences of finite terms. [F8](../Lean_Code/Free/Criterion.lean) proves necessity for arbitrary measure carriers. Sufficiency uses only carriers in the input universe, via the [explicit representation](../Lean_Code/Free/Represent.lean).

**Quantification.** The placement of an existential quantifier determines which conclusions share a witness.

- Q1 uses one family indexed by positive integers. Cost is a product of operator norms and all lower bounds quantify over both maps and the ambient AM-space.
- Q8 and Q3 use the very same $X$. Q6 uses $Z$ from the same trees and weights with a different local seminorm. The Q3 statement includes the Q8 conclusions.
- In R7 the space precedes the tolerance. The target lattice may depend on the tolerance. A contractive retraction is a pair of maps of norm at most one with composite the identity.
- In F1 the space precedes the exponent. Infinity is the top element of the extended nonnegative reals. In F8 the generating set in condition (3) precedes the choice of the operator. Its countable exceptional subset can depend on that operator.
- A1 chooses a probability space, lattice, compact test set and positive gap before quantifying over positive compact operators. A2 uses the same $X$ and approximation maps at the chosen exponent. The trace assertion includes existence of a nuclear expansion and equality to $-1$ for every such expansion.
- In A3 the isometry is onto a dual of a Banach **space**. The excluded equivalence to a lattice dual can be any continuous linear equivalence.
- RK quantifies over differences of positive continuous linear maps. The least and greatest bound tests range over **all** such differences. The interval supremum is taken in the target lattice itself.
- CM embeds the smaller endpoint as an ideal in the larger one. A pair of endpoint operators must agree on that image. One couple works for every integer $m$ and the obstruction applies to every realizing pair, with arbitrary signs.
- FX uses the canonical inclusion in the double dual. [Projection correspondence](../Lean_Code/FX/Projection.lean) translates retractions to idempotents with the same norm and range equal to the canonical copy. The possible predual has its own universe.
- AB uses the pointwise order on real continuous functions. `IsLUB` gives the supremum in this lattice. The statement includes the optimal constants for positive directed families, arbitrary directed families with a supremum and positive increasing sequences. A single norm realizes the constants and the formula for the greatest minorant.

## Library map

For a short proof route start with [Q7](../Lean_Code/Continuous/Main.lean). The finite sign estimate is used in the operator obstruction there and again in the proofs about function spaces and lattice preduals.

| Directory under `Lean_Code/` | Development boundary |
| --- | --- |
| `Core/` | Orders, retractions, bands, order units, homogeneous calculus and finite signs |
| `AM/` | Shared selection, Q1 parameters and profiles, Q5 systems and compact models |
| `Continuous/` | Q7 diagonal estimate, increments, truncations and common peaks |
| `Dyadic/` | Trees, support separation, common function models and duality, Q8 cuts, Q3 indices, Q6 averaging |
| `Free/` | Terms, free pairs, scalar evaluations, F1 blocks and F8 projection chains |
| `Attainment/` | R7 rotated tails, local obstruction, free left inverses |
| `Approximation/` | Binary groups, labels, cylinders, operator bounds, diagonals and trace |
| `Preduals/` | Finite grids, coloring, coordinate selection, dual atoms and compact hulls |
| `Supplements/` | Additional AM-space factorizations, bounds on projection norms and consequences for free lattices |
| `RK/` | Row norms, matrix tests, signed operator coordinates and the interval counterexample |
| `CM/` | Restriction estimates, row exchanges, fixed inputs, order dense enlargement and the complex couple |
| `FX/` | Borel lattice, finite comparisons, sharp projection constants, triangle and bounded product |
| `AB/` | Tree coverings, increasing approximation, optimality and the Fatou minorant |

## Updating the article

After changing a declaration, update its name and line numbers in [the article](../Results/results.tex). Run `make` to check both showcase links for each result and compile the PDF. Run `make report` to update the verification report after edits to the source.
