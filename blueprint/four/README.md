# Four problems in Banach lattice theory

[Results](../../Results/results.pdf) · [Lean targets](Statements.md) · [Audit](../verification.md) · [Dependency inventory](plan.json)

These are Theorems 1.13–1.16 of the [results article](../../Results/results.tex). The public statements expand the hypotheses, order predicates and operator quantifiers. Lean checks the formulas in [Statements.md](Statements.md) against both the public and internal propositions.

| Problem | Statement | Lean construction | Original design |
| --- | --- | --- | --- |
| RK | [`riesz_kantorovich_fails_in_regular_operator_lattice`](../../Showcase.lean#L155) | [`BL.RK.main`](../../Lean_Code/RK/Main.lean) | [Notes](RK.md) |
| CM | [`nonuniform_calderon_couple_of_AM_spaces`](../../Showcase.lean#L188) | [`BL.CM.main`](../../Lean_Code/CM/Main.lean) | [Notes](CM.md) |
| FX | [`levi_fatou_lattice_uncomplemented_in_its_bidual`](../../Showcase.lean#L209) | [`BL.FX.main`](../../Lean_Code/FX/Main.lean) | [Notes](FX.md) |
| AB | [`prescribed_weak_fatou_constant_without_fatou_renorming`](../../Showcase.lean#L226) | [`BL.AB.main`](../../Lean_Code/AB/Main.lean) | [Notes](AB.md) |

## Matching the statements

The table relates the mathematical assertions to the formal quantifiers. The [Lean check](../../scripts/four_interfaces.py) extracts the expanded formulas, compares them by `rfl` with the public and internal propositions and checks the proofs at both types.

| Requirement | Formal interpretation |
| --- | --- |
| RK, operator lattice | `Reg` consists of all differences of positive continuous linear maps. Every pair has a least upper bound and greatest lower bound in this order. The lattice inequality and the least-bound clauses are tested on every regular competitor. |
| RK, interval formula | With $B=P_0-P_1$, the operator supremum of $B$ and $-B$ is $P_0+P_1$. Its value at $x$ is strictly positive. In the codomain the set of values on the entire interval $\lvert y\rvert\le x$ has least upper bound zero. |
| CM, real interpolation | Since the inclusion is an ideal embedding, a decomposition of $x$ is determined by $u$ and $x-\iota u$. [The two infima coincide](../../Lean_Code/CM/Uniformity.lean#L15). The map on the large space restricts to the given map on the small space. The cost is the maximum of the two norms. The order of quantifiers fixes the couple before $m$ and the test pair before the realizing maps. |
| FX, positive contractions | Absence of every bounded left inverse of $J_E$ excludes positive contractive ones too. [Projection equivalence](../../Lean_Code/FX/Projection.lean#L70) identifies this with absence of an idempotent on the bidual with range $J_E(E)$. The Levi and Fatou assertions are both stated, in addition to the directed unit-ball property. |
| AB, weak Fatou constant | A nonempty directed subset can be indexed by itself, and the range of an increasing net is directed. For a positive increasing family bounded by $f$, the lattice norm values are bounded by $p(f)$. Testing all real upper bounds therefore gives the same inequality as testing their supremum. `IsLeast` expresses optimality. `IsGreatest` expresses the pointwise largest minorant. |

Three further results have their own Lean declarations.

| Source | Verification |
| --- | --- |
| The pair construction | [`BL.FX.short`](../../Lean_Code/FX/Short.lean#L90) requires every retraction to have norm at least $7/6$. Existence of a positive retraction is also proved, so this estimate is nonvacuous. |
| Integer projection constants | [`BL.FX.constants`](../../Lean_Code/FX/Constants.lean#L73) handles retractions for every positive integer. [`BL.FX.projectionConstants`](../../Lean_Code/FX/Projection.lean#L84) uses the least norm of idempotents with the specified range and a positive minimizer. |
| One step of approximation | [`BL.AB.step`](../../Lean_Code/AB/Step.lean#L27) takes the greatest lower bound of the possible supremum values. Its parameter `sequences` gives all directed families when false and only increasing sequences when true. |

## Lean constructions

**RK.** The [forest norm](../../Lean_Code/RK/Forest.lean) controls every coordinate and every sum of absolute values over an immediate child row. A [contractive shift](../../Lean_Code/RK/Lift.lean) reconstructs the tree from its increments. [Finite-field lines](../../Lean_Code/RK/Arrays/Lines.lean) and a [recursion](../../Lean_Code/RK/Schedule.lean) of length continuum provide the selected families. The [off-diagonal tests](../../Lean_Code/RK/Off.lean) and [diagonal tests](../../Lean_Code/RK/Lanes.lean) constrain the matrix of every positive operator. The [column series](../../Lean_Code/RK/PSums.lean) converges in norm. The [signed coordinates](../../Lean_Code/RK/Operators/Representation.lean) detect the order, so the [lattice operations](../../Lean_Code/RK/Operators/Lattice.lean) test every regular competitor. The [last step](../../Lean_Code/RK/Bridge.lean) also checks the actual least upper bound in the codomain on the specified interval.

**CM.** The [coordinate model](../../Lean_Code/CM/Model/Trace.lean) imposes trace conditions directly. The [control argument](../../Lean_Code/CM/Color/Control.lean) selects tests with disjoint supports using finite unions. The [countably additive part](../../Lean_Code/CM/Color/Cut.lean) comes from increasing covers. [Pairwise color agreement](../../Lean_Code/CM/Color/Balanced.lean) controls exceptional mass. The [base couple](../../Lean_Code/CM/Base/Space.lean) has all natural-number rows at every level and weights $((n+1)!)^2$. The [order dense enlargement](../../Lean_Code/CM/Dense.lean) preserves equality of the two $K$-functionals and the $m/100$ lower bound on every realizing pair of operators. [Uniformity](../../Lean_Code/CM/Uniformity.lean) translates this to the infimum and the explicit failure of a common bound. Separate proofs cover [fixed inputs for general couples and ideals](../../Lean_Code/CM/General.lean) and [complex scalars](../../Lean_Code/CM/Complex.lean).

**FX.** The [Borel lattice](../../Lean_Code/FX/Borel.lean) uses a countable Baire cube modulo meagre sets. A [hypergraph labelling argument](../../Lean_Code/FX/Grid.lean) selects the finite comparisons needed for the [lower estimate](../../Lean_Code/FX/Lower.lean). A [positive retraction](../../Lean_Code/FX/Constants.lean) realizes each integer minimum. [Projection correspondence](../../Lean_Code/FX/Projection.lean) gives exactly the same norms for idempotents with the canonical range. The [triangle example](../../Lean_Code/FX/Short.lean) separately proves the bound $7/6$ and vanishing of the order continuous dual. The final bounded product excludes complementation in any dual, with an independent universe for the possible predual.

**AB.** The [tree model](../../Lean_Code/AB/Tree.lean) allows arbitrary finite paths and caps the cost at the height of the interval. Deeper paths cannot improve a cover. The [lower estimate](../../Lean_Code/AB/Lower.lean) treats directed families, and the [upper estimate](../../Lean_Code/AB/Upper.lean) constructs increasing sequences. [The step formula](../../Lean_Code/AB/Step.lean) proves both infima and the optimal constant. Least upper bounds are taken in the continuous function lattice. The bump functions vanish outside their open intervals. The greatest minorant and the exclusion of equivalent norms already hold with sequential Fatou tests.

## Reproducing the checks

- `make verify-complete` builds and audits the whole Lean project.
- `make four-interfaces` checks target types, constructions, proofs and the [library names](interfaces.json).
- `make four-check` validates the dependency inventory and runs ten [finite tests](../../scripts/check_four_estimates.py).
- `make four-mathlib` checks the pinned revision and library source anchors.
- `python3 scripts/blueprint.py --target ab:step` prints the prerequisites of the one-step formula.

The design notes record the earlier plan and its proposed names. The links under [Lean constructions](#lean-constructions) lead to the implemented proofs. In a clone with full history, `python3 scripts/four_packet.py ab:step` also extracts the earlier mathematical argument directly from the archived revision without writing any TeX files.
