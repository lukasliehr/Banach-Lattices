# Four problems in Banach lattice theory

[Statement guide](../../Results/four-statements.pdf) · [Proof companion](../../Results/four-blueprint.pdf) · [Searchable routes](../../Results/four-routes.html) · [Target types](Statements.md) · [Dependency plan](plan.json)

The four main results of [the second manuscript](../../four-solutions.tex) appear as Theorems 1.13–1.16 in [the combined article](../../Results/results.pdf). [The verification report](../../Results/verification.md) links each proposition and proof. The public statements expand the hypotheses, order predicates and operator quantifiers. Lean checks them against an independent copy of the mathematical types in [Statements.md](Statements.md).

## Reading order

The chapters are independent. Route size counts the main result and its transitive prerequisites. The last column also counts auxiliary and supplementary nodes.

| Problem | Manuscript | Public statement | Lean construction | Chapter | Design notes | Route | Total |
| --- | --- | --- | --- | --- | --- | ---: | ---: |
| RK | [Regular operators](../../four-solutions.tex#L125) | [`rk`](../../Showcase.lean#L155) | [`BL.RK.main`](../../Lean_Code/RK/Main.lean) | [Proof](../src/four/rk.tex) | [RK](RK.md) | 76 | 76 |
| CM | [Nonuniform couples](../../four-solutions.tex#L913) | [`cm`](../../Showcase.lean#L188) | [`BL.CM.main`](../../Lean_Code/CM/Main.lean) | [Proof](../src/four/cm.tex) | [CM](CM.md) | 70 | 76 |
| FX | [Bidual projections](../../four-solutions.tex#L1597) | [`fx`](../../Showcase.lean#L209) | [`BL.FX.main`](../../Lean_Code/FX/Main.lean) | [Proof](../src/four/fx.tex) | [FX](FX.md) | 52 | 61 |
| AB | [Weakly Fatou norms](../../four-solutions.tex#L2125) | [`ab`](../../Showcase.lean#L226) | [`BL.AB.main`](../../Lean_Code/AB/Main.lean) | [Proof](../src/four/ab.tex) | [AB](AB.md) | 53 | 53 |

## Matching the statements

The table relates the manuscript to the formal quantifiers. The [Lean check](../../scripts/four_interfaces.py) extracts the expanded formulas, compares them by `rfl` with the public and internal propositions and checks the proofs at both types.

| Manuscript requirement | Formal interpretation |
| --- | --- |
| [RK, operator lattice](../../four-solutions.tex#L125) | `Reg` consists of all differences of positive continuous linear maps. Every pair has a least upper bound and greatest lower bound in this order. The lattice inequality and the least-bound clauses are tested on every regular competitor. |
| [RK, interval formula](../../four-solutions.tex#L57) | With $B=P_0-P_1$, the operator supremum of $B$ and $-B$ is $P_0+P_1$. Its value at $x$ is strictly positive. In the codomain the set of values on the entire interval $\lvert y\rvert\le x$ has least upper bound zero. |
| [CM, real interpolation](../../four-solutions.tex#L67) | Since the inclusion is an ideal embedding, a decomposition of $x$ is determined by $u$ and $x-\iota u$. [The two infima coincide](../../Lean_Code/CM/Uniformity.lean#L15). The map on the large space restricts to the given map on the small space. The cost is the maximum of the two norms. The order of quantifiers fixes the couple before $m$ and the test pair before the realizing maps. |
| [FX, positive contractions](../../four-solutions.tex#L85) | Absence of every bounded left inverse of $J_E$ excludes positive contractive ones too. [Projection equivalence](../../Lean_Code/FX/Projection.lean#L70) identifies this with absence of an idempotent on the bidual with range $J_E(E)$. The Levi and Fatou assertions are both stated, in addition to the directed unit-ball property. |
| [AB, weak Fatou constant](../../four-solutions.tex#L2125) | A nonempty directed subset can be indexed by itself, and the range of an increasing net is directed. For a positive increasing family bounded by $f$, the lattice norm values are bounded by $p(f)$. Testing all real upper bounds therefore gives the same inequality as testing their supremum. `IsLeast` expresses optimality. `IsGreatest` expresses the pointwise largest minorant. |

Three further named results in the manuscript have their own Lean declarations.

| Source | Verification |
| --- | --- |
| [The pair construction](../../four-solutions.tex#L1734) | [`BL.FX.short`](../../Lean_Code/FX/Short.lean#L90) requires every retraction to have norm at least $7/6$. Existence of a positive retraction is also proved, so this estimate is nonvacuous. |
| [Integer projection constants](../../four-solutions.tex#L1976) | [`BL.FX.constants`](../../Lean_Code/FX/Constants.lean#L73) handles retractions for every positive integer. [`BL.FX.projectionConstants`](../../Lean_Code/FX/Projection.lean#L84) uses the least norm of idempotents with the specified range and a positive minimizer. |
| [One step of approximation](../../four-solutions.tex#L2234) | [`BL.AB.step`](../../Lean_Code/AB/Step.lean#L27) takes the greatest lower bound of the possible supremum values. Its parameter `sequences` gives all directed families when false and only increasing sequences when true. |

## Lean constructions

**RK.** The [forest norm](../../Lean_Code/RK/Forest.lean) controls every coordinate and every sum of absolute values over an immediate child row. A [contractive shift](../../Lean_Code/RK/Lift.lean) reconstructs the tree from its increments. [Finite-field lines](../../Lean_Code/RK/Arrays/Lines.lean) and a [recursion](../../Lean_Code/RK/Schedule.lean) of length continuum provide the selected families. The [off-diagonal tests](../../Lean_Code/RK/Off.lean) and [diagonal tests](../../Lean_Code/RK/Lanes.lean) constrain the matrix of every positive operator. The [column series](../../Lean_Code/RK/PSums.lean) converges in norm. The [signed coordinates](../../Lean_Code/RK/Operators/Representation.lean) detect the order, so the [lattice operations](../../Lean_Code/RK/Operators/Lattice.lean) test every regular competitor. The [last step](../../Lean_Code/RK/Bridge.lean) also checks the actual least upper bound in the codomain on the specified interval.

**CM.** The [coordinate model](../../Lean_Code/CM/Model/Trace.lean) imposes trace conditions directly. The [control argument](../../Lean_Code/CM/Color/Control.lean) selects tests with disjoint supports using finite unions. The [countably additive part](../../Lean_Code/CM/Color/Cut.lean) comes from increasing covers. [Pairwise color agreement](../../Lean_Code/CM/Color/Balanced.lean) controls exceptional mass. The [base couple](../../Lean_Code/CM/Base/Space.lean) has all natural-number rows at every level and weights $((n+1)!)^2$. The [order dense enlargement](../../Lean_Code/CM/Dense.lean) preserves equality of the two $K$-functionals and the $m/100$ lower bound on every realizing pair of operators. [Uniformity](../../Lean_Code/CM/Uniformity.lean) translates this to the infimum and the explicit failure of a common bound. Separate proofs cover [fixed inputs for general couples and ideals](../../Lean_Code/CM/General.lean) and [complex scalars](../../Lean_Code/CM/Complex.lean).

**FX.** The [Borel lattice](../../Lean_Code/FX/Borel.lean) uses a countable Baire cube modulo meagre sets. A [hypergraph labelling argument](../../Lean_Code/FX/Grid.lean) selects the finite comparisons needed for the [lower estimate](../../Lean_Code/FX/Lower.lean). A [positive retraction](../../Lean_Code/FX/Constants.lean) realizes each integer minimum. [Projection correspondence](../../Lean_Code/FX/Projection.lean) gives exactly the same norms for idempotents with the canonical range. The [triangle example](../../Lean_Code/FX/Short.lean) separately proves the bound $7/6$ and vanishing of the order continuous dual. The final bounded product excludes complementation in any dual, with an independent universe for the possible predual.

**AB.** The [tree model](../../Lean_Code/AB/Tree.lean) allows arbitrary finite paths and caps the cost at the height of the interval. Deeper paths cannot improve a cover. The [lower estimate](../../Lean_Code/AB/Lower.lean) treats directed families, and the [upper estimate](../../Lean_Code/AB/Upper.lean) constructs increasing sequences. [The step formula](../../Lean_Code/AB/Step.lean) proves both infima and the optimal constant. Least upper bounds are taken in the continuous function lattice. The bump functions vanish outside their open intervals. The greatest minorant and the exclusion of equivalent norms already hold with sequential Fatou tests.

## Getting one task

From the repository root, the following commands list the main route for RK and extract the task for one intermediate lemma in AB.

```bash
python3 scripts/blueprint.py --target RK
python3 scripts/four_packet.py ab:step > /tmp/ab-step.json
```

A packet contains the exact statement and proof in TeX, the preceding conventions, source line numbers, the chapter's expanded target type, its implementation notes and a dependency-ordered list of prerequisite statements. Each node separates the inputs for the statement from those for the proof. A problem code such as `FX` selects its main theorem. Use a label such as `cm:complex` for a separate result. The names identify mathematical tasks. A task may need several Lean declarations.

The design notes preserve the mathematical plan before implementation. Intermediate names and code sketches describe the plan. Follow the links above for the actual modules and their hypotheses.

## Reproducing the checks

Use the repository's [toolchain](../../lean-toolchain) and [mathlib pin](../../lake-manifest.json). The mathematical plan has 65 definitions and 201 results, with 995 direct dependency edges. Only the four main nodes carry verification markers. The other nodes describe the argument in the mathematical companion. The module audit also checks the independently named supporting results in the library.

| Command from the repository root | Scope |
| --- | --- |
| `make verify-complete` | Build and audit the whole project, including all sixteen public results. |
| `make four-check` | Compare the chapter sources with the plan. Check all 266 task packets and run ten exact finite tests using Python. |
| `make four-mathlib MATHLIB=.lake/packages/mathlib` | Compare the revision and the 333 literal source anchors in the four chapter inventories. |
| `make four-interfaces` | Build the existing project. Check the expanded types, construction targets and proofs, and resolve the [library names](interfaces.json). The local output is in `.build/four/interfaces.txt`. |
| `make four` | Run the structural and finite checks, then build both PDFs and the searchable index. |
| `make four-web PYTHON=.build/venv/bin/python` | Render the separate Lean Blueprint website with the [web dependencies](../requirements.txt) and compare the reduced graph with every dependency closure. |

The statement PDF links to the public propositions on GitHub. Keep both PDFs beside the HTML index in [Results](../../Results/). To view the interactive graph after the web build, serve `.build/four/web` over local HTTP as described in the [repository guide](../../README.md). After editing a chapter, refresh the plan with `make four-plan` and rerun the checks.

The [finite tests](../../scripts/check_four_estimates.py) check line intersections and score averages, the one-quarter coloring identity, the two finite formulas for the weighted $K$-functional, selector costs, the obstruction margin, color orthogonality, sign cancellation, face incidence, the triangle constant, and the interval and covering identities. They are regression tests for finite steps.
