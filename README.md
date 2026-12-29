# Problems in Banach lattice theory

[**Lean statements**](Showcase.lean) · [**Lean proofs**](Showcase_WithProofs.lean) · [**Verification report**](Results/verification.md)

**Lean 4.33.0 has verified all sixteen main conclusions from [the first manuscript](paper.tex) and [Four problems in Banach lattice theory](four-solutions.tex).** The showcase uses real scalars. The library also includes the [complex Calderón couple](Lean_Code/CM/Complex.lean). All project declarations pass the axiom audit with only `propext`, `Classical.choice` and `Quot.sound` permitted.

The two showcase files follow [Structured Coordinate Systems](https://github.com/lukasliehr/Structured-Coordinate-Systems). Start with `BL.Statements` for the precise propositions and `BL.Showcase` for their proofs. The [library](Lean_Code.lean) brings together the constructions. For example, [Q3](Lean_Code/Dyadic/Hyperplanes.lean) proves both the disjoint-span and finite-codimension assertions for one space.

[Formalized results (PDF)](Results/results.pdf) · [LaTeX source](Results/results.tex) · [Mathematical proofs](Results/blueprint.pdf) · [Searchable index](Results/routes.html) · [Proof changes](blueprint/Review.md) · [Formalization guide](blueprint/Formalization.md)

## Four additional problems

The second manuscript has its own [proof companion](Results/four-blueprint.pdf), [two-page statement guide](Results/four-statements.pdf), [searchable index](Results/four-routes.html) and [guide to the Lean constructions](blueprint/four/README.md).

The new public declarations are [RK](Showcase.lean#L155), [CM](Showcase.lean#L188), [FX](Showcase.lean#L209) and [AB](Showcase.lean#L226). Lean checks each proposition against the [expanded blueprint statement](blueprint/four/Statements.md) and its construction target by definitional equality. The combined audit also checks the [fixed-input bound](Lean_Code/CM/General.lean), the [sharp projection constants](Lean_Code/FX/Projection.lean), the [triangle example](Lean_Code/FX/Short.lean) and the [one-step Fatou formula](Lean_Code/AB/Step.lean).

## Checking the formalization

With elan installed, run the following commands at the repository root. Lake reads [the pinned toolchain](lean-toolchain) and [the exact mathlib revision](lake-manifest.json).

```bash
lake exe cache get
make verify-complete
```

This checks both manuscript inventories, both dependency graphs and the finite estimates. It builds all Lean modules, asks Lean to check each proof against its public statement and reports the axioms of the sixteen public theorems, the corresponding main declarations and selected supporting lemmas. The [declaration audit](scripts/Audit.lean) also checks every imported project declaration, including auxiliary results outside the main proof routes.

- `lake build` builds the library and both showcases.
- `make four-interfaces` checks the four expanded statements, their proofs and the additional library references.
- `make lean` runs the Lean checks. `make report` regenerates the [verification report](Results/verification.md).
- `make replay` also rechecks the compiled project declarations with Lean's kernel using `leanchecker`. It replays each module in its imported environment and can take several minutes.

## Main results

The problem code links to the formal proposition. The proof column opens the corresponding Lean construction. The final two columns give the blueprint proof and the source of the question.

| Problem | Conclusion | Lean proof | Blueprint | Draft |
| --- | --- | --- | --- | --- |
| [Q1](Showcase.lean#L33) | The cost of factoring through AM-spaces is unbounded on the constructed family. | [`BL.Q1.main`](Lean_Code/AM/Complementation.lean#L39) | [Proof](blueprint/src/chapters/am.tex#L673) | [Source](paper.tex#L198) |
| [Q5](Showcase.lean#L41) | A complemented AM-space in a continuous function space need not be isomorphic to any $C(L)$. | [`BL.Q5.main`](Lean_Code/AM/Main.lean#L10) | [Proof](blueprint/src/chapters/am.tex#L1221) | [Source](paper.tex#L369) |
| [Q7](Showcase.lean#L52) | No Dedekind $\sigma$-complete Banach lattice contains a complemented copy of $C[0,1]$. | [`BL.Q7.main`](Lean_Code/Continuous/Main.lean#L23) | [Proof](blueprint/src/chapters/q7.tex#L124) | [Source](paper.tex#L451) |
| [Q8](Showcase.lean#L61) | A separable reflexive function lattice has no complemented infinite disjoint span. | [`BL.Q8.main`](Lean_Code/Dyadic/Main.lean#L81) | [Proof](blueprint/src/chapters/gowers.tex#L752) | [Source](paper.tex#L484) |
| [Q3](Showcase.lean#L69) | Every isomorphic lattice is atomless. The Q8 example has no closed subspace of finite positive codimension isomorphic to a Banach lattice. | [`BL.Q3.main`](Lean_Code/Dyadic/Hyperplanes.lean#L20) | [Proof](blueprint/src/chapters/gowers.tex#L1432) | [Source](paper.tex#L653) |
| [Q6](Showcase.lean#L78) | A complemented lattice in a space with a 1-unconditional basis can have no unconditional basis. | [`BL.Q6.main`](Lean_Code/Dyadic/Unconditional.lean#L32) | [Proof](blueprint/src/chapters/gowers.tex#L1819) | [Source](paper.tex#L864) |
| [R7](Showcase.lean#L90) | Arbitrarily small distortion need not yield an isometric contractively complemented copy. | [`BL.R7.main`](Lean_Code/Attainment/Main.lean#L24) | [Proof](blueprint/src/chapters/r7.tex#L149) | [Source](paper.tex#L1001) |
| [F1](Showcase.lean#L102) | One non-WCG space has WCG free lattices for all $1\le p\le\infty$. | [`BL.F1.main`](Lean_Code/Free/Main.lean#L36) | [Proof](blueprint/src/chapters/free.tex#L482) | [Source](paper.tex#L1151) |
| [F8](Showcase.lean#L111) | A countable support criterion characterizes WLD of the ordinary free lattice. | [`BL.F8.main`](Lean_Code/Free/Criterion.lean#L47) | [Proof](blueprint/src/chapters/free.tex#L1141) | [Source](paper.tex#L1336) |
| [A1](Showcase.lean#L120) | A uniformly convex lattice with MAP fails even positive compact approximation. | [`BL.A1.main`](Lean_Code/Approximation/Main.lean#L40) | [Proof](blueprint/src/chapters/approx.tex#L473) | [Source](paper.tex#L1416) |
| [A2](Showcase.lean#L130) | The same lattice admits a positive nuclear operator of trace $-1$. | [`BL.A2.main`](Lean_Code/Approximation/Main.lean#L55) | [Proof](blueprint/src/chapters/approx.tex#L527) | [Source](paper.tex#L1815) |
| [A3](Showcase.lean#L141) | A lattice isometric to a dual space need not be isomorphic to a lattice dual. | [`BL.A3.main`](Lean_Code/Preduals/Main.lean#L41) | [Proof](blueprint/src/chapters/predual.tex#L1267) | [Source](paper.tex#L1854) |
| [RK](Showcase.lean#L155) | The space of all regular operators is a vector lattice, yet the Riesz–Kantorovich formula fails. | [`BL.RK.main`](Lean_Code/RK/Main.lean#L16) | [Proof](blueprint/src/four/rk.tex#L1672) | [Source](four-solutions.tex#L125) |
| [CM](Showcase.lean#L188) | An order dense Calderón couple of AM-spaces admits no uniform bound, even for equal $K$-functionals. | [`BL.CM.main`](Lean_Code/CM/Main.lean#L16) | [Proof](blueprint/src/four/cm.tex#L1485) | [Source](four-solutions.tex#L913) |
| [FX](Showcase.lean#L209) | A Dedekind complete Levi lattice with a weak unit and a Fatou norm is uncomplemented in its bidual. | [`BL.FX.main`](Lean_Code/FX/Main.lean#L37) | [Proof](blueprint/src/four/fx.tex#L1283) | [Source](four-solutions.tex#L1597) |
| [AB](Showcase.lean#L226) | On $C[0,1]$ every optimal weak Fatou constant $\lambda>1$ occurs for a norm inequivalent to every Fatou norm. | [`BL.AB.main`](Lean_Code/AB/Main.lean#L28) | [Proof](blueprint/src/four/ab.tex#L993) | [Source](four-solutions.tex#L2125) |

## Using the blueprint

The six-page [results paper](Results/results.tex) is a standalone AMS article. Its sixteen blue links point to the statements in `Showcase.lean`. The [first statement guide](Showcase.tex) retains the problem codes and the main declaration names used in the mathematical blueprint.

Open [the local index](Results/routes.html) in a browser with the two PDFs beside it. Choose a problem to see its prerequisites in dependency order. Click a page number to open the corresponding part of the proof. Expand a row to distinguish statement dependencies from proof dependencies. GitHub displays the HTML source, so use a local checkout for this view.

The first [machine-readable plan](blueprint/plan.json) has 244 nodes, comprising 52 definitions and 192 results with proofs. The twelve main conclusions and six [supplementary results](Lean_Code/Supplements.lean) on Q1 and F1 have explicit verification markers. The graph records the mathematical argument. Individual nodes can correspond to several Lean lemmas or to a different proof of the same claim. See [the review](blueprint/Review.md) for proof changes.

```bash
python3 scripts/blueprint.py --target Q7
python3 scripts/blueprint.py --target r7:mass
python3 scripts/blueprint.py --target RK
python3 scripts/four_packet.py ab:step
```

The [review](blueprint/Review.md) records the changes to the draft arguments, the tests and the limits of the review. The [formalization guide](blueprint/Formalization.md) covers quantifiers, type choices, the mathlib revision and module boundaries.

## Rebuilding locally

The checked-in PDFs and indices can be read without any build tools. Use Python 3.10 or later, Make and pdfLaTeX with the standard AMS, recommended fonts and LaTeX extra packages to rebuild. Run these commands from the repository root.

```bash
make check
make pdf four-pdf
```

After a chapter edit, run `make plan` to refresh source ranges and dependency order, then `make` to check and rebuild. To verify the [library inventory](blueprint/mathlib.json) against an existing checkout of the pinned revision, run `make mathlib MATHLIB=/path/to/mathlib4`. This is a source check only.

### Interactive dependency graph

The web renderer uses the Lean Blueprint plasTeX plugin directly. It needs no Lake project. With a Python 3.12 environment and the dependencies below, the graph can be filtered by result. MathJax loads from a CDN. Serve over local HTTP so the browser can load Graphviz's WebAssembly module.

```bash
python3 -m venv .build/venv
.build/venv/bin/python -m pip install -r blueprint/requirements.txt
make web four-web PYTHON=.build/venv/bin/python
python3 -m http.server 8000 --bind 127.0.0.1 --directory blueprint/web
```

Open [the local blueprint](http://127.0.0.1:8000/) or [the Q7 dependency graph](http://127.0.0.1:8000/dep_graph_document.html?target=Q7). For the four new results, serve `.build/four/web` in the same way. Both web directories are generated and excluded from version control.
