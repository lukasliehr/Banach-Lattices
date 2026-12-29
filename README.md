# Problems in Banach lattice theory

[**Results (PDF)**](Results/results.pdf) · [**LaTeX source**](Results/results.tex) · [**Lean statements**](Showcase.lean) · [**Lean proofs**](Showcase_WithProofs.lean)

The [results article](Results/results.pdf) defines the terminology and states all sixteen main results. Each blue label gives the short Lean name and the line numbers of the statement and proof. For example, `rk` links to [`BL.Statements.rk`](Showcase.lean#L155) and [`BL.Showcase.rk`](Showcase_WithProofs.lean#L46).

## Main results

| No. | Statement | Conclusion | Proof | Construction |
| --- | --- | --- | --- | --- |
| 1.1 | [`q1`](Showcase.lean#L33) | The cost of factoring through AM-spaces is unbounded on the constructed family. | [Lean](Showcase_WithProofs.lean#L9) | [`BL.Q1.main`](Lean_Code/AM/Complementation.lean#L39) |
| 1.2 | [`q5`](Showcase.lean#L41) | A complemented AM-space in a continuous function space need not be isomorphic to any $C(L)$. | [Lean](Showcase_WithProofs.lean#L12) | [`BL.Q5.main`](Lean_Code/AM/Main.lean#L10) |
| 1.3 | [`q7`](Showcase.lean#L52) | No Dedekind $\sigma$-complete Banach lattice contains a complemented copy of $C[0,1]$. | [Lean](Showcase_WithProofs.lean#L15) | [`BL.Q7.main`](Lean_Code/Continuous/Main.lean#L23) |
| 1.4 | [`q8`](Showcase.lean#L61) | A separable reflexive function lattice has no complemented infinite disjoint span. | [Lean](Showcase_WithProofs.lean#L19) | [`BL.Q8.main`](Lean_Code/Dyadic/Main.lean#L81) |
| 1.5 | [`q3`](Showcase.lean#L69) | Every isomorphic lattice is atomless. The Q8 example has no closed subspace of finite positive codimension isomorphic to a Banach lattice. | [Lean](Showcase_WithProofs.lean#L22) | [`BL.Q3.main`](Lean_Code/Dyadic/Hyperplanes.lean#L20) |
| 1.6 | [`q6`](Showcase.lean#L78) | A complemented lattice in a space with a 1-unconditional basis can have no unconditional basis. | [Lean](Showcase_WithProofs.lean#L25) | [`BL.Q6.main`](Lean_Code/Dyadic/Unconditional.lean#L32) |
| 1.7 | [`r7`](Showcase.lean#L90) | Arbitrarily small distortion need not yield an isometric contractively complemented copy. | [Lean](Showcase_WithProofs.lean#L28) | [`BL.R7.main`](Lean_Code/Attainment/Main.lean#L24) |
| 1.8 | [`f1`](Showcase.lean#L102) | One non-WCG space has WCG free lattices for all $1\le p\le\infty$. | [Lean](Showcase_WithProofs.lean#L31) | [`BL.F1.main`](Lean_Code/Free/Main.lean#L36) |
| 1.9 | [`f8`](Showcase.lean#L111) | A countable support criterion characterizes WLD of the ordinary free lattice. | [Lean](Showcase_WithProofs.lean#L34) | [`BL.F8.main`](Lean_Code/Free/Criterion.lean#L47) |
| 1.10 | [`a1`](Showcase.lean#L120) | A uniformly convex lattice with MAP fails even positive compact approximation. | [Lean](Showcase_WithProofs.lean#L37) | [`BL.A1.main`](Lean_Code/Approximation/Main.lean#L40) |
| 1.11 | [`a2`](Showcase.lean#L130) | The same lattice admits a positive nuclear operator of trace $-1$. | [Lean](Showcase_WithProofs.lean#L40) | [`BL.A2.main`](Lean_Code/Approximation/Main.lean#L55) |
| 1.12 | [`a3`](Showcase.lean#L141) | A lattice isometric to a dual space need not be isomorphic to a lattice dual. | [Lean](Showcase_WithProofs.lean#L43) | [`BL.A3.main`](Lean_Code/Preduals/Main.lean#L41) |
| 1.13 | [`rk`](Showcase.lean#L155) | The space of all regular operators is a vector lattice, yet the Riesz–Kantorovich formula fails. | [Lean](Showcase_WithProofs.lean#L46) | [`BL.RK.main`](Lean_Code/RK/Main.lean#L16) |
| 1.14 | [`cm`](Showcase.lean#L188) | An order dense Calderón couple of AM-spaces admits no uniform bound, even for equal $K$-functionals. | [Lean](Showcase_WithProofs.lean#L49) | [`BL.CM.main`](Lean_Code/CM/Main.lean#L16) |
| 1.15 | [`fx`](Showcase.lean#L209) | A Dedekind complete Levi lattice with a weak unit and a Fatou norm is uncomplemented in its bidual. | [Lean](Showcase_WithProofs.lean#L52) | [`BL.FX.main`](Lean_Code/FX/Main.lean#L37) |
| 1.16 | [`ab`](Showcase.lean#L226) | On $C[0,1]$ every optimal weak Fatou constant $\lambda>1$ occurs for a norm inequivalent to every Fatou norm. | [Lean](Showcase_WithProofs.lean#L55) | [`BL.AB.main`](Lean_Code/AB/Main.lean#L28) |

## Verification

The [library](Lean_Code.lean) uses [Lean 4.33.0](lean-toolchain) and [pinned mathlib](lake-manifest.json). With elan installed, run the following commands at the repository root.

```bash
lake exe cache get
make verify-complete
```

This checks the article links, finite estimates, proof inventories, all sixteen theorem types and every project declaration. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [verification report](blueprint/verification.md) also lists the supplementary results.

- `make pdf` builds the article with pdfLaTeX. The source also compiles on its own.
- `make report` reruns the audit and updates the report.
- `make replay` replays the compiled project declarations in the Lean kernel.
- `make four-interfaces` compares the four expanded propositions with their public and internal types.

The [formalization guide](blueprint/Formalization.md), [proof review](blueprint/Review.md) and [guide to RK, CM, FX and AB](blueprint/four/README.md) explain the constructions.
