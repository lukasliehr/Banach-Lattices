# Problems in Banach lattice theory

[**Results (PDF)**](Results/results.pdf) · [**LaTeX source**](Results/results.tex) · [**Lean statements**](Showcase.lean) · [**Lean proofs**](Showcase_WithProofs.lean)

The [results article](Results/results.pdf) states all sixteen results. Each has the same descriptive name in `BL.Statements` and `BL.Showcase`. For example, [`BL.Statements.nonuniform_calderon_couple_of_AM_spaces`](Showcase.lean#L188) gives the proposition and [`BL.Showcase.nonuniform_calderon_couple_of_AM_spaces`](Showcase_WithProofs.lean#L79) proves it. The original codes remain available as aliases.

## Main results

In the identifiers, `C01` stands for $C[0,1]$ and `CK` for $C(K)$.

| No. | Problem | Statement and conclusion | Proof | Construction |
| --- | --- | --- | --- | --- |
| 1.1 | Q1 | [`unbounded_AM_factorization_cost`](Showcase.lean#L33)<br>The cost of factoring through AM-spaces is unbounded on the constructed family. | [Lean](Showcase_WithProofs.lean#L14) | [`BL.Q1.main`](Lean_Code/AM/Complementation.lean#L39) |
| 1.2 | Q5 | [`complemented_AM_space_not_isomorphic_to_any_CK`](Showcase.lean#L41)<br>A complemented AM-space in a continuous function space need not be isomorphic to any $C(L)$. | [Lean](Showcase_WithProofs.lean#L18) | [`BL.Q5.main`](Lean_Code/AM/Main.lean#L10) |
| 1.3 | Q7 | [`C01_not_complemented_in_sigma_complete_lattices`](Showcase.lean#L52)<br>No Dedekind $\sigma$-complete Banach lattice contains a complemented copy of $C[0,1]$. | [Lean](Showcase_WithProofs.lean#L23) | [`BL.Q7.main`](Lean_Code/Continuous/Main.lean#L23) |
| 1.4 | Q8 | [`reflexive_lattice_without_complemented_disjoint_spans`](Showcase.lean#L61)<br>A separable reflexive function lattice has no complemented infinite disjoint span. | [Lean](Showcase_WithProofs.lean#L29) | [`BL.Q8.main`](Lean_Code/Dyadic/Main.lean#L81) |
| 1.5 | Q3 | [`lattice_with_no_hyperplane_isomorphic_to_a_lattice`](Showcase.lean#L69)<br>Every isomorphic lattice is atomless. The Q8 example has no closed subspace of finite positive codimension isomorphic to a Banach lattice. | [Lean](Showcase_WithProofs.lean#L34) | [`BL.Q3.main`](Lean_Code/Dyadic/Hyperplanes.lean#L20) |
| 1.6 | Q6 | [`complemented_subspace_without_unconditional_basis`](Showcase.lean#L78)<br>A complemented lattice in a space with a 1-unconditional basis can have no unconditional basis. | [Lean](Showcase_WithProofs.lean#L39) | [`BL.Q6.main`](Lean_Code/Dyadic/Unconditional.lean#L32) |
| 1.7 | R7 | [`free_lattice_left_inverse_infimum_not_attained`](Showcase.lean#L90)<br>Arbitrarily small distortion need not yield an isometric contractively complemented copy. | [Lean](Showcase_WithProofs.lean#L44) | [`BL.R7.main`](Lean_Code/Attainment/Main.lean#L24) |
| 1.8 | F1 | [`non_WCG_space_with_WCG_free_lattices`](Showcase.lean#L102)<br>One non-WCG space has WCG free lattices for all $1\le p\le\infty$. | [Lean](Showcase_WithProofs.lean#L49) | [`BL.F1.main`](Lean_Code/Free/Main.lean#L36) |
| 1.9 | F8 | [`free_lattice_WLD_iff_WLD_and_separable_L1_ranges`](Showcase.lean#L111)<br>A countable support criterion characterizes WLD of the ordinary free lattice. | [Lean](Showcase_WithProofs.lean#L54) | [`BL.F8.main`](Lean_Code/Free/Criterion.lean#L47) |
| 1.10 | A1 | [`metric_approximation_without_positive_approximation`](Showcase.lean#L120)<br>A uniformly convex lattice with MAP fails even positive compact approximation. | [Lean](Showcase_WithProofs.lean#L59) | [`BL.A1.main`](Lean_Code/Approximation/Main.lean#L40) |
| 1.11 | A2 | [`positive_nuclear_operator_with_trace_neg_one`](Showcase.lean#L130)<br>The same lattice admits a positive nuclear operator of trace $-1$. | [Lean](Showcase_WithProofs.lean#L64) | [`BL.A2.main`](Lean_Code/Approximation/Main.lean#L55) |
| 1.12 | A3 | [`dual_space_not_isomorphic_to_any_lattice_dual`](Showcase.lean#L141)<br>A lattice isometric to a dual space need not be isomorphic to a lattice dual. | [Lean](Showcase_WithProofs.lean#L69) | [`BL.A3.main`](Lean_Code/Preduals/Main.lean#L41) |
| 1.13 | RK | [`riesz_kantorovich_fails_in_regular_operator_lattice`](Showcase.lean#L155)<br>The space of all regular operators is a vector lattice, yet the Riesz–Kantorovich formula fails. | [Lean](Showcase_WithProofs.lean#L74) | [`BL.RK.main`](Lean_Code/RK/Main.lean#L16) |
| 1.14 | CM | [`nonuniform_calderon_couple_of_AM_spaces`](Showcase.lean#L188)<br>An order dense Calderón couple of AM-spaces admits no uniform bound, even for equal $K$-functionals. | [Lean](Showcase_WithProofs.lean#L79) | [`BL.CM.main`](Lean_Code/CM/Main.lean#L16) |
| 1.15 | FX | [`levi_fatou_lattice_uncomplemented_in_its_bidual`](Showcase.lean#L209)<br>A Dedekind complete Levi lattice with a weak unit and a Fatou norm is uncomplemented in its bidual. | [Lean](Showcase_WithProofs.lean#L84) | [`BL.FX.main`](Lean_Code/FX/Main.lean#L37) |
| 1.16 | AB | [`prescribed_weak_fatou_constant_without_fatou_renorming`](Showcase.lean#L226)<br>On $C[0,1]$ every optimal weak Fatou constant $\lambda>1$ occurs for a norm inequivalent to every Fatou norm. | [Lean](Showcase_WithProofs.lean#L89) | [`BL.AB.main`](Lean_Code/AB/Main.lean#L28) |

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
