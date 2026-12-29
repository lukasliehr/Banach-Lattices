# Lean verification

Lean v4.33.0 checked all 16 public theorems. The audit covered 10,709 declarations in 576 project modules. The pinned mathlib revision is [db584cd6d46c](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).

Each row links the results article to the exact proposition and its proof. The last column names the construction in the proof library.

| Problem | Statement | Proof | Construction |
| --- | --- | --- | --- |
| [Q1](../Results/results.tex#L82) | [BL.Statements.unbounded_AM_factorization_cost](../Showcase.lean#L33) | [BL.Showcase.unbounded_AM_factorization_cost](../Showcase_WithProofs.lean#L14) | BL.Q1.main |
| [Q5](../Results/results.tex#L97) | [BL.Statements.complemented_AM_space_not_isomorphic_to_any_CK](../Showcase.lean#L41) | [BL.Showcase.complemented_AM_space_not_isomorphic_to_any_CK](../Showcase_WithProofs.lean#L18) | BL.Q5.main |
| [Q7](../Results/results.tex#L109) | [BL.Statements.C01_not_complemented_in_sigma_complete_lattices](../Showcase.lean#L52) | [BL.Showcase.C01_not_complemented_in_sigma_complete_lattices](../Showcase_WithProofs.lean#L23) | BL.Q7.main |
| [Q8](../Results/results.tex#L135) | [BL.Statements.reflexive_lattice_without_complemented_disjoint_spans](../Showcase.lean#L61) | [BL.Showcase.reflexive_lattice_without_complemented_disjoint_spans](../Showcase_WithProofs.lean#L29) | BL.Q8.main |
| [Q3](../Results/results.tex#L142) | [BL.Statements.lattice_with_no_hyperplane_isomorphic_to_a_lattice](../Showcase.lean#L69) | [BL.Showcase.lattice_with_no_hyperplane_isomorphic_to_a_lattice](../Showcase_WithProofs.lean#L34) | BL.Q3.main |
| [Q6](../Results/results.tex#L158) | [BL.Statements.complemented_subspace_without_unconditional_basis](../Showcase.lean#L78) | [BL.Showcase.complemented_subspace_without_unconditional_basis](../Showcase_WithProofs.lean#L39) | BL.Q6.main |
| [R7](../Results/results.tex#L193) | [BL.Statements.free_lattice_left_inverse_infimum_not_attained](../Showcase.lean#L90) | [BL.Showcase.free_lattice_left_inverse_infimum_not_attained](../Showcase_WithProofs.lean#L44) | BL.R7.main |
| [F1](../Results/results.tex#L220) | [BL.Statements.non_WCG_space_with_WCG_free_lattices](../Showcase.lean#L102) | [BL.Showcase.non_WCG_space_with_WCG_free_lattices](../Showcase_WithProofs.lean#L49) | BL.F1.main |
| [F8](../Results/results.tex#L234) | [BL.Statements.free_lattice_WLD_iff_WLD_and_separable_L1_ranges](../Showcase.lean#L111) | [BL.Showcase.free_lattice_WLD_iff_WLD_and_separable_L1_ranges](../Showcase_WithProofs.lean#L54) | BL.F8.main |
| [A1](../Results/results.tex#L275) | [BL.Statements.metric_approximation_without_positive_approximation](../Showcase.lean#L120) | [BL.Showcase.metric_approximation_without_positive_approximation](../Showcase_WithProofs.lean#L59) | BL.A1.main |
| [A2](../Results/results.tex#L303) | [BL.Statements.positive_nuclear_operator_with_trace_neg_one](../Showcase.lean#L130) | [BL.Showcase.positive_nuclear_operator_with_trace_neg_one](../Showcase_WithProofs.lean#L64) | BL.A2.main |
| [A3](../Results/results.tex#L319) | [BL.Statements.dual_space_not_isomorphic_to_any_lattice_dual](../Showcase.lean#L141) | [BL.Showcase.dual_space_not_isomorphic_to_any_lattice_dual](../Showcase_WithProofs.lean#L69) | BL.A3.main |
| [RK](../Results/results.tex#L340) | [BL.Statements.riesz_kantorovich_fails_in_regular_operator_lattice](../Showcase.lean#L155) | [BL.Showcase.riesz_kantorovich_fails_in_regular_operator_lattice](../Showcase_WithProofs.lean#L74) | BL.RK.main |
| [CM](../Results/results.tex#L377) | [BL.Statements.nonuniform_calderon_couple_of_AM_spaces](../Showcase.lean#L188) | [BL.Showcase.nonuniform_calderon_couple_of_AM_spaces](../Showcase_WithProofs.lean#L79) | BL.CM.main |
| [FX](../Results/results.tex#L406) | [BL.Statements.levi_fatou_lattice_uncomplemented_in_its_bidual](../Showcase.lean#L209) | [BL.Showcase.levi_fatou_lattice_uncomplemented_in_its_bidual](../Showcase_WithProofs.lean#L84) | BL.FX.main |
| [AB](../Results/results.tex#L451) | [BL.Statements.prescribed_weak_fatou_constant_without_fatou_renorming](../Showcase.lean#L226) | [BL.Showcase.prescribed_weak_fatou_constant_without_fatou_renorming](../Showcase_WithProofs.lean#L89) | BL.AB.main |

## Supplementary results

- [BL.F1.hilbertIntegralImage](../Lean_Code/Supplements/Comparison/Hilbert.lean#L48)
- [BL.Q1.orderBounded](../Lean_Code/Supplements/OrderBounded.lean#L178)
- [BL.Q1.upper](../Lean_Code/Supplements/Upper.lean#L84)
- [BL.Q1.almost](../Lean_Code/Supplements/Almost.lean#L29)
- [BL.F1.noComplementation](../Lean_Code/Supplements/Generators.lean#L38)
- [BL.F1.lwcgNotWCG](../Lean_Code/Supplements/Comparison.lean#L61)
- [BL.CM.nonuniform](../Lean_Code/CM/Uniformity.lean#L32)
- [BL.CM.complex](../Lean_Code/CM/Complex.lean#L100)
- [BL.CM.idealSum](../Lean_Code/CM/General.lean#L94)
- [BL.CM.fixedInput](../Lean_Code/CM/Fixed.lean#L31)
- [BL.CM.fixedInputGeneral](../Lean_Code/CM/General/Fixed.lean#L176)
- [BL.CM.fixedInputIdeals](../Lean_Code/CM/General.lean#L120)
- [BL.FX.constants](../Lean_Code/FX/Constants.lean#L73)
- [BL.FX.projectionConstants](../Lean_Code/FX/Projection.lean#L84)
- [BL.FX.short](../Lean_Code/FX/Short.lean#L90)
- [BL.FX.order_continuous_dual_zero](../Lean_Code/FX/Short.lean#L127)
- [BL.AB.step](../Lean_Code/AB/Step.lean#L27)

## Axioms

Every public theorem uses only `Classical.choice`, `Quot.sound`, `propext`. The [declaration audit](../scripts/Audit.lean) rejects any other axiom, including the placeholder axiom, anywhere in the project modules.

Run **make verify-complete** at the repository root to reproduce the checks. Run **make report** to refresh this file. For a separate replay of compiled proofs by the Lean kernel, run **make replay**.

Lean checks the four additional [expanded propositions](../blueprint/four/Statements.md) against the public statements and the internal construction targets by definitional equality. [The second guide](../blueprint/four/README.md) and [the review](../blueprint/Review.md) record alternate constructions and proofs. The graphs record the original mathematical dependencies.
