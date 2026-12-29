# Lean verification

Lean v4.33.0 checked all 16 public theorems. The audit covered 10,677 declarations in 576 project modules. The pinned mathlib revision is [db584cd6d46c](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).

Each row links the results article to the exact proposition and its proof. The last column names the construction in the proof library.

| Problem | Statement | Proof | Construction |
| --- | --- | --- | --- |
| [Q1](../Results/results.tex#L78) | [BL.Statements.q1](../Showcase.lean#L33) | [BL.Showcase.q1](../Showcase_WithProofs.lean#L9) | BL.Q1.main |
| [Q5](../Results/results.tex#L93) | [BL.Statements.q5](../Showcase.lean#L41) | [BL.Showcase.q5](../Showcase_WithProofs.lean#L12) | BL.Q5.main |
| [Q7](../Results/results.tex#L105) | [BL.Statements.q7](../Showcase.lean#L52) | [BL.Showcase.q7](../Showcase_WithProofs.lean#L15) | BL.Q7.main |
| [Q8](../Results/results.tex#L131) | [BL.Statements.q8](../Showcase.lean#L61) | [BL.Showcase.q8](../Showcase_WithProofs.lean#L19) | BL.Q8.main |
| [Q3](../Results/results.tex#L138) | [BL.Statements.q3](../Showcase.lean#L69) | [BL.Showcase.q3](../Showcase_WithProofs.lean#L22) | BL.Q3.main |
| [Q6](../Results/results.tex#L154) | [BL.Statements.q6](../Showcase.lean#L78) | [BL.Showcase.q6](../Showcase_WithProofs.lean#L25) | BL.Q6.main |
| [R7](../Results/results.tex#L189) | [BL.Statements.r7](../Showcase.lean#L90) | [BL.Showcase.r7](../Showcase_WithProofs.lean#L28) | BL.R7.main |
| [F1](../Results/results.tex#L216) | [BL.Statements.f1](../Showcase.lean#L102) | [BL.Showcase.f1](../Showcase_WithProofs.lean#L31) | BL.F1.main |
| [F8](../Results/results.tex#L230) | [BL.Statements.f8](../Showcase.lean#L111) | [BL.Showcase.f8](../Showcase_WithProofs.lean#L34) | BL.F8.main |
| [A1](../Results/results.tex#L271) | [BL.Statements.a1](../Showcase.lean#L120) | [BL.Showcase.a1](../Showcase_WithProofs.lean#L37) | BL.A1.main |
| [A2](../Results/results.tex#L299) | [BL.Statements.a2](../Showcase.lean#L130) | [BL.Showcase.a2](../Showcase_WithProofs.lean#L40) | BL.A2.main |
| [A3](../Results/results.tex#L315) | [BL.Statements.a3](../Showcase.lean#L141) | [BL.Showcase.a3](../Showcase_WithProofs.lean#L43) | BL.A3.main |
| [RK](../Results/results.tex#L336) | [BL.Statements.rk](../Showcase.lean#L155) | [BL.Showcase.rk](../Showcase_WithProofs.lean#L46) | BL.RK.main |
| [CM](../Results/results.tex#L373) | [BL.Statements.cm](../Showcase.lean#L188) | [BL.Showcase.cm](../Showcase_WithProofs.lean#L49) | BL.CM.main |
| [FX](../Results/results.tex#L402) | [BL.Statements.fx](../Showcase.lean#L209) | [BL.Showcase.fx](../Showcase_WithProofs.lean#L52) | BL.FX.main |
| [AB](../Results/results.tex#L447) | [BL.Statements.ab](../Showcase.lean#L226) | [BL.Showcase.ab](../Showcase_WithProofs.lean#L55) | BL.AB.main |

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
