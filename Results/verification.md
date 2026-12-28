# Lean verification

Lean v4.33.0 checked all 12 public theorems. The audit covered 7,174 declarations in 445 project modules. The pinned mathlib revision is [db584cd6d46c](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).

Each row links the manuscript to the exact proposition and the theorem proving it. The last column names the construction in the proof library.

| Problem | Statement | Proof | Construction |
| --- | --- | --- | --- |
| [Q1](../paper.tex#L198) | [BL.Statements.q1](../Showcase.lean#L32) | [BL.Showcase.q1](../Showcase_WithProofs.lean#L9) | BL.Q1.main |
| [Q5](../paper.tex#L369) | [BL.Statements.q5](../Showcase.lean#L40) | [BL.Showcase.q5](../Showcase_WithProofs.lean#L12) | BL.Q5.main |
| [Q7](../paper.tex#L451) | [BL.Statements.q7](../Showcase.lean#L51) | [BL.Showcase.q7](../Showcase_WithProofs.lean#L15) | BL.Q7.main |
| [Q8](../paper.tex#L484) | [BL.Statements.q8](../Showcase.lean#L60) | [BL.Showcase.q8](../Showcase_WithProofs.lean#L19) | BL.Q8.main |
| [Q3](../paper.tex#L653) | [BL.Statements.q3](../Showcase.lean#L68) | [BL.Showcase.q3](../Showcase_WithProofs.lean#L22) | BL.Q3.main |
| [Q6](../paper.tex#L864) | [BL.Statements.q6](../Showcase.lean#L77) | [BL.Showcase.q6](../Showcase_WithProofs.lean#L25) | BL.Q6.main |
| [R7](../paper.tex#L1001) | [BL.Statements.r7](../Showcase.lean#L89) | [BL.Showcase.r7](../Showcase_WithProofs.lean#L28) | BL.R7.main |
| [F1](../paper.tex#L1151) | [BL.Statements.f1](../Showcase.lean#L101) | [BL.Showcase.f1](../Showcase_WithProofs.lean#L31) | BL.F1.main |
| [F8](../paper.tex#L1336) | [BL.Statements.f8](../Showcase.lean#L110) | [BL.Showcase.f8](../Showcase_WithProofs.lean#L34) | BL.F8.main |
| [A1](../paper.tex#L1416) | [BL.Statements.a1](../Showcase.lean#L119) | [BL.Showcase.a1](../Showcase_WithProofs.lean#L37) | BL.A1.main |
| [A2](../paper.tex#L1815) | [BL.Statements.a2](../Showcase.lean#L129) | [BL.Showcase.a2](../Showcase_WithProofs.lean#L40) | BL.A2.main |
| [A3](../paper.tex#L1854) | [BL.Statements.a3](../Showcase.lean#L140) | [BL.Showcase.a3](../Showcase_WithProofs.lean#L43) | BL.A3.main |

## Supplementary results

- [BL.F1.hilbertIntegralImage](../Lean_Code/Supplements/Comparison/Hilbert.lean#L48)
- [BL.Q1.orderBounded](../Lean_Code/Supplements/OrderBounded.lean#L178)
- [BL.Q1.upper](../Lean_Code/Supplements/Upper.lean#L84)
- [BL.Q1.almost](../Lean_Code/Supplements/Almost.lean#L29)
- [BL.F1.noComplementation](../Lean_Code/Supplements/Generators.lean#L38)
- [BL.F1.lwcgNotWCG](../Lean_Code/Supplements/Comparison.lean#L61)

## Axioms

Every public theorem uses only `Classical.choice`, `Quot.sound`, `propext`. The [declaration audit](../scripts/Audit.lean) rejects any other axiom, including the placeholder axiom, anywhere in the project modules.

Run **make verify-complete** at the repository root to reproduce the checks. Run **make report** to refresh this file. For a separate replay of compiled proofs by the Lean kernel, run **make replay**.

The theorem inventory refers to the twelve main conclusions. [The review](../blueprint/Review.md) records alternate constructions and proofs. The mathematical dependency graph has its own granularity.
