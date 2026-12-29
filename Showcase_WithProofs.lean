import Showcase
import Lean_Code

/-! # Main theorems with their proofs

The identifiers after `BL.Showcase.` match those in `BL.Statements`.
The original problem codes remain available as aliases at the end.
-/

namespace BL.Showcase

/-- Theorem 1.1 (Q1). The cost of factoring through AM-spaces grows at least as a constant
times √N. -/
theorem unbounded_AM_factorization_cost.{v} :
    Statements.unbounded_AM_factorization_cost.{v} := Q1.main

/-- Theorem 1.2 (Q5). An AM-space complemented in C(K) need not be isomorphic to any C(L). -/
theorem complemented_AM_space_not_isomorphic_to_any_CK.{w} :
    Statements.complemented_AM_space_not_isomorphic_to_any_CK.{w} := Q5.main

/-- Theorem 1.3 (Q7). No Dedekind σ-complete Banach lattice contains a complemented copy of
C[0,1]. -/
theorem C01_not_complemented_in_sigma_complete_lattices.{v} :
    Statements.C01_not_complemented_in_sigma_complete_lattices.{v} :=
  ⟨Q7.example_map.1, Q7.example_map.2, fun _ _ _ _ _ _ _ _ => Q7.main⟩

/-- Theorem 1.4 (Q8). A reflexive function lattice has no complemented span of a disjoint
sequence of nonzero vectors. -/
theorem reflexive_lattice_without_complemented_disjoint_spans :
    Statements.reflexive_lattice_without_complemented_disjoint_spans := Q8.main

/-- Theorem 1.5 (Q3). No proper closed subspace of finite codimension in this lattice is
isomorphic to a Banach lattice. -/
theorem lattice_with_no_hyperplane_isomorphic_to_a_lattice.{v} :
    Statements.lattice_with_no_hyperplane_isomorphic_to_a_lattice.{v} := Q3.main

/-- Theorem 1.6 (Q6). A complemented subspace of a space with a 1-unconditional basis can
lack any unconditional basis. -/
theorem complemented_subspace_without_unconditional_basis.{v} :
    Statements.complemented_subspace_without_unconditional_basis.{v} := Q6.main

/-- Theorem 1.7 (R7). The norms of left inverses of the canonical map into the free lattice
have unattained infimum one. -/
theorem free_lattice_left_inverse_infimum_not_attained.{v} :
    Statements.free_lattice_left_inverse_infimum_not_attained.{v} := R7.main

/-- Theorem 1.8 (F1). One non-WCG space has WCG free lattices for every exponent from one to
infinity. -/
theorem non_WCG_space_with_WCG_free_lattices :
    Statements.non_WCG_space_with_WCG_free_lattices := F1.main

/-- Theorem 1.9 (F8). The free lattice is WLD exactly when the space is WLD and all maps to
L¹ have separable range. -/
theorem free_lattice_WLD_iff_WLD_and_separable_L1_ranges.{u,v} :
    Statements.free_lattice_WLD_iff_WLD_and_separable_L1_ranges.{u,v} := F8.main

/-- Theorem 1.10 (A1). A uniformly convex lattice with metric approximation fails even
positive compact approximation. -/
theorem metric_approximation_without_positive_approximation :
    Statements.metric_approximation_without_positive_approximation := A1.main

/-- Corollary 1.11 (A2). The same lattice admits a positive nuclear operator of trace −1 in
every representation. -/
theorem positive_nuclear_operator_with_trace_neg_one :
    Statements.positive_nuclear_operator_with_trace_neg_one := A1.joint

/-- Theorem 1.12 (A3). A lattice isometric to a dual space need not be isomorphic to the
dual of any Banach lattice. -/
theorem dual_space_not_isomorphic_to_any_lattice_dual.{v} :
    Statements.dual_space_not_isomorphic_to_any_lattice_dual.{v} := A3.main

/-- Theorem 1.13 (RK). The Riesz–Kantorovich formula can fail even when all regular
operators form a vector lattice. -/
theorem riesz_kantorovich_fails_in_regular_operator_lattice :
    Statements.riesz_kantorovich_fails_in_regular_operator_lattice := RK.main

/-- Theorem 1.14 (CM). An order dense Calderón couple of AM-spaces has no uniform bound,
even for equal K-functionals. -/
theorem nonuniform_calderon_couple_of_AM_spaces :
    Statements.nonuniform_calderon_couple_of_AM_spaces := CM.main

/-- Theorem 1.15 (FX). A Dedekind complete Levi lattice with a Fatou norm is uncomplemented
in its bidual. -/
theorem levi_fatou_lattice_uncomplemented_in_its_bidual.{v} :
    Statements.levi_fatou_lattice_uncomplemented_in_its_bidual.{v} := FX.main.{v}

/-- Theorem 1.16 (AB). Every optimal weak Fatou constant above one occurs on C[0,1] without
an equivalent Fatou norm. -/
theorem prescribed_weak_fatou_constant_without_fatou_renorming :
    Statements.prescribed_weak_fatou_constant_without_fatou_renorming := AB.main

/- Compatibility with the original problem codes. -/
alias q1 := unbounded_AM_factorization_cost
alias q5 := complemented_AM_space_not_isomorphic_to_any_CK
alias q7 := C01_not_complemented_in_sigma_complete_lattices
alias q8 := reflexive_lattice_without_complemented_disjoint_spans
alias q3 := lattice_with_no_hyperplane_isomorphic_to_a_lattice
alias q6 := complemented_subspace_without_unconditional_basis
alias r7 := free_lattice_left_inverse_infimum_not_attained
alias f1 := non_WCG_space_with_WCG_free_lattices
alias f8 := free_lattice_WLD_iff_WLD_and_separable_L1_ranges
alias a1 := metric_approximation_without_positive_approximation
alias a2 := positive_nuclear_operator_with_trace_neg_one
alias a3 := dual_space_not_isomorphic_to_any_lattice_dual
alias rk := riesz_kantorovich_fails_in_regular_operator_lattice
alias cm := nonuniform_calderon_couple_of_AM_spaces
alias fx := levi_fatou_lattice_uncomplemented_in_its_bidual
alias ab := prescribed_weak_fatou_constant_without_fatou_renorming

end BL.Showcase
