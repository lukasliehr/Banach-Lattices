import Showcase
import Lean_Code

/-! # Main theorems with their proofs -/

namespace BL.Showcase

/-- Q1. The construction and the sum. -/
theorem q1.{v} : Statements.q1.{v} := Q1.main

/-- Q5. A complemented AM-space with no C(K) representation. -/
theorem q5.{w} : Statements.q5.{w} := Q5.main

/-- Q7. See also `Q7.functionIdeal` and `Q7.sequenceIdeal`. -/
theorem q7.{v} : Statements.q7.{v} :=
  ⟨Q7.example_map.1, Q7.example_map.2, fun _ _ _ _ _ _ _ _ => Q7.main⟩

/-- Q8. The first dyadic lattice, with concentration tests. -/
theorem q8 : Statements.q8 := Q8.main

/-- Q3, with Q8 for the same witness. -/
theorem q3.{v} : Statements.q3.{v} := Q3.main

/-- Q6. The second dyadic lattice, with increasing local exponents. -/
theorem q6.{v} : Statements.q6.{v} := Q6.main

/-- R7. Both assertions use the same periodic frame space. -/
theorem r7.{v} : Statements.r7.{v} := R7.main

/-- F1. The universal properties are `F1.free` and `F1.freeP`. -/
theorem f1 : Statements.f1 := F1.main

/-- F8. See `F8.represent` for the arbitrary-measure realization. -/
theorem f8.{u,v} : Statements.f8.{u,v} := F8.main

/-- A1. The finite-rank sequence comes from the binary Fourier multipliers. -/
theorem a1 : Statements.a1 := A1.main

/-- A2. The operator is constructed on the same closed sublattice as in A1. -/
theorem a2 : Statements.a2 := A1.joint

/-- A3. A dual space without a lattice predual up to isomorphism. -/
theorem a3.{v} : Statements.a3.{v} := A3.main

/-- RK. The supremum is taken among all regular operators. -/
theorem rk : Statements.rk := RK.main

/-- CM. The obstruction applies to arbitrary bounded couple operators. -/
theorem cm : Statements.cm := CM.main

/-- FX. The canonical image and complementation in any dual. -/
theorem fx.{v} : Statements.fx.{v} := FX.main.{v}

/-- AB. Optimal constants and the greatest Fatou minorant on C[0,1]. -/
theorem ab : Statements.ab := AB.main

end BL.Showcase
