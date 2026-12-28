import Showcase_WithProofs

/-!
Run after compiling the project. Traverse all declarations in each project
module, including support results that the public theorems do not refer to.
Lean's axiom collector follows constants in types and proof terms.
-/

open Lean Elab Command

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Lean_Code).isPrefixOf mod || mod == `Showcase || mod == `Showcase_WithProofs then
      modules := modules + 1
      for name in data.constNames do
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {name} from {mod}"
        checked := checked + 1
  logInfo m!"Audited {checked} declarations across {modules} project modules."

