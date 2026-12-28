import Lean_Code.AM.Blocks
import Lean_Code.AM.Cubes.Sum

/-! # Exact local cube containment for the Q1 examples -/

namespace BL.Q1

theorem localCubes {N : ℕ} (P : Patterns N) : LocalCubes (X P) :=
  perturb (approxCubes P)

theorem sum_localCubes {N : ℕ → ℕ} (P : ∀ n : ℕ, Patterns (N n)) :
    LocalCubes (C0 (fun n => X (P n))) :=
  C0.localCubes (fun n => X (P n)) (fun n => approxCubes (P n))

end BL.Q1
