import Lean_Code.Core.Band.Defs

/-! # Countable forests for the operator lattice example

Rows are indexed from zero. Row `n` has the size of the paper's row `n+1`.
-/
namespace BL.RK

def P (r : ℕ) : ℕ := 2 ^ (4 ^ r)
abbrev K (n : ℕ) := Fin (P (n+1))
abbrev Bits := ℕ → Bool
abbrev Edge := Σ n : ℕ, K n
abbrev Vertex (C : Type) := C × List Edge
abbrev Src := Fin 3
abbrev Tgt := Fin 2

end BL.RK
