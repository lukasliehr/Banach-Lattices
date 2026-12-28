import Mathlib

/-! # The finite blocks in the AM-space obstruction -/

noncomputable section

namespace BL.Q1

abbrev I (N : ℕ) := Option (Fin N × Fin 2)
abbrev V (N : ℕ) := I N → ℝ
abbrev Plane := Fin 2 → ℝ

def β (N : ℕ) : ℝ := (Real.sqrt N)⁻¹

def u : Fin 3 → Plane := ![![1,0], ![1 / Real.sqrt 2, 1 / Real.sqrt 2], ![0,1]]
def v : Fin 3 → Plane := ![![0,1], ![-(1 / Real.sqrt 2), 1 / Real.sqrt 2], ![-1,0]]

/-- One distinguished coordinate and a single active pair, in three frames. -/
def A {N : ℕ} (s : Fin 3) (k : Fin N) : Plane →ₗ[ℝ] V N where
  toFun t i := match i with
    | none => β N * (t ⬝ᵥ u s)
    | some (l,j) => if l = k then (if j = 0 then t ⬝ᵥ u s else t ⬝ᵥ v s) else 0
  map_add' x y := by
    funext i
    rcases i with _ | ⟨l,j⟩
    · simp [add_dotProduct, mul_add]
    · by_cases hk : l = k <;> by_cases hj : j = 0 <;> simp [hk, hj, add_dotProduct]
  map_smul' c t := by
    funext i
    rcases i with _ | ⟨l,j⟩
    · simp [smul_dotProduct, mul_left_comm]
    · by_cases hk : l = k <;> by_cases hj : j = 0 <;> simp [hk, hj, smul_dotProduct]

variable {N : ℕ} (s : Fin 3) (k : Fin N) (t : Plane)

@[simp] theorem A_none : A s k t none = β N * (t ⬝ᵥ u s) := rfl
@[simp] theorem A_zero : A s k t (some (k, 0)) = t ⬝ᵥ u s := by simp [A]
@[simp] theorem A_one : A s k t (some (k, 1)) = t ⬝ᵥ v s := by simp [A]
theorem A_other {l : Fin N} (j : Fin 2) (h : l ≠ k) : A s k t (some (l, j)) = 0 := by
  simp [A, h]

theorem beta_pos (h : 0 < N) : 0 < β N := by unfold β; positivity

theorem beta_le_one (h : 0 < N) : β N ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  exact Real.one_le_sqrt.mpr (by exact_mod_cast h)

end BL.Q1
