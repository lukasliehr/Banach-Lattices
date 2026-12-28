import Lean_Code.Approximation.Growth.Model
import Lean_Code.Approximation.Product.Masses

/-! # The concrete weighted example at each exponent above two -/

namespace BL.A1
noncomputable section

def model (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n) : Weighted μ RectIndex :=
  modelOf p hp C (measureReal_B_le C)

@[simp] theorem model_p (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n) :
    (model p hp C).p = p := rfl

@[simp] theorem model_B (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n) (n : ℕ) (j : Rect n) :
    (model p hp C).B ⟨n,j⟩ = B C n j := rfl

@[simp] theorem model_w (p : ℝ) (hp : 2 < p) (C : ∀ n, Codes n) (n : ℕ) (j : Rect n) :
    (model p hp C).w ⟨n,j⟩ = Real.sqrt (d (n+1)) := rfl

end
end BL.A1
