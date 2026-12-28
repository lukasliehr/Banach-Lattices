import Lean_Code.Free.Tree.Blocks

/-! # Evaluation of cuts and the coordinate estimates for the tree space -/

namespace BL.F1.Tree
open Finset Classical
open scoped ENNReal
noncomputable section

private def cutOperator (c : Cut) : E →L[ℝ] ℝ :=
  (2 ^ c.k : ℝ)⁻¹ • ∑ γ ∈ c.s, c.e γ • (d c.k).comp (coord γ)

private theorem cutOperator_apply (c : Cut) (x : E) :
    cutOperator c x = (2 ^ c.k : ℝ)⁻¹ * ∑ γ ∈ c.s, c.e γ * d c.k (coord γ x) := by
  simp [cutOperator]

private theorem cutOperator_J (c : Cut) (γ : Branch) (v : Block) :
    cutOperator c (J γ v) = if γ ∈ c.s then
      (2 ^ c.k : ℝ)⁻¹ * (c.e γ * d c.k v) else 0 := by
  classical
  rw [cutOperator_apply]
  by_cases hg : γ ∈ c.s <;> simp [coord_J, apply_ite, sum_ite_eq, hg]

theorem cut_eval (c : Cut) (x : E) :
    ev (.inr c) x = lp.single 2 0
      ((2 ^ c.k : ℝ)⁻¹ * ∑ γ ∈ c.s, c.e γ * d c.k (coord γ x)) := by
  classical
  have he : ev (.inr c) = (cutOperator c).smulRight (lp.single 2 0 1 : Block) := by
    apply ContinuousLinearMap.ext_on J_dense
    rintro _ ⟨γ,v,rfl⟩
    rw [ev_J, column, ContinuousLinearMap.smulRight_apply, cutOperator_J]
    split <;> simp [← lp.single_smul]
  rw [he, ContinuousLinearMap.smulRight_apply, cutOperator_apply, ← lp.single_smul,
    smul_eq_mul, mul_one]

/-- Every finite transversal of the children of a node carries a bounded
absolute sum. The indices in this estimate are the branches themselves. -/
theorem cut_bound (k : ℕ) (s : Finset Branch)
    (same : ∀ γ ∈ s, ∀ η ∈ s, ∀ i < k, γ i = η i)
    (sep : ∀ γ ∈ s, ∀ η ∈ s, γ k = η k → γ = η)
    (x : E) : ∑ γ ∈ s, |d k (coord γ x)| ≤ 2 ^ k * ‖x‖ := by
  let c : Cut := ⟨k, s, same, sep, fun γ => if d k (coord γ x) < 0 then -1 else 1,
    by intro γ; split <;> norm_num⟩
  have hc : ∀ γ, c.e γ * d k (coord γ x) = |d k (coord γ x)| := by
    intro γ
    dsimp [c]
    split
    · next h => simp [abs_of_neg h]
    · next h => simp [abs_of_nonneg (le_of_not_gt h)]
  have he := ev_bound (.inr c) x
  rw [cut_eval, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs] at he
  apply (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp
  have hsum : ∑ γ ∈ s, |d k (coord γ x)| = ∑ γ ∈ c.s, c.e γ * d c.k (coord γ x) :=
    sum_congr rfl fun γ _ => (hc γ).symm
  rw [hsum]
  exact (le_abs_self _).trans he

/-- Coordinates from distinct children form a weakly absolutely summable
sequence of functionals. -/
theorem sum_bound (k : ℕ) (g : ℕ → Branch)
    (same : ∀ j l i, i < k → g j i = g l i)
    (sep : Function.Injective fun j => g j k) (s : Finset ℕ) (x : E) :
    ∑ j ∈ s, |d k (coord (g j) x)| ≤ 2 ^ k * ‖x‖ := by
  classical
  have hg : Function.Injective g := fun i j h => sep (congrFun h k)
  have he := cut_bound k (s.image g)
    (by
      rintro _ h _ h'
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      obtain ⟨l,_,rfl⟩ := mem_image.mp h'
      exact same j l)
    (by
      rintro _ h _ h'
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      obtain ⟨l,_,rfl⟩ := mem_image.mp h'
      exact fun he => congrArg g (sep he)) x
  rwa [sum_image hg.injOn] at he

end
end BL.F1.Tree
