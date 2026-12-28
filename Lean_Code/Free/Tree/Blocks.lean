import Mathlib

/-!
# The branch space

Realize the completion as the closed span of the single-block insertions in
a bounded product. A cut chooses finitely many distinct children of one node,
one branch in each chosen child and one coefficient of modulus at most one
for each branch. The supremum over cuts therefore measures exactly the
weighted sum of the suprema on the children.
-/

open scoped ENNReal
open Finset
noncomputable section

namespace BL.F1.Tree

abbrev Branch := ℕ → ℕ
abbrev Block := ↥(lp (fun _ : ℕ => ℝ) 2)

/-- The functional used at level k. -/
def d (k : ℕ) : Block →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 (k / 2 + 1) +
    ((if k % 2 = 0 then 1 else -1) * (1/2 : ℝ) ^ (k/2+1)) •
      lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 0

theorem d_apply (k : ℕ) (v : Block) :
    d k v = v (k / 2 + 1) + (if k % 2 = 0 then 1 else -1) *
      (1/2 : ℝ) ^ (k/2+1) * v 0 := rfl

theorem d_bound (k : ℕ) (v : Block) : |d k v| ≤ 3 / 2 * ‖v‖ := by
  have hc : |(if k % 2 = 0 then 1 else -1) * (1/2 : ℝ) ^ (k/2+1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ) ^ (k/2+1))]
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (Nat.succ_le_succ (Nat.zero_le (k / 2)))
    split <;> simpa using h
  have h (i : ℕ) : |v i| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v i
  rw [d_apply, show 3 / 2 * ‖v‖ = ‖v‖ + 1 / 2 * ‖v‖ by ring]
  refine (abs_add_le ..).trans (add_le_add (h _) ?_)
  rw [abs_mul]
  exact mul_le_mul hc (h _) (abs_nonneg _) (by norm_num)

structure Cut where
  k : ℕ
  s : Finset Branch
  same : ∀ γ ∈ s, ∀ η ∈ s, ∀ i < k, γ i = η i
  sep : ∀ γ ∈ s, ∀ η ∈ s, γ k = η k → γ = η
  e : Branch → ℝ
  he : ∀ γ, |e γ| ≤ 1

abbrev Tests := Branch ⊕ Cut
abbrev Product := ↥(lp (fun _ : Tests => Block) ∞)

open Classical in
def column (γ : Branch) (v : Block) : Tests → Block
  | .inl η => if γ = η then v else 0
  | .inr c => if γ ∈ c.s then
      lp.single 2 0 ((2 ^ c.k : ℝ)⁻¹ * (c.e γ * d c.k v)) else 0

theorem column_cut_bound (γ : Branch) (v : Block) (c : Cut) :
    ‖column γ v (.inr c)‖ ≤ (2 ^ c.k : ℝ)⁻¹ * (3 / 2 * ‖v‖) := by
  classical
  rw [column]
  split
  · rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 ^ c.k : ℝ)⁻¹), abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (c.he γ)).trans (d_bound _ _)) (by positivity)
  · rw [norm_zero]
    positivity

private theorem column_bound (γ : Branch) (v : Block) (i : Tests) :
    ‖column γ v i‖ ≤ 3 / 2 * ‖v‖ := by
  classical
  cases i with
  | inl η =>
    rw [column]
    split
    · linarith [norm_nonneg v]
    · rw [norm_zero]
      positivity
  | inr c =>
    exact (column_cut_bound γ v c).trans (mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))

private def insertBlockLinear (γ : Branch) : Block →ₗ[ℝ] Product where
  toFun v := ⟨column γ v, memℓp_infty (by
    refine ⟨3 / 2 * ‖v‖, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact column_bound _ _ _)⟩
  map_add' v w := by
    classical
    apply lp.ext
    funext i
    change column γ (v + w) i = column γ v i + column γ w i
    cases i <;> simp only [column] <;> split <;> simp [mul_add, lp.single_add]
  map_smul' r v := by
    classical
    apply lp.ext
    funext i
    change column γ (r • v) i = r • column γ v i
    cases i <;> simp only [column] <;> split <;> simp [← lp.single_smul, mul_left_comm]

def insertBlock (γ : Branch) : Block →L[ℝ] Product :=
  (insertBlockLinear γ).mkContinuous (3 / 2) fun v =>
    lp.norm_le_of_forall_le (by positivity) (column_bound γ v)

def treeSpan : Submodule ℝ Product :=
  Submodule.span ℝ {x : Product | ∃ γ v, insertBlock γ v = x}

abbrev E := ↥treeSpan.topologicalClosure

/-- Single-block insertion. -/
def J (γ : Branch) : Block →L[ℝ] E :=
  (insertBlock γ).codRestrict treeSpan.topologicalClosure fun v =>
    treeSpan.le_topologicalClosure (Submodule.subset_span ⟨γ, v, rfl⟩)

def ev (i : Tests) : E →L[ℝ] Block :=
  (lp.evalCLM ℝ (fun _ : Tests => Block) ∞ i).comp treeSpan.topologicalClosure.subtypeL

abbrev coord (γ : Branch) := ev (.inl γ)

theorem ev_bound (i : Tests) (x : E) : ‖ev i x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero x.val i

theorem norm_le {x : E} {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖ev i x‖ ≤ C) : ‖x‖ ≤ C :=
  lp.norm_le_of_forall_le (f := x.val) hc h

theorem ev_J (i : Tests) (γ : Branch) (v : Block) : ev i (J γ v) = column γ v i := rfl

theorem J_bound_three_halves (γ : Branch) (v : Block) : ‖J γ v‖ ≤ 3 / 2 * ‖v‖ :=
  norm_le (by positivity) (column_bound γ v)

theorem J_bound (γ : Branch) (v : Block) : ‖J γ v‖ ≤ 2 * ‖v‖ :=
  (J_bound_three_halves γ v).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

open Classical in
theorem coord_J (η γ : Branch) (v : Block) :
    coord η (J γ v) = if γ = η then v else 0 := rfl

theorem J_lower (γ : Branch) (v : Block) : ‖v‖ ≤ ‖J γ v‖ := by
  have h := ev_bound (.inl γ) (J γ v)
  simpa [ev_J, column] using h

theorem J_dense : Dense ((Submodule.span ℝ {x : E | ∃ γ v, J γ v = x}) : Set E) := by
  intro x
  apply closure_subtype.mpr
  let S := {x : E | ∃ γ v, J γ v = x}
  have he : treeSpan.topologicalClosure.subtype '' S =
      {x : Product | ∃ γ v, insertBlock γ v = x} := by
    ext z
    constructor
    · rintro ⟨x, ⟨γ,v,rfl⟩, rfl⟩
      exact ⟨γ, v, rfl⟩
    · rintro ⟨γ, v, rfl⟩
      exact ⟨J γ v, ⟨γ,v,rfl⟩, rfl⟩
  change x.val ∈ closure ((Submodule.map treeSpan.topologicalClosure.subtype
    (Submodule.span ℝ S)) : Set Product)
  rw [Submodule.map_span, he]
  exact x.property

end BL.F1.Tree
end
