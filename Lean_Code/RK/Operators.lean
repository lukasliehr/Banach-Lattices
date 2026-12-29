import Lean_Code.RK.Operators.Lattice

/-! # The regular operator lattice and its two disjoint coordinate maps -/
open Filter Topology Set
namespace BL.RK

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  {I G : Type}

theorem operators [DecidableEq G] [DecidableEq I]
  (ev : I → E →L[ℝ] ℝ) (U : Submodule ℝ E)
  (gen : G → E) (φ : G → E →L[ℝ] ℝ)
  (shell : I → ℕ → E) (P₀ P₁ : E →L[ℝ] F)
  (evPos : ∀ p x, 0 ≤ x → 0 ≤ ev p x)
  (genPos : ∀ i, 0 ≤ gen i)
  (hφ : ∀ i x, φ i |x| = |φ i x|)
  (hφU : ∀ i x, x ∈ U → φ i x = 0)
  (hφg : ∀ i j, φ i (gen j) = if i = j then 1 else 0)
  (hdense : Dense ((U ⊔ Submodule.span ℝ (Set.range gen) : Submodule ℝ E) : Set E))
  (habs : ∀ (u : E) (_ : u ∈ U) (s : Finset G) (c : G → ℝ),
      |u + ∑ i ∈ s, c i • gen i| - ∑ i ∈ s, |c i| • gen i ∈ U)
  (hsU : ∀ p n, shell p n ∈ U)
  (hs0 : ∀ p n, 0 ≤ shell p n)
  (hsb : ∀ p n, shell p n ≤ shell p 0)
  (hse : ∀ p r, Tendsto (fun n => ev r (shell p n)) atTop
      (𝓝 (if r = p then 1 else 0)))
  (hP₀ : ∀ x, 0 ≤ x → 0 ≤ P₀ x)
  (hP₁ : ∀ x, 0 ≤ x → 0 ≤ P₁ x)
  (hsP₀ : ∃ p, (∀ n, P₁ (shell p n) = 0) ∧
     ¬ ∃ y : F, Tendsto (fun n => P₀ (shell p n)) atTop (𝓝 y))
  (hsP₁ : ∃ p, (∀ n, P₀ (shell p n) = 0) ∧
     ¬ ∃ y : F, Tendsto (fun n => P₁ (shell p n)) atTop (𝓝 y))
  (hdec : ∀ (T : E →L[ℝ] F), (∀ x, 0 ≤ x → 0 ≤ T x) →
     ∃ (c₀ c₁ : ℝ) (h : I → F) (D : E →L[ℝ] F),
       0 ≤ c₀ ∧ 0 ≤ c₁ ∧ (∀ p, 0 ≤ h p) ∧ (∀ x, 0 ≤ x → 0 ≤ D x) ∧
       (∀ x ∈ U, D x = 0) ∧
       ∀ x, 0 ≤ x → HasSum (fun p => ev p x • h p)
          (T x - c₀ • P₀ x - c₁ • P₁ x - D x)) :
    let Pos := fun T : E →L[ℝ] F => ∀ x, 0 ≤ x → 0 ≤ T x
    let Reg := {T : E →L[ℝ] F | ∃ U V, Pos U ∧ Pos V ∧ T = U - V}
    let le := fun S T : E →L[ℝ] F => ∀ x, 0 ≤ x → S x ≤ T x
    let sup := fun S T U => U ∈ Reg ∧ le S U ∧ le T U ∧
      ∀ V ∈ Reg, le S V → le T V → le U V
    let inf := fun S T U => U ∈ Reg ∧ le U S ∧ le U T ∧
      ∀ V ∈ Reg, le V S → le V T → le V U
    (∀ S ∈ Reg, ∀ T ∈ Reg, (∃ U, sup S T U) ∧ (∃ L, inf S T L)) ∧
    inf P₀ P₁ 0 ∧ sup (P₀-P₁) (-(P₀-P₁)) (P₀+P₁) ∧ sup (P₀-P₁) 0 P₀ := by
  let d : Op.Data E F I G := ⟨ev,U,gen,φ,shell,P₀,P₁,evPos,genPos,hφ,hφU,hφg,
    hdense,habs,hsU,hs0,hsb,hse,hP₀,hP₁,hsP₀,hsP₁,hdec⟩
  exact ⟨d.lattice,d.axes⟩

end BL.RK
