import Lean_Code.RK.Operators.Series

/-! # The hypotheses for the operator lattice argument -/
open Filter Topology Set
noncomputable section
namespace BL.RK.Op
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  {I G : Type}

structure Data (E F I G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [DecidableEq I] [DecidableEq G] where
  ev : I → E →L[ℝ] ℝ
  U : Submodule ℝ E
  gen : G → E
  φ : G → E →L[ℝ] ℝ
  shell : I → ℕ → E
  P₀ : E →L[ℝ] F
  P₁ : E →L[ℝ] F
  evPos : ∀ p x, 0 ≤ x → 0 ≤ ev p x
  genPos : ∀ i, 0 ≤ gen i
  hφ : ∀ i x, φ i |x| = |φ i x|
  hφU : ∀ i x, x ∈ U → φ i x = 0
  hφg : ∀ i j, φ i (gen j) = if i = j then 1 else 0
  hdense : Dense ((U ⊔ Submodule.span ℝ (Set.range gen) : Submodule ℝ E) : Set E)
  habs : ∀ (u : E) (_ : u ∈ U) (s : Finset G) (c : G → ℝ),
      |u + ∑ i ∈ s, c i • gen i| - ∑ i ∈ s, |c i| • gen i ∈ U
  hsU : ∀ p n, shell p n ∈ U
  hs0 : ∀ p n, 0 ≤ shell p n
  hsb : ∀ p n, shell p n ≤ shell p 0
  hse : ∀ p r, Tendsto (fun n => ev r (shell p n)) atTop
      (𝓝 (if r = p then 1 else 0))
  hP₀ : ∀ x, 0 ≤ x → 0 ≤ P₀ x
  hP₁ : ∀ x, 0 ≤ x → 0 ≤ P₁ x
  hsP₀ : ∃ p, (∀ n, P₁ (shell p n) = 0) ∧
     ¬ ∃ y : F, Tendsto (fun n => P₀ (shell p n)) atTop (𝓝 y)
  hsP₁ : ∃ p, (∀ n, P₀ (shell p n) = 0) ∧
     ¬ ∃ y : F, Tendsto (fun n => P₁ (shell p n)) atTop (𝓝 y)
  hdec : ∀ (T : E →L[ℝ] F), (∀ x, 0 ≤ x → 0 ≤ T x) →
     ∃ (c₀ c₁ : ℝ) (h : I → F) (D : E →L[ℝ] F),
       0 ≤ c₀ ∧ 0 ≤ c₁ ∧ (∀ p, 0 ≤ h p) ∧ (∀ x, 0 ≤ x → 0 ≤ D x) ∧
       (∀ x ∈ U, D x = 0) ∧
       ∀ x, 0 ≤ x → HasSum (fun p => ev p x • h p)
          (T x - c₀ • P₀ x - c₁ • P₁ x - D x)

variable [DecidableEq I] [DecidableEq G] (d : Data E F I G)


omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] [CompleteSpace F] [HasSolidNorm F]
    [HasSolidNorm E] [IsOrderedAddMonoid F] in
theorem Data.phiPos (i) : Pos (d.φ i) := by
  intro x hx
  have he := d.hφ i x
  rw [abs_of_nonneg hx] at he
  exact he.symm ▸ abs_nonneg _


omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] [CompleteSpace F] [HasSolidNorm F]
    [HasSolidNorm E] [IsOrderedAddMonoid F] [IsOrderedAddMonoid E] in
theorem Data.finite_form {x : E}
    (hx : x ∈ (d.U ⊔ Submodule.span ℝ (range d.gen) : Submodule ℝ E)) :
    ∃ (u : E) (_ : u ∈ d.U) (s : Finset G) (c : G → ℝ), x = u + ∑ i ∈ s, c i • d.gen i := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨l,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  exact ⟨u,hu,l.support,l,rfl⟩

omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] [CompleteSpace F] [HasSolidNorm F]
    [HasSolidNorm E] [IsOrderedAddMonoid F] [IsOrderedAddMonoid E] in
theorem Data.phi_sum {u : E} (hu : u ∈ d.U) (s : Finset G) (c : G → ℝ) (i : G) :
    d.φ i (u + ∑ j ∈ s, c j • d.gen j) = if i ∈ s then c i else 0 := by
  simp [map_sum,d.hφU _ _ hu,d.hφg, mul_ite]

omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] [CompleteSpace F] [HasSolidNorm F]
    [HasSolidNorm E] [IsOrderedAddMonoid F] [IsOrderedAddMonoid E] in
theorem Data.abs_sum {u : E} (hu : u ∈ d.U) (s : Finset G) (c : G → ℝ)
    (D : E →L[ℝ] F) (hD : ∀ x ∈ d.U, D x = 0) :
    D |u + ∑ j ∈ s, c j • d.gen j| = ∑ i ∈ s, |c i| • D (d.gen i) := by
  have he := hD _ (d.habs u hu s c)
  simpa only [map_sub,map_sum,map_smul,sub_eq_zero] using he

end BL.RK.Op
