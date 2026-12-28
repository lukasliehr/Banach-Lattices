import Lean_Code.Core.Dual.Lattice

/-! # Directed order suprema and Dedekind completeness in the real dual -/

open Set Filter Topology
noncomputable section

namespace BL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [PosSMulMono ℝ X] in
/-- A bounded directed family has pointwise supremum on positive inputs.
Subtracting a fixed member gives a positive map on the cone. -/
theorem dual_directed_lub {s : Set (StrongDual ℝ X)}
    (hn : s.Nonempty) (hb : BddAbove s) (hd : DirectedOn (· ≤ ·) s) :
    ∃ z, IsLUB s z ∧ ∀ x : X, 0 ≤ x →
      IsLUB ((fun f : StrongDual ℝ X => f x) '' s) (z x) := by
  obtain ⟨u, hu⟩ := hb
  obtain ⟨f₀, h₀⟩ := hn
  let values (x : X) := (fun f : StrongDual ℝ X => f x) '' s
  let q (x : X) := sSup (values x)
  have he (f : StrongDual ℝ X) (hf : f ∈ s) (x : X) : f x ∈ values x := ⟨f, hf, rfl⟩
  have hub (x : X) (hx : 0 ≤ x) : u x ∈ upperBounds (values x) := by
    rintro _ ⟨f, hf, rfl⟩
    exact hu hf x hx
  have hl (x : X) (hx : 0 ≤ x) : IsLUB (values x) (q x) :=
    isLUB_csSup ⟨_, he _ h₀ _⟩ ⟨_, hub _ hx⟩
  have hq (x y : X) (hx : 0 ≤ x) (hy : 0 ≤ y) : q (x + y) = q x + q y := by
    apply le_antisymm
    · apply (hl _ (add_nonneg hx hy)).2
      rintro _ ⟨f, hf, rfl⟩
      change f (x + y) ≤ _
      rw [map_add]
      exact add_le_add ((hl x hx).1 (he f hf _)) ((hl y hy).1 (he f hf _))
    rw [← le_sub_iff_add_le]
    apply (hl _ hx).2
    rintro _ ⟨f, hf, rfl⟩
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    apply (hl _ hy).2
    rintro _ ⟨g, hg, rfl⟩
    rw [le_sub_iff_add_le']
    obtain ⟨k, hk, hfk, hgk⟩ := hd _ hf _ hg
    exact (add_le_add (hfk x hx) (hgk y hy)).trans
      ((map_add k x y).ge.trans ((hl _ (add_nonneg hx hy)).1 (he k hk _)))
  let p (x : X) := q x - f₀ x
  have hpos (x : X) (hx : 0 ≤ x) : 0 ≤ p x ∧ p x ≤ (u - f₀) x :=
    ⟨sub_nonneg.mpr ((hl x hx).1 (he _ h₀ x)), sub_le_sub_right
      ((hl x hx).2 (hub x hx)) _⟩
  have hadd (x y : X) (hx : 0 ≤ x) (hy : 0 ≤ y) : p (x+y) = p x + p y := by
    simp only [p, hq x y hx hy, map_add]
    ring
  obtain ⟨w, _, hw⟩ := F8.Rep.cone_lift p (u - f₀) hpos hadd
  have heq (x : X) (hx : 0 ≤ x) : (w + f₀) x = q x := by
    rw [add_apply, hw _ hx]
    exact sub_add_cancel _ _
  refine ⟨w + f₀, ⟨?_, ?_⟩, ?_⟩
  · intro f hf x hx
    rw [heq _ hx]
    exact (hl _ hx).1 (he _ hf _)
  · intro g hg x hx
    rw [heq _ hx]
    apply (hl _ hx).2
    rintro _ ⟨f, hf, rfl⟩
    exact hg hf _ hx
  · intro x hx
    rw [heq _ hx]
    exact hl _ hx

/-- An arbitrary family is cofinal for upper bounds in the directed set
of common lower bounds of its upper bounds. -/
theorem dual_complete : IsDedekindComplete (StrongDual ℝ X) := by
  intro s hn hb
  let d := lowerBounds (upperBounds s)
  have hsd : s ⊆ d := fun _ h _ hu => hu h
  obtain ⟨u, hu⟩ := hb
  have hd : DirectedOn (· ≤ ·) d := by
    intro f hf g hg
    exact ⟨f ⊔ g, fun _ hw => sup_le (hf hw) (hg hw), le_sup_left, le_sup_right⟩
  obtain ⟨z, hz, _⟩ := dual_directed_lub (hn.mono hsd) ⟨u, fun _ hf => hf hu⟩ hd
  exact ⟨z, fun _ hf => hz.1 (hsd hf), fun _ hw => hz.2 fun _ hf => hf hw⟩

omit [PosSMulMono ℝ X] in
theorem dual_lub_apply {s : Set (StrongDual ℝ X)} {z : StrongDual ℝ X}
    (hn : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) (hz : IsLUB s z)
    {x : X} (hx : 0 ≤ x) : IsLUB ((fun f : StrongDual ℝ X => f x) '' s) (z x) := by
  obtain ⟨y, hy, he⟩ := dual_directed_lub hn hz.bddAbove hd
  rw [hz.unique hy]
  exact he x hx

omit [PosSMulMono ℝ X] in
/-- An increasing net with supremum converges on every predual vector. -/
theorem dual_tendsto_of_lub {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    {f : ι → StrongDual ℝ X} {z : StrongDual ℝ X} (hm : Monotone f)
    (hz : IsLUB (Set.range f) z) (x : X) :
    Tendsto (fun i => f i x) atTop (𝓝 (z x)) := by
  have ht (y : X) (hy : 0 ≤ y) : Tendsto (fun i => f i y) atTop (𝓝 (z y)) := by
    apply tendsto_atTop_isLUB (fun _ _ h => hm h y hy)
    have h := dual_lub_apply (Set.range_nonempty f) hm.directed_le.directedOn_range hz hy
    rw [← Set.range_comp] at h
    exact h
  have h := (ht x⁺ (posPart_nonneg x)).sub (ht x⁻ (negPart_nonneg x))
  simpa only [← map_sub, posPart_sub_negPart] using h

end BL
