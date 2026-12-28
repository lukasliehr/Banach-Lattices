import Lean_Code.Core.Dual.Lattice

/-! # Atoms of the dual are the nonzero scalar lattice homomorphisms -/

namespace BL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

theorem IsLatticeAtom.map_abs {f : StrongDual ℝ X} (hf : IsLatticeAtom f) (x : X) :
    f |x| = |f x| := by
  have hm := dual_mono_iff.mpr hf.1.le
  have hpart : f x⁺ = 0 ∨ f x⁻ = 0 := by
    by_cases hz : f x⁺ = 0
    · exact Or.inl hz
    obtain ⟨g, hg, _, hfg, he, h⟩ := F8.Rep.cut f hm x⁺ (posPart_nonneg x)
    have hne := h x⁻ (negPart_nonneg _) (posPart_inf_negPart_eq_zero _)
    obtain ⟨c, _, _, hc⟩ := hf.2 g (dual_mono_iff.mp hg) (sub_nonneg.mp (dual_mono_iff.mp hfg))
    rw [hc, smul_apply, smul_eq_mul] at he
    have hc' : c = 1 := mul_right_cancel₀ hz (he.trans (one_mul _).symm)
    rw [hc, hc', one_smul] at hne
    exact Or.inr hne
  have he : f x = f x⁺ - f x⁻ := by rw [← map_sub, posPart_sub_negPart]
  rw [← posPart_add_negPart x, map_add, he]
  rcases hpart with h | h
  · rw [h, zero_add, zero_sub, abs_neg, abs_of_nonneg (dual_nonneg_iff.mp hf.1.le _
      (negPart_nonneg _))]
  · rw [h, add_zero, sub_zero, abs_of_nonneg (dual_nonneg_iff.mp hf.1.le _ (posPart_nonneg _))]

theorem dual_atom_of_map_abs {f : StrongDual ℝ X} (hne : f ≠ 0)
    (h : ∀ x, f |x| = |f x|) : IsLatticeAtom f := by
  have hp : 0 ≤ f := by
    intro x hx
    change 0 ≤ f x
    exact (abs_nonneg _).trans_eq ((h x).symm.trans (congrArg f (abs_of_nonneg hx)))
  refine ⟨lt_of_le_of_ne hp hne.symm, ?_⟩
  intro g hg hgf
  have hk (x : X) (hx : f x = 0) : g x = 0 := by
    have hl := (F8.Rep.mono_abs (dual_mono_iff.mpr hg) x).trans (hgf _ (abs_nonneg _))
    rw [h, hx, abs_zero] at hl
    exact abs_nonpos_iff.mp hl
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne
  have hpos : 0 < f |x| := (abs_pos.mpr hx).trans_eq (h x).symm
  refine ⟨g |x| / f |x|, div_nonneg (dual_nonneg_iff.mp hg _ (abs_nonneg _)) hpos.le,
    (div_le_one hpos).mpr (hgf _ (abs_nonneg _)), ?_⟩
  apply ContinuousLinearMap.ext
  intro z
  have he := hk (f |x| • z - f z • |x|) (by
    simp only [map_sub, map_smul, smul_eq_mul, mul_comm, sub_self])
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  rw [smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hpos.ne']
  linarith

theorem dual_atom_iff {f : StrongDual ℝ X} (hne : f ≠ 0) :
    IsLatticeAtom f ↔ ∀ x, f |x| = |f x| :=
  ⟨fun h => h.map_abs, dual_atom_of_map_abs hne⟩

theorem dual_zero_or_atom_iff (f : StrongDual ℝ X) :
    f = 0 ∨ IsLatticeAtom f ↔ ∀ x, f |x| = |f x| := by
  by_cases h : f = 0
  · simp [h]
  · rw [or_iff_right h, dual_atom_iff h]

/-- Adjoining zero to the positive atoms gives a weak-star closed set. -/
theorem weakStar_closed_atoms :
    IsClosed {f : WeakDual ℝ X | WeakDual.toStrongDual f = 0 ∨
      IsLatticeAtom (WeakDual.toStrongDual f)} := by
  simp only [dual_zero_or_atom_iff, WeakDual.toStrongDual_apply, Set.ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (WeakDual.eval_continuous |x|) (WeakDual.eval_continuous x).abs

end BL
