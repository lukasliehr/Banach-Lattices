import Mathlib

/-! # The single-coordinate interface in the lattice predual obstruction -/

open Set

namespace BL.A3

abbrev Index := Set.Icc (0 : ℝ) 1

/-- Atoms are not normalized. -/
def Atom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E] (x : E) : Prop :=
  0 ≤ x ∧ x ≠ 0 ∧ ∀ y, 0 ≤ y → y ≤ x → ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ y = t • x

/-- An AL-space, its isometric predual, and order tests for the coloring.
Integer labels start at zero, with mass 2^(-(k+1)). The symbol none
collects all the infinite bit labels at a given coordinate. -/
structure Coordinate where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [complete : CompleteSpace E]
  [lattice : Lattice E]
  [ordered : IsOrderedAddMonoid E]
  [positive : PosSMulMono ℝ E]
  [solid : HasSolidNorm E]
  F : Type
  [fgroup : NormedAddCommGroup F]
  [fspace : NormedSpace ℝ F]
  [fcomplete : CompleteSpace F]
  toDual : E ≃ₗᵢ[ℝ] StrongDual ℝ F
  H : Type
  test : H → F
  unit : H
  test_norm : ∀ h, ‖test h‖ ≤ 1
  order : ∀ x : E, 0 ≤ x ↔ ∀ h, 0 ≤ toDual x (test h)
  norm : ∀ x : E, toDual |x| (test unit) = ‖x‖
  lub : ∀ h, ∃ U : Set F, ∀ x : E,
    IsLUB ((fun z => toDual x z) '' U) (toDual |x| (test h))
  symbol : E → Index → Option ℕ
  symbol_sep : ∀ x : E, Atom x → ∀ i ε, 0 < ε → ∃ h,
    toDual x (test h) = ‖x‖ ∧ ∀ y : E, Atom y → symbol y i ≠ symbol x i →
      toDual y (test h) ≤ ε * ‖y‖
  state : E
  state_pos : 0 ≤ state
  state_norm : ‖state‖ = 1
  batch : ℕ → Finset Index → H
  batch_state : ∀ k s, toDual state (test (batch k s)) =
    1 - (1 - (1/2 : ℝ)^(k+1)) ^ s.card
  batch_zero : ∀ (x : E), Atom x → ∀ k s, (∀ i ∈ s, symbol x i ≠ some k) →
    toDual x (test (batch k s)) = 0

attribute [instance] Coordinate.group Coordinate.space Coordinate.complete Coordinate.lattice
  Coordinate.ordered Coordinate.positive Coordinate.solid Coordinate.fgroup Coordinate.fspace
  Coordinate.fcomplete

namespace Coordinate

variable (D : Coordinate)

noncomputable def eval (h : D.H) : D.E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (D.test h)).comp D.toDual.toLinearIsometry.toContinuousLinearMap

theorem eval_apply (h : D.H) (x : D.E) : D.eval h x = D.toDual x (D.test h) := rfl

noncomputable def p (h : D.H) (x : D.E) : ℝ := D.eval h |x|

theorem p_unit (x : D.E) : D.p D.unit x = ‖x‖ := D.norm x

theorem eval_mono (h : D.H) : Monotone (D.eval h) := by
  intro x y he
  rw [← sub_nonneg, ← map_sub]
  exact (D.order _).mp (sub_nonneg.mpr he) h

theorem eval_le (h : D.H) (x : D.E) : |D.eval h x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs, D.eval_apply]
  simpa only [D.toDual.norm_map, mul_one] using (D.toDual x).le_opNorm_of_le (D.test_norm h)

theorem p_nonneg (h : D.H) (x : D.E) : 0 ≤ D.p h x :=
  (D.order _).mp (abs_nonneg x) h

theorem p_le (h : D.H) (x : D.E) : D.p h x ≤ ‖x‖ := by
  exact ((le_abs_self _).trans (D.eval_le h |x|)).trans_eq (norm_abs_eq_norm _)

theorem norm_add (x y : D.E) (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖x+y‖ = ‖x‖ + ‖y‖ := by
  rw [← D.norm, ← D.norm x, ← D.norm y, abs_of_nonneg (add_nonneg hx hy),
    abs_of_nonneg hx, abs_of_nonneg hy, map_add, add_apply]

theorem le_iff (x y : D.E) : x ≤ y ↔ ∀ h, D.eval h x ≤ D.eval h y := by
  refine ⟨fun h i => D.eval_mono i h, fun h => ?_⟩
  rw [← sub_nonneg, D.order]
  intro i
  change 0 ≤ D.eval i (y - x)
  rw [map_sub]
  exact sub_nonneg.mpr (h i)

theorem p_add (h : D.H) (x y : D.E) : D.p h (x+y) ≤ D.p h x + D.p h y :=
  (D.eval_mono h (abs_add_le x y)).trans_eq (map_add _ _ _)

theorem p_mono (h : D.H) {x y : D.E} (he : |x| ≤ |y|) : D.p h x ≤ D.p h y :=
  D.eval_mono h he

noncomputable def seminorm (h : D.H) : Seminorm ℝ D.E :=
  Seminorm.ofSMulLE (D.p h) (by simp [p]) (D.p_add h) (by
    intro c x
    have aux (a : ℝ) (ha : 0 ≤ a) : |a • x| ≤ a • |x| := by
      rw [abs_le', ← smul_neg]
      exact ⟨smul_le_smul_of_nonneg_left (le_abs_self x) ha,
        smul_le_smul_of_nonneg_left (neg_le_abs x) ha⟩
    have hb : |c • x| ≤ |c| • |x| := by
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc]; exact aux c hc
      · simpa only [neg_smul, abs_neg, abs_of_nonpos hc] using aux (-c) (neg_nonneg.mpr hc)
    exact (D.eval_mono h hb).trans_eq (by rw [map_smul, smul_eq_mul, Real.norm_eq_abs]; rfl))

theorem p_smul (h : D.H) (c : ℝ) (x : D.E) : D.p h (c • x) = |c| * D.p h x := by
  rw [← Real.norm_eq_abs]
  exact (D.seminorm h).smul' c x

theorem p_lsc (h : D.H) : LowerSemicontinuous (fun x : WeakDual ℝ D.F =>
    D.p h (D.toDual.symm (WeakDual.toStrongDual x))) := by
  obtain ⟨U, hU⟩ := D.lub h
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro b
  have he : (fun x : WeakDual ℝ D.F =>
      D.p h (D.toDual.symm (WeakDual.toStrongDual x))) ⁻¹' Set.Iic b =
      ⋂ z ∈ U, {x : WeakDual ℝ D.F | x z ≤ b} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
    change D.toDual |D.toDual.symm (WeakDual.toStrongDual x)| (D.test h) ≤ b ↔ _
    rw [isLUB_le_iff (hU _), D.toDual.apply_symm_apply]
    constructor
    · exact fun hb z hz => hb ⟨z, hz, rfl⟩
    · rintro ht _ ⟨z,hz,rfl⟩
      exact ht z hz
  rw [he]
  exact isClosed_biInter (fun z _ => isClosed_le (WeakDual.eval_continuous z) continuous_const)

end Coordinate
end BL.A3
