import Lean_Code.Preduals.Recovery.Defs
import Lean_Code.Free.Represent

/-!
# Disjointness for the inverse of the selected coordinate

The coordinate's AL-functional gives a faithful lattice embedding into
concrete L¹. Countably many inequalities at rational scalars suffice for
the pointwise argument, so the exceptional null set is legitimate.
-/

open Filter Topology MeasureTheory Set
open scoped BL

namespace BL.A3

private theorem scalar_cut (a b L : ℝ) (h : ∀ t : ℚ, |a| ≤ L * |a + (t : ℝ) * b|) :
    a = 0 ∨ b = 0 := by
  by_cases hb : b = 0
  · exact Or.inr hb
  have hh : ∀ t : ℝ, |a| ≤ L * |a + t * b| := by
    intro t
    apply Rat.denseRange_cast.induction_on (p := fun s : ℝ => |a| ≤ L * |a + s * b|) t
    · exact isClosed_le continuous_const (by fun_prop)
    exact h
  have he := hh (-a / b)
  rw [div_mul_cancel₀ _ hb, add_neg_cancel, abs_zero, mul_zero] at he
  exact Or.inl (abs_nonpos_iff.mp he)

private theorem disjoint_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a b : Lp ℝ 1 μ) (L : ℝ) (h : ∀ t : ℝ, |a| ≤ L • |a + t • b|) :
    ∀ᵐ w ∂μ, a w = 0 ∨ b w = 0 := by
  have he : ∀ᵐ w ∂μ, ∀ t : ℚ, |a w| ≤ L * |a w + (t : ℝ) * b w| := by
    apply ae_all_iff.mpr
    intro t
    filter_upwards [(Lp.coeFn_le _ _).mpr (h t), Lp.coeFn_abs a,
      Lp.coeFn_smul L |a + (t : ℝ) • b|, Lp.coeFn_abs (a + (t : ℝ) • b),
      Lp.coeFn_add a ((t : ℝ) • b), Lp.coeFn_smul (t : ℝ) b] with w hw h₁ h₂ h₃ h₄ h₅
    simpa only [h₁, h₂, h₃, h₄, h₅, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hw
  exact he.mono (fun w hw => scalar_cut _ _ _ hw)

theorem disjoint_of_all_scalars (D : Coordinate) {x y : D.E}
    {L : ℝ} (h : ∀ t : ℝ, |x| ≤ L • |x + t • y|) : DisjointVec x y := by
  obtain ⟨Ω, m, μ, Q, hQ, hn⟩ := F8.positiveToL1 (D.eval D.unit) (D.eval_mono _)
  have hm : Monotone Q := by
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    exact (abs_nonneg _).trans_eq ((hQ _).symm.trans
      (congrArg Q (abs_of_nonneg (sub_nonneg.mpr hab))))
  have he (t : ℝ) : |Q x| ≤ L • |Q x + t • Q y| := by
    simpa only [hQ, map_add, map_smul] using hm (h t)
  let z := |x| ⊓ |y|
  have h₁ : Q z ≤ |Q x| := (hm inf_le_left).trans_eq (hQ x)
  have h₂ : Q z ≤ |Q y| := (hm inf_le_right).trans_eq (hQ y)
  have hz : 0 ≤ Q z := by
    simpa only [map_zero] using hm (show 0 ≤ z from le_inf (abs_nonneg _) (abs_nonneg _))
  have hz' : Q z = 0 := by
    apply le_antisymm _ hz
    refine (Lp.coeFn_le _ _).mp ?_
    filter_upwards [disjoint_L1 (Q x) (Q y) L he, (Lp.coeFn_le _ _).mpr h₁,
      (Lp.coeFn_le _ _).mpr h₂, Lp.coeFn_abs (Q x), Lp.coeFn_abs (Q y),
      Lp.coeFn_zero ℝ 1 μ] with w hw h₁' h₂' hx hy h0
    rcases hw with he | he
    · simpa only [hx, he, abs_zero, h0, Pi.zero_apply] using h₁'
    · simpa only [hy, he, abs_zero, h0, Pi.zero_apply] using h₂'
  exact norm_eq_zero.mp (((D.p_unit z).symm.trans (hn z).symm).trans (by rw [hz', norm_zero]))

namespace Controlled

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {A : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Controlled D A L)

include h

theorem injective : Function.Injective A := by
  intro x y he
  have hl := h.lower (x-y)
  rw [map_sub, he, sub_self, norm_zero, mul_zero] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)

theorem ideal : IsLatticeIdeal A.range := by
  apply ideal_of_invariant dual_complete
  · exact (A.antilipschitz_of_bound (K := ⟨L, h.pos.le⟩) h.lower).isClosed_range A.uniformContinuous
  · rintro P hp _ ⟨x, rfl⟩
    obtain ⟨y, hy, _⟩ := h.proj P hp x
    exact ⟨y, hy⟩

theorem disjoint {x y : D.E} (hd : DisjointVec (A x) (A y)) : DisjointVec x y := by
  let P := principalProj dual_complete (A x)
  have hx : P (A x) = A x := principalProj_self _ _
  have hy : P (A y) = 0 := principalProj_kill _ hd.symm
  apply disjoint_of_all_scalars D (L := L)
  intro t
  obtain ⟨z, he, hp⟩ := h.proj P (principalProj_is _ _) (x + t • y)
  rw [map_add, map_smul, map_add, map_smul, hx, hy, smul_zero, add_zero] at he
  have hz := h.injective he
  subst z
  apply (D.le_iff _ _).mpr
  intro i
  rw [map_smul, smul_eq_mul]
  exact hp i

end Controlled
end BL.A3
