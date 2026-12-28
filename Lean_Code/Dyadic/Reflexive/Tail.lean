import Lean_Code.Dyadic.Reflexive.Defs

/-!
# A disjoint bidual remainder vanishes on the distinguished functional

The interval formula for the positive part of the difference gives a
functional in [0,φ] with small value on w, and whose complement has small
value under the remainder. Uniform control of the tails makes the first
functional small in operator norm.
-/

open Set
open scoped BL

namespace BL.Q8
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
variable {w : X} {φ : Dual X} {ξ : Bidual X}

omit [PosSMulMono ℝ X] in
theorem UniformTail.small_norm (h : UniformTail w φ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ f : Dual X, 0 ≤ f → f ≤ φ → f w ≤ δ → ‖f‖ ≤ 2 * ε := by
  obtain ⟨M, hM, ht⟩ := h ε hε
  let δ := ε / (M + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hde : δ ≤ ε := div_le_self hε.le (by linarith)
  have hMd : M * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨δ, hd, hde, ?_⟩
  intro f hf hle hw
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have hb : |x| ≤ (|x| - M • w)⁺ + M • w :=
    sub_le_iff_le_add.mp (le_posPart _)
  have hm := dual_mono_iff.mpr hf
  rw [Real.norm_eq_abs]
  calc
    |f x| ≤ f |x| := F8.Rep.mono_abs hm x
    _ ≤ f ((|x| - M • w)⁺ + M • w) := hm hb
    _ = f (|x| - M • w)⁺ + M * f w := by rw [map_add, map_smul, smul_eq_mul]
    _ ≤ ε + ε := add_le_add
      ((hle _ (posPart_nonneg _)).trans (ht _ (abs_nonneg _) (by rw [norm_abs_eq_norm]; exact hx.le)))
      ((mul_le_mul_of_nonneg_left hw hM).trans hMd)
    _ = _ := (two_mul _).symm

theorem UniformTail.disjoint_vanishes (h : UniformTail w φ)
    (hw : 0 ≤ w) (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ) (hd : DisjointVec ξ (incl X w)) :
    ξ φ = 0 := by
  have hp : ξ ⊓ incl X w = 0 :=
    (DisjointVec.of_nonneg hξ ((incl_nonneg _).mpr hw)).mp hd
  rw [inf_eq_sub_posPart_sub] at hp
  have he : ξ φ = sSup ((ξ - incl X w) '' Icc 0 φ) := by
    rw [← dual_posPart_apply _ hφ, ← sub_eq_zero.mp hp]
  have hb (ε : ℝ) (hε : 0 < ε) : ξ φ ≤ (2 * ‖ξ‖ + 1) * ε := by
    obtain ⟨δ, hδ, hδε, hsmall⟩ := h.small_norm ε hε
    have hn : ((ξ - incl X w) '' Icc 0 φ).Nonempty :=
      ⟨_, 0, ⟨le_rfl, hφ⟩, rfl⟩
    have hl : ξ φ - δ < sSup ((ξ - incl X w) '' Icc 0 φ) :=
      (sub_lt_self _ hδ).trans_eq he
    obtain ⟨_, ⟨f, hf, rfl⟩, hnear⟩ := exists_lt_of_lt_csSup hn hl
    change ξ φ - δ < ξ f - f w at hnear
    have hfw : 0 ≤ f w := dual_nonneg_iff.mp hf.1 _ hw
    have hle : ξ f ≤ ξ φ := dual_mono_iff.mpr hξ hf.2
    have hnrm := hsmall f hf.1 hf.2 (by linarith)
    have hu := (Real.le_norm_self _).trans (ξ.le_opNorm_of_le hnrm)
    linarith
  apply le_antisymm _ (dual_nonneg_iff.mp hξ φ hφ)
  by_contra! hpos
  let ε := ξ φ / (2 * ‖ξ‖ + 2)
  have hε : 0 < ε := by unfold ε; positivity
  have hm : (2 * ‖ξ‖ + 2) * ε = ξ φ := mul_div_cancel₀ _ (by positivity)
  linarith only [hm, hε, hb ε hε]

end BL.Q8
