import Lean_Code.Core.Dual.Lattice
import Lean_Code.Free.Evaluation.Split

/-! # Positive parts and the canonical lattice embedding in the bidual -/

open Set

namespace BL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

theorem dual_posPart_apply (f : StrongDual ℝ X) {x : X} (hx : 0 ≤ x) :
    f⁺ x = sSup (f '' Icc 0 x) := by
  have hn : (f '' Icc 0 x).Nonempty := ⟨f 0, 0, ⟨le_rfl, hx⟩, rfl⟩
  have hb : f⁺ x ∈ upperBounds (f '' Icc 0 x) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (le_posPart f _ hy.1).trans (dual_mono_iff.mpr (posPart_nonneg f) hy.2)
  apply le_antisymm _ (csSup_le hn fun _ h => hb h)
  let c := sSup (f '' Icc 0 x)
  have he : |f| x ≤ 2 * c - f x := by
    rw [dual_abs_apply _ hx]
    apply csSup_le (s := f '' Icc (-x) x) ⟨f 0, 0, ⟨neg_nonpos.mpr hx, hx⟩, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    have hpos : 0 ≤ x + z := neg_le_iff_add_nonneg'.mp hz.1
    have hle : (2⁻¹ : ℝ) • (x + z) ≤ x := by
      calc
        _ ≤ (2⁻¹ : ℝ) • (x + x) := smul_le_smul_of_nonneg_left
          (add_le_add_right hz.2 x) (by norm_num)
        _ = _ := by rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have h : f ((2⁻¹ : ℝ) • (x + z)) ≤ c :=
      le_csSup ⟨_, hb⟩ ⟨_, ⟨smul_nonneg (by norm_num) hpos, hle⟩, rfl⟩
    rw [map_smul, smul_eq_mul, map_add] at h
    linarith
  have hp := DFunLike.congr_fun (posPart_add_negPart f) x
  have hm := DFunLike.congr_fun (posPart_sub_negPart f) x
  rw [add_apply] at hp
  rw [sub_apply] at hm
  change f⁺ x ≤ c
  linarith

/-- The order on the continuous bidual makes the canonical isometric
inclusion a lattice homomorphism. -/
theorem bidual_abs (x : X) :
    NormedSpace.inclusionInDoubleDual ℝ X |x| =
      |NormedSpace.inclusionInDoubleDual ℝ X x| := by
  apply dual_ext
  intro f hf
  let J := NormedSpace.inclusionInDoubleDual ℝ X
  have hu : f |x| ∈ upperBounds (J x '' Icc (-f) f) := by
    rintro _ ⟨g, hg, rfl⟩
    have hl : |g| ≤ f := abs_le'.mpr ⟨hg.2, neg_le.mp hg.1⟩
    exact (le_abs_self (g x)).trans ((abs_eval_le g x).trans (hl _ (abs_nonneg _)))
  obtain ⟨g, hg, h⟩ := F1.signed_dual f (dual_mono_iff.mpr hf) x
  have hmem : g ∈ Icc (-f) f := by
    have hl (y : X) (hy : 0 ≤ y) : |g y| ≤ f y := by
      simpa only [abs_of_nonneg hy] using h y
    exact ⟨fun y hy => (abs_le.mp (hl y hy)).1, fun y hy => (abs_le.mp (hl y hy)).2⟩
  have hn : f |x| ∈ J x '' Icc (-f) f := ⟨g, hmem, hg⟩
  rw [dual_abs_apply _ hf]
  exact le_antisymm (le_csSup ⟨_, hu⟩ hn) (csSup_le ⟨_, hn⟩ (fun _ hx => hu hx))

theorem bidual_abs_isometry (x : X) :
    NormedSpace.inclusionInDoubleDualLi ℝ |x| =
      |NormedSpace.inclusionInDoubleDualLi ℝ x| := bidual_abs x

end BL
