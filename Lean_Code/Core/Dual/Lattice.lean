import Lean_Code.Core.Dual.Defs
import Lean_Code.AM.Variation

/-! # The real dual is a Banach lattice -/

open Set
noncomputable section

namespace BL

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

namespace DualOrder

/-- The order interval formula furnishes a positive norm-preserving
majorant for the two signs of a functional. -/
def variation (f : StrongDual ℝ X) : StrongDual ℝ X := (dual_modulus f).choose

theorem variation_apply (f : StrongDual ℝ X) {x : X} (hx : 0 ≤ x) :
    variation f x = sSup (f '' Icc (-x) x) :=
  (dual_modulus f).choose_spec.2.1 x hx

theorem le_variation (f : StrongDual ℝ X) : f ≤ variation f := by
  intro x hx
  have h := (dual_modulus f).choose_spec.2.2.1 x
  rw [abs_of_nonneg hx] at h
  exact (le_abs_self _).trans h

theorem neg_le_variation (f : StrongDual ℝ X) : -f ≤ variation f := by
  intro x hx
  have h := (dual_modulus f).choose_spec.2.2.1 x
  rw [abs_of_nonneg hx] at h
  exact (neg_le_abs _).trans h

/-- An upper bound for both signs controls evaluation on the whole
order interval by decomposing a test vector into its two parts. -/
theorem variation_le {f g : StrongDual ℝ X} (h : f ≤ g) (h' : -f ≤ g) :
    variation f ≤ g := by
  have hg : Monotone g := by
    apply dual_mono_iff.mpr
    intro x hx
    exact (abs_nonneg (f x)).trans (abs_le'.mpr ⟨h x hx, h' x hx⟩)
  intro x hx
  rw [variation_apply f hx]
  apply csSup_le
  · exact ⟨f 0, 0, ⟨neg_nonpos.mpr hx, hx⟩, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyx : |y| ≤ x := abs_le'.mpr ⟨hy.2, neg_le.mp hy.1⟩
  calc
    f y = f y⁺ + (-f) y⁻ := by
      rw [neg_apply, ← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]
    _ ≤ g y⁺ + g y⁻ := add_le_add (h _ (posPart_nonneg _)) (h' _ (negPart_nonneg _))
    _ = g |y| := by rw [← map_add, posPart_add_negPart]
    _ ≤ g x := hg hyx

def join (f g : StrongDual ℝ X) : StrongDual ℝ X :=
  (2⁻¹ : ℝ) • (f + g + variation (f - g))

theorem join_apply (f g : StrongDual ℝ X) (x : X) :
    join f g x = (f x + g x + variation (f - g) x) / 2 := by
  simp only [join, smul_apply, smul_eq_mul, add_apply]
  ring

theorem le_join_left (f g : StrongDual ℝ X) : f ≤ join f g := by
  intro x hx
  rw [join_apply]
  have h := le_variation (f - g) x hx
  rw [sub_apply] at h
  linarith

theorem le_join_right (f g : StrongDual ℝ X) : g ≤ join f g := by
  intro x hx
  rw [join_apply]
  have h := neg_le_variation (f - g) x hx
  rw [neg_apply, sub_apply] at h
  linarith

theorem join_le {f g h : StrongDual ℝ X} (hf : f ≤ h) (hg : g ≤ h) : join f g ≤ h := by
  have hvar : variation (f - g) ≤ (h + h) - (f + g) := by
    apply variation_le
    · intro x hx
      simp only [sub_apply, add_apply]
      linarith [hf x hx]
    · intro x hx
      simp only [neg_apply, sub_apply, add_apply]
      linarith [hg x hx]
  intro x hx
  rw [join_apply]
  have hle := hvar x hx
  simp only [sub_apply, add_apply] at hle
  linarith

end DualOrder

scoped instance dualLattice : Lattice (StrongDual ℝ X) where
  __ := dualOrder
  sup := DualOrder.join
  le_sup_left := DualOrder.le_join_left
  le_sup_right := DualOrder.le_join_right
  sup_le _ _ _ := DualOrder.join_le
  inf f g := -DualOrder.join (-f) (-g)
  inf_le_left f g := neg_le.mp (DualOrder.le_join_left (-f) (-g))
  inf_le_right f g := neg_le.mp (DualOrder.le_join_right (-f) (-g))
  le_inf _ _ _ hf hg := le_neg.mp (DualOrder.join_le (neg_le_neg hf) (neg_le_neg hg))

theorem dual_abs_eq (f : StrongDual ℝ X) : |f| = DualOrder.variation f :=
  le_antisymm (abs_le'.mpr ⟨DualOrder.le_variation _, DualOrder.neg_le_variation _⟩)
    (DualOrder.variation_le (le_abs_self _) (neg_le_abs _))

theorem dual_abs_apply (f : StrongDual ℝ X) {x : X} (hx : 0 ≤ x) :
    |f| x = sSup (f '' Icc (-x) x) := by
  rw [dual_abs_eq, DualOrder.variation_apply _ hx]

theorem abs_eval_le (f : StrongDual ℝ X) (x : X) : |f x| ≤ |f| |x| := by
  rw [dual_abs_eq]
  exact (dual_modulus f).choose_spec.2.2.1 x

theorem dual_abs_norm (f : StrongDual ℝ X) : ‖|f|‖ = ‖f‖ := by
  rw [dual_abs_eq]
  exact (dual_modulus f).choose_spec.2.2.2

scoped instance dualSolid : HasSolidNorm (StrongDual ℝ X) where
  solid := by
    intro f g h
    apply f.opNorm_le_bound (norm_nonneg g)
    intro x
    rw [Real.norm_eq_abs]
    refine (abs_eval_le f x).trans ((h _ (abs_nonneg _)).trans ?_)
    rw [← dual_abs_norm g]
    exact F8.Rep.form_bound |g| x

end BL
