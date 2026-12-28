import Mathlib

/-!
# Constant-one p-convexity

Use finite maxima of norming linear tests. The exponent is allowed to be
infinite. In a Banach lattice the directed supremum of these maxima is the
continuous homogeneous evaluation of the scalar p-norm.
-/

open scoped ENNReal
namespace BL.F1

def PConvex (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] : Prop :=
  ∀ n k : ℕ, ∀ (hk : 0 < k) (v : Fin n → X) (a : Fin k → Fin n → ℝ),
    (∀ j (t : Fin n → ℝ), |a j ⬝ᵥ t| ≤ ‖WithLp.toLp p t‖) →
    ‖Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
      (fun j => |∑ i, a j i • v i|)‖ ≤ ‖WithLp.toLp p (fun i => ‖v i‖)‖

theorem scalar_mono (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (x y : Fin n → ℝ)
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) :
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp p y‖ := by
  by_cases hp : p = ∞
  · subst p
    rw [PiLp.norm_toLp, PiLp.norm_toLp]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => (h i).trans (norm_le_pi_norm y i)
  have ht := p.toReal_pos_iff_ne_top.mpr hp
  rw [PiLp.norm_eq_sum ht, PiLp.norm_eq_sum ht]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) ht.le

theorem pConvex_real (p : ℝ≥0∞) [Fact (1 ≤ p)] : PConvex p ℝ := by
  intro n k hk v a h
  rw [Real.norm_eq_abs]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  rw [abs_of_nonneg ((abs_nonneg _).trans (Finset.le_sup' (fun j => |∑ i, a j i • v i|) hne.choose_spec))]
  apply Finset.sup'_le
  intro j _
  exact (h j v).trans (scalar_mono _ _ _ (by simp))

theorem pConvex_of_embedding {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y]
    (J : X →ₗᵢ[ℝ] Y) (hJ : ∀ x, J |x| = |J x|) (hY : PConvex p Y) :
    PConvex p X := by
  intro n k hk v a h
  have hs (x y : X) : J (x ⊔ y) = J x ⊔ J y := by
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ,
      sup_eq_half_smul_add_add_abs_sub' ℝ, map_smul, map_add, hJ, map_sub, map_add]
  rw [← J.norm_map, Finset.apply_sup'_eq_sup'_comp _ J hs]
  simpa only [Function.comp_def, map_sum, map_smul, hJ, LinearIsometry.norm_map] using
    hY n k hk (fun i => J (v i)) a h

end BL.F1

