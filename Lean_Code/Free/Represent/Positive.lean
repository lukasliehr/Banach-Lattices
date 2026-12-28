import Lean_Code.Free.Represent.Cut

/-!
# Choosing a lattice homomorphism

An L¹ norm realization of the absolute seminorm can be made positive by
taking the modulus on the cone and extending by differences. The identity
for both signs then proves preservation of modulus on every vector.
-/

open Filter MeasureTheory

namespace BL.F8.Rep

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem norm_add_pos {a b : Lp ℝ 1 μ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖a + b‖ = ‖a‖ + ‖b‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    ← integral_add (L1.integrable_coeFn a).norm (L1.integrable_coeFn b).norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add a b, (Lp.coeFn_nonneg _).mpr ha, (Lp.coeFn_nonneg _).mpr hb]
    with p hp h₁ h₂
  change (0 : ℝ) ≤ a p at h₁
  change (0 : ℝ) ≤ b p at h₂
  simp only [hp, Pi.add_apply, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂,
    Real.norm_of_nonneg (add_nonneg h₁ h₂)]

private theorem strict_norm {a b : Lp ℝ 1 μ} (ha : 0 ≤ a) (hab : a ≤ b)
    (he : ‖a‖ = ‖b‖) : a = b := by
  have hn := norm_add_pos (sub_nonneg.mpr hab) ha
  rw [sub_add_cancel, he] at hn
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith : ‖b - a‖ = 0))).symm

private theorem signs {a b : Lp ℝ 1 μ} (h : |a+b| = |a-b|) :
    abs (|a|-|b|) = |a|+|b| := by
  have hp : ∀ᵐ x ∂μ, |a x + b x| = |a x - b x| := by
    filter_upwards [Lp.coeFn_abs (a+b), Lp.coeFn_abs (a-b), Lp.coeFn_add a b, Lp.coeFn_sub a b]
      with x ha hb h₁ h₂
    simp only [h, h₁, h₂, Pi.add_apply, Pi.sub_apply] at ha hb
    exact ha.symm.trans hb
  apply Lp.ext
  filter_upwards [hp, Lp.coeFn_abs (|a|-|b|), Lp.coeFn_add |a| |b|, Lp.coeFn_sub |a| |b|,
    Lp.coeFn_abs a, Lp.coeFn_abs b] with x hx h1 h2 h3 ha hb
  have hs : (a x + b x) ^ 2 = (a x - b x) ^ 2 := by rw [← sq_abs, hx, sq_abs]
  have hz : a x * b x = 0 := by nlinarith
  simp only [h1, h2, h3, Pi.add_apply, Pi.sub_apply, ha, hb]
  rcases mul_eq_zero.mp hz with h₀ | h₀ <;> simp [h₀]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X]

theorem make_positive (f : Form X) (Q : X →L[ℝ] Lp ℝ 1 μ) (hn : ∀ x, ‖Q x‖ = f |x|) :
    ∃ T : X →L[ℝ] Lp ℝ 1 μ, (∀ x, T |x| = |T x|) ∧ ∀ x, ‖T x‖ = f |x| := by
  have ha (x y : X) (hx : 0 ≤ x) (hy : 0 ≤ y) : |Q (x+y)| = |Q x| + |Q y| := by
    apply strict_norm (abs_nonneg _) (by rw [map_add]; exact abs_add_le _ _)
    rw [norm_add_pos (abs_nonneg _) (abs_nonneg _)]
    simp only [norm_abs_eq_norm, hn, abs_of_nonneg (add_nonneg hx hy),
      abs_of_nonneg hx, abs_of_nonneg hy]
    exact map_add f x y
  let T : X →+ Lp ℝ 1 μ := {
    toFun := fun x => |Q x⁺| - |Q x⁻|
    map_zero' := by simp
    map_add' := by
      intro x y
      have e : (x+y)⁺ + (x⁻ + y⁻) = (x+y)⁻ + (x⁺ + y⁺) := by
        have h : (x+y)⁺ - (x+y)⁻ = (x⁺ + y⁺) - (x⁻ + y⁻) := by
          rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart, posPart_sub_negPart]
        exact sub_eq_sub_iff_add_eq_add.mp h |>.trans (add_comm _ _)
      have hh := congrArg (fun z => |Q z|) e
      rw [ha _ _ (posPart_nonneg _) (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
        ha _ _ (negPart_nonneg _) (add_nonneg (posPart_nonneg _) (posPart_nonneg _)),
        ha _ _ (negPart_nonneg _) (negPart_nonneg _),
        ha _ _ (posPart_nonneg _) (posPart_nonneg _)] at hh
      rw [← add_sub_add_comm, sub_eq_sub_iff_add_eq_add, add_comm _ |Q (x+y)⁻|]
      exact hh }
  have hpos (x : X) (hx : 0 ≤ x) : T x = |Q x| := by
    change |Q x⁺| - |Q x⁻| = _
    rw [posPart_of_nonneg hx, negPart_of_nonneg hx, map_zero, abs_zero, sub_zero]
  have hab (x : X) : T |x| = |T x| := by
    have h : |Q x⁺ + Q x⁻| = |Q x⁺ - Q x⁻| := by
      rw [← map_add, ← map_sub, posPart_add_negPart, posPart_sub_negPart]
      symm
      refine strict_norm (abs_nonneg _) ?_ ?_
      · conv_lhs => rw [← posPart_sub_negPart x, map_sub, sub_eq_add_neg]
        rw [← posPart_add_negPart x, ha _ _ (posPart_nonneg _) (negPart_nonneg _)]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      · simp only [norm_abs_eq_norm, hn, abs_abs]
    have h' := (ha _ _ (posPart_nonneg x) (negPart_nonneg x)).trans (signs h).symm
    rw [posPart_add_negPart] at h'
    rw [hpos _ (abs_nonneg _)]
    exact h'
  have hnorm (x : X) : ‖T x‖ = f |x| := by
    rw [← norm_abs_eq_norm, ← hab, hpos _ (abs_nonneg _), norm_abs_eq_norm, hn, abs_abs]
  have hc : Continuous T :=
    AddMonoidHomClass.continuous_of_bound T ‖f‖ (fun x => (hnorm x).trans_le (form_bound f x))
  exact ⟨T.toRealLinearMap hc, hab, hnorm⟩

end BL.F8.Rep
