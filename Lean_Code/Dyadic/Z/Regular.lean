import Lean_Code.Dyadic.Z.Regular.Power
import Lean_Code.Dyadic.Space.Square

/-! # Coordinate regularity and a uniform first-moment tail bound -/

open Filter MeasureTheory Topology
open scoped BL
noncomputable section

namespace BL.Q6
open BL.Q8 BL.Q8.Spec BL.Q8.Spec.Space

variable {P : Spec}
    (he : ∀ k (x : P.Space), HasPower (power k) x.val ∧
      (∫ t, ‖x.val t‖ ^ power k ∂μI) ≤ (2 * ‖x‖ / mesh k) ^ power k)

include he

private theorem bounded_moment (k : ℕ) {x : P.Space} {M : ℝ} (hb : ‖x‖ ≤ M) :
    (∫ t, ‖x.val t‖ ^ power k ∂μI) ≤ (2 * M / mesh k) ^ power k := by
  refine (he k x).2.trans (Real.rpow_le_rpow ?_ ?_ (power_pos _).le)
  · exact div_nonneg (by positivity) (mesh_pos _).le
  · exact div_le_div_of_nonneg_right (by linarith) (mesh_pos _).le

theorem z_regular (hb : ∀ c : Cell, ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : P.Space,
    x.b c ≤ C * (∫ t, ‖x.val t‖ ^ power k ∂μI) ^ (1 / power k) ∨ x.b c = ‖x.val‖) :
    P.Regular := by
  rintro x ⟨M,hM⟩ ht c
  obtain ⟨k,C,hC,hc⟩ := hb c
  have hn := MomentLimit.tendsto (power_one k) (power_lt k) (fun i => (x i).val)
    (fun i => (he k (x i)).1) (fun i => (he (k+1) (x i)).1)
    (fun i => bounded_moment he (k+1) (hM i)) ht
  have hp : 0 < 1 / power k := one_div_pos.mpr (power_pos k)
  have he' : Tendsto (fun i =>
      C * (∫ t, ‖(x i).val t‖ ^ power k ∂μI) ^ (1 / power k) + ‖(x i).val‖) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne',mul_zero,add_zero] using
      ((hn.rpow_const (Or.inr hp.le)).const_mul C).add ht
  apply squeeze_zero (fun i => (x i).b_nn c) _ he'
  intro i
  rcases hc (x i) with h | h
  · exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hnn : 0 ≤ ∫ t, ‖(x i).val t‖ ^ power k ∂μI :=
      integral_nonneg (fun _ => by positivity)
    exact h.le.trans (le_add_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hnn _)))

omit he in
private theorem surplus_le {p R : ℝ} (hp : 1 < p) (hR : 0 < R) (u : ℝ) :
    ‖max (u - R) 0‖ ≤ R ^ (-(p-1)) * ‖u‖ ^ p := by
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  rcases le_total R u with h | h
  · have hle : R ≤ ‖u‖ := h.trans (le_abs_self _)
    have hh := MomentLimit.high hp hR hle
    rw [Real.rpow_one] at hh
    exact (max_le ((sub_le_self _ hR.le).trans (le_abs_self u)) (abs_nonneg _)).trans hh
  · rw [max_eq_right (sub_nonpos.mpr h)]
    positivity

omit he in
private theorem surplus_integral {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    {x : IntegrableSpace} (hx : HasPower p x) :
    ‖(x - R • oneLp 1)⁺‖ ≤ R ^ (-(p-1)) * ∫ t, ‖x t‖ ^ p ∂μI := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  apply integral_mono_ae (L1.integrable_coeFn _).norm
    ((MomentLimit.integrable (zero_lt_one.trans hp).le hx).const_mul _)
  filter_upwards [Lp.coeFn_sup (x - R • oneLp 1) (0 : IntegrableSpace),
    Lp.coeFn_zero ℝ 1 μI,Lp.coeFn_sub x (R • oneLp 1),Lp.coeFn_smul R (oneLp 1),oneLp_ae 1]
    with t hm hz hs hu ht
  change ‖((x - R • oneLp 1) ⊔ (0 : IntegrableSpace)) t‖ ≤ _
  rw [hm,Pi.sup_apply,hz,hs,Pi.sub_apply,hu,Pi.smul_apply,ht,smul_eq_mul,mul_one]
  exact surplus_le hp hR _

omit he in
/-- The first exponent, strictly larger than one, controls the surplus
at every larger cutoff uniformly on the unit ball. -/
theorem z_tail (h : P.SquareBound) (he : ∀ k (x : P.Space), HasPower (power k) x.val ∧
    (∫ t, ‖x.val t‖ ^ power k ∂μI) ≤ (2 * ‖x‖ / mesh k) ^ power k) :
    UniformTail (oneVector h) (Spec.Space.φ P) := by
  intro ε hε
  obtain ⟨R,hR,ht⟩ := MomentLimit.choose_threshold (power_one 0)
    ((2 * 1 / mesh 0) ^ power 0) hε
  refine ⟨R,hR.le,?_⟩
  intro x _ hx
  rw [φ_eq _ (posPart_nonneg _),val_posPart,val_sub,val_smul,unit_val]
  exact (surplus_integral (power_one 0) hR (he 0 x).1).trans
    ((mul_le_mul_of_nonneg_left (bounded_moment he 0 hx) (Real.rpow_nonneg hR.le _)).trans ht.le)

end BL.Q6
