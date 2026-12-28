import Lean_Code.Dyadic.Space.Square
import Lean_Code.Dyadic.Partition.Hypotheses
import Lean_Code.Dyadic.Reflexive
import Lean_Code.Dyadic.Images

/-! # Weak convergence, reflexivity and continuity of cuts -/

open Filter Topology MeasureTheory Set
open scoped BL ENNReal
noncomputable section
namespace BL.Q8

theorem cut_norm_eq {A : Set unitInterval} (hA : MeasurableSet A) (x : IntegrableSpace) :
    ‖cut hA x‖ = ∫ t in A, ‖x t‖ ∂μI := by
  rw [L1.norm_eq_integral_norm, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [cut_ae hA x] with t ht
  by_cases h : t ∈ A <;> simp [h,ht]

namespace Spec
open Space
variable {P : Spec}

theorem weak_null (x : ℕ → P.Space) (hb : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C)
    (hn : CoordNull P.profile x) (f : StrongDual ℝ P.Space) :
    Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
  have ht := images P.profile x hb hn f (ContinuousLinearMap.id ℝ ℝ) monotone_id
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs, ContinuousLinearMap.id_apply] using ht)

theorem val_null (x : ℕ → P.Space) (hb : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C)
    (hn : CoordNull P.profile x) :
    Tendsto (fun n => ‖(x n).val‖) atTop (𝓝 0) := by
  have ht := images P.profile x hb hn (ContinuousLinearMap.id ℝ P.Space) (φ P) (φ_mono P)
  simpa only [ContinuousLinearMap.id_apply,φ_abs] using ht

theorem stable (hr : P.Regular) (T : P.Space →L[ℝ] P.Space)
    (x : ℕ → P.Space) (hb : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) (hn : CoordNull P.profile x) :
    CoordNull P.profile (T ∘ x) := by
  have ht := images P.profile x hb hn T (φ P) (φ_mono P)
  simp only [φ_abs] at ht
  obtain ⟨C,hC⟩ := hb
  exact hr _ ⟨_,fun i => T.le_opNorm_of_le (hC i)⟩ ht

theorem null_test (hr : P.Regular) : NullTest (φ P) := by
  intro x hx hb hn
  simp only [φ_eq _ (hx _)] at hn
  exact weak_null x hb (hr x hb hn)

theorem reflexive_space (h : P.SquareBound) (hr : P.Regular)
    (ht : UniformTail (oneVector h) (φ P)) : Reflexive P.Space :=
  reflexive (unit_nonneg h) (φ_pos P) (lift_unit h) (null_test hr) (subsum hr) ht


theorem small_cuts (hr : P.Regular) : SmallCuts (toL1 P) := by
  intro x ε hε
  by_contra hn
  push Not at hn
  choose A hA hm y he hy using fun n : ℕ =>
    hn (1/((n:ℝ)+1)) (by positivity)
  have ht : Tendsto (fun n => μI.real (A n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) (fun n => (hm n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (μI ∘ A) atTop (𝓝 0) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μI _),
      ENNReal.ofReal_zero,Function.comp_def] using ENNReal.tendsto_ofReal ht
  have hxy (n) : |y n| ≤ |x| := by
    rw [Space.le_iff, val_abs, val_abs]
    change |toL1 P (y n)| ≤ _
    rw [he n]
    exact cut_abs_le _ _
  have hv : Tendsto (fun n => ‖(y n).val‖) atTop (𝓝 0) := by
    have hu := (L1.integrable_coeFn x.val).norm.tendsto_setIntegral_nhds_zero ht'
    refine hu.congr' (Eventually.of_forall fun n => ?_)
    change _ = ‖toL1 P (y n)‖
    rw [he n, cut_norm_eq]
    rfl
  obtain ⟨i,hi⟩ := ((dominated hr y x hxy hv).eventually_lt_const hε).exists
  exact hi.not_ge (hy i)

end Spec
end BL.Q8
