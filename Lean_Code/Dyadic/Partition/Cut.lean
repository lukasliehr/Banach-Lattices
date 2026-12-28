import Lean_Code.Dyadic.Partition.Steps
import Lean_Code.Core.Band

/-! # Inclusions into L¹ and restriction to a measurable subset -/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal
noncomputable section

namespace BL.Q8

section Inclusion

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

private def toOneFn (x : RealLp p) : RealLp 1 :=
  ((Lp.memLp x).mono_exponent (Fact.out : 1 ≤ p)).toLp _

private theorem toOneFn_ae (x : RealLp p) : ⇑(toOneFn p x) =ᵐ[volume] ⇑x :=
  MemLp.coeFn_toLp _

private theorem toOneFn_norm (x : RealLp p) : ‖toOneFn p x‖ ≤ ‖x‖ := by
  rw [toOneFn, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp x).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p) (Lp.memLp x).aestronglyMeasurable)

/-- The canonical contractive inclusion for the probability measure. -/
def toOne : RealLp p →L[ℝ] RealLp 1 :=
  LinearMap.mkContinuous
    ({ toFun := toOneFn p
       map_add' := by
         intro x y
         apply Lp.ext
         exact ((toOneFn_ae p (x+y)).trans (Lp.coeFn_add x y)).trans
           (((toOneFn_ae p x).symm.add (toOneFn_ae p y).symm).trans (Lp.coeFn_add _ _).symm)
       map_smul' := by
         intro c x
         apply Lp.ext
         refine ((toOneFn_ae p (c • x)).trans (Lp.coeFn_smul c x)).trans ?_
         refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
         filter_upwards [toOneFn_ae p x] with w hw
         simp only [Pi.smul_apply, hw] } : RealLp p →ₗ[ℝ] RealLp 1)
    1 (fun x => by rw [one_mul]; exact toOneFn_norm p x)

theorem toOne_ae (x : RealLp p) : ⇑(toOne p x) =ᵐ[volume] ⇑x := toOneFn_ae _ _
theorem toOne_norm (x : RealLp p) : ‖toOne p x‖ ≤ ‖x‖ := toOneFn_norm _ _
theorem toOne_contraction : ‖toOne p‖ ≤ 1 :=
  (toOne p).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact toOne_norm p x

theorem toOne_injective : Function.Injective (toOne p) := by
  intro x y he
  apply Lp.ext
  exact (toOne_ae p x).symm.trans (he.symm ▸ toOne_ae p y)

theorem toOne_abs (x : RealLp p) : toOne p |x| = |toOne p x| := by
  apply Lp.ext
  filter_upwards [toOne_ae p |x|, toOne_ae p x, Lp.coeFn_abs x, Lp.coeFn_abs (toOne p x)]
    with w ha hb hc hd
  rw [ha, hc, hd, hb]

theorem toOne_le_iff (x y : RealLp p) : toOne p x ≤ toOne p y ↔ x ≤ y := by
  rw [← Lp.coeFn_le, ← Lp.coeFn_le x y]
  constructor <;> intro h
  · filter_upwards [h, toOne_ae p x, toOne_ae p y] with w hw hx hy
    rwa [hx, hy] at hw
  · filter_upwards [h, toOne_ae p x, toOne_ae p y] with w hw hx hy
    rwa [hx, hy]

theorem toOne_dyadic (n : ℕ) (x : RealLp p) :
    toOne p (dyadicLp p n x) = dyadic n (toOne p x) := by
  apply Lp.ext
  exact ((toOne_ae p _).trans (dyadicLp_condExp p n x)).trans
    ((condExp_congr_ae (toOne_ae p x).symm).trans (dyadicLp_condExp 1 n (toOne p x)).symm)

theorem toOne_cellIndicator (c : Cell) :
    toOne p (cellIndicator p c) = cellIndicator 1 c := by
  apply Lp.ext
  exact ((toOne_ae p _).trans (cellIndicator_ae p c)).trans (cellIndicator_ae 1 c).symm

end Inclusion

section Cuts

variable {A : Set I} (h : MeasurableSet A)

private def cutFn (x : RealLp 1) : RealLp 1 :=
  ((Lp.memLp x).indicator h).toLp _

private theorem cutFn_ae (x : RealLp 1) :
    ⇑(cutFn h x) =ᵐ[volume] A.indicator (⇑x) := MemLp.coeFn_toLp _

private theorem cutFn_norm (x : RealLp 1) : ‖cutFn h x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutFn_ae h x] with w hw
  by_cases ha : w ∈ A <;> simp [hw, ha]

/-- Multiplication by the indicator of a measurable set. -/
def cut : RealLp 1 →L[ℝ] RealLp 1 :=
  LinearMap.mkContinuous
    ({ toFun := cutFn h
       map_add' := by
         intro x y
         apply Lp.ext
         filter_upwards [cutFn_ae h (x+y), Lp.coeFn_add (cutFn h x) (cutFn h y),
           Lp.coeFn_add x y, cutFn_ae h x, cutFn_ae h y] with w h₁ h₂ h₃ hx hy
         rw [h₁,h₂,Pi.add_apply,hx,hy]
         by_cases ha : w ∈ A
         · rw [indicator_of_mem ha, indicator_of_mem ha, indicator_of_mem ha, h₃]; rfl
         · simp [ha]
       map_smul' := by
         intro c x
         apply Lp.ext
         filter_upwards [cutFn_ae h (c • x), Lp.coeFn_smul c (cutFn h x), Lp.coeFn_smul c x,
           cutFn_ae h x] with w h₁ h₂ h₃ hx
         by_cases ha : w ∈ A <;> simp [h₁,h₂,h₃,hx,ha]
     } : RealLp 1 →ₗ[ℝ] RealLp 1)
    1 (fun x => by rw [one_mul]; exact cutFn_norm h x)

theorem cut_ae (x : RealLp 1) : ⇑(cut h x) =ᵐ[volume] A.indicator (⇑x) := cutFn_ae h x

theorem cut_norm (x : RealLp 1) : ‖cut h x‖ ≤ ‖x‖ := cutFn_norm h x

theorem cut_contraction : ‖cut h‖ ≤ 1 :=
  (cut h).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact cut_norm h x

theorem cut_band : IsBandProjection (cut h) := by
  constructor
  · intro x hx
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(Lp.coeFn_nonneg x).mpr hx, cut_ae h x] with w hw hcut
    rw [hcut]
    by_cases ha : w ∈ A <;> simp [ha, show 0 ≤ x w from hw]
  · intro x hx
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [(Lp.coeFn_nonneg x).mpr hx, cut_ae h x] with w hw hcut
    rw [hcut]
    by_cases ha : w ∈ A <;> simp [ha, show 0 ≤ x w from hw]
  · intro x
    apply Lp.ext
    filter_upwards [cut_ae h (cut h x), cut_ae h x] with w hw hx
    by_cases ha : w ∈ A <;> simp [hw, hx, ha]

theorem cut_abs (x : RealLp 1) : cut h |x| = |cut h x| := (cut_band h).map_abs x

theorem cut_abs_le (x : RealLp 1) : |cut h x| ≤ |x| := (cut_band h).abs_le x

theorem cut_compl (x : RealLp 1) : cut h.compl x = x - cut h x := by
  apply Lp.ext
  filter_upwards [cut_ae h.compl x, cut_ae h x, Lp.coeFn_sub x (cut h x)] with w h₁ h₂ h₃
  rw [h₃, Pi.sub_apply, h₂, h₁]
  by_cases ha : w ∈ A <;> simp [ha]

theorem cut_inter {B : Set I} (hB : MeasurableSet B) (x : RealLp 1) :
    cut h (cut hB x) = cut (h.inter hB) x := by
  apply Lp.ext
  filter_upwards [cut_ae h (cut hB x), cut_ae hB x, cut_ae (h.inter hB) x] with w h₁ h₂ h₃
  by_cases ha : w ∈ A <;> by_cases hb : w ∈ B <;> simp [h₁,h₂,h₃,ha,hb]

end Cuts
/-- Constant one and arbitrary measurable indicator vectors. -/
def oneLp (p : ℝ≥0∞) : RealLp p := Lp.const p (volume : Measure I) (1 : ℝ)
def indicLp (p : ℝ≥0∞) {A : Set I} (h : MeasurableSet A) : RealLp p :=
  indicatorConstLp p h (measure_ne_top volume A) (1 : ℝ)

theorem oneLp_ae (p : ℝ≥0∞) : ⇑(oneLp p) =ᵐ[volume] fun _ => (1 : ℝ) :=
  Lp.coeFn_const _ _ _

theorem indicLp_ae (p : ℝ≥0∞) {A : Set I} (h : MeasurableSet A) :
    ⇑(indicLp p h) =ᵐ[volume] A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn

theorem cut_one {A : Set I} (h : MeasurableSet A) : cut h (oneLp 1) = indicLp 1 h :=
  Lp.ext ((cut_ae h _).trans ((oneLp_ae 1).indicator.trans (indicLp_ae 1 h).symm))

end BL.Q8
