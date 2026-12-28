import Lean_Code.Dyadic.Inessential
import Lean_Code.Dyadic.Space.Consequences

/-! # The stage assumptions and order truncation on the unit ball -/

open Filter Topology MeasureTheory
open scoped BL ENNReal
noncomputable section
namespace BL.Q3
open BL.Q8 BL.Q8.Spec BL.Q8.Spec.Space

variable {P : Spec}

def StageTail (h : P.SquareBound) (H M : ℕ → ℝ) : Prop :=
  ∀ k x, 0 ≤ x → ‖x‖ ≤ 1 → φ P ((x - M k • oneVector h)⁺) ≤ 2 / H k

def thinDensity (m : ℕ → ℕ) (k : ℕ) := (1 / ((k:ℝ)+2)) ^ m k

def StageThin (h : P.SquareBound) (H : ℕ → ℝ) (m l : ℕ → ℕ) : Prop :=
  ∀ (A : ℕ → Set unitInterval) (hA : ∀ k, MeasurableSet (A k)),
    (∀ k (i : Node (l k)), μI.real (A k ∩ region ⟨l k,i⟩) ≤
      thinDensity m k * μI.real (region ⟨l k,i⟩)) →
    TestSeq P.profile (fun k =>
      (thinDensity m k * H k)⁻¹ • embed h (indicLp 2 (hA k)))

namespace Weak

theorem sq_unit : ‖oneLp 2‖ = 1 := by
  rw [oneLp,Lp.norm_const _ _ _ (by norm_num)]
  simp

/-- Truncate the modulus at the stage height and lift the bounded piece
to an L² vector, retaining the pointwise bound on a representative. -/
theorem clip (h : P.SquareBound) {H M : ℕ → ℝ} (hM : ∀ k, 0 < M k)
    (htail : StageTail h H M) (k : ℕ) (x : P.Space) (hx : ‖x‖ ≤ 1) :
    ∃ y : SquareSpace, ‖y‖ ≤ M k ∧ (∀ᵐ t ∂μI, ‖y t‖ ≤ M k) ∧
      ‖x - embed h y‖ ≤ 1 ∧ ‖(x - embed h y).val‖ ≤ 2 / H k := by
  let a := M k • oneVector h
  let b := (|x|-a)⁺
  have ha : 0 ≤ a := smul_nonneg (hM k).le (unit_nonneg h)
  have hb : 0 ≤ b := posPart_nonneg _
  have hb' : b ≤ |x| := sup_le (sub_le_self _ ha) (abs_nonneg _)
  have hsum : |x| ≤ a + b := sub_le_iff_le_add'.mp (le_posPart _)
  obtain ⟨z,hz,hrest⟩ := BL.split_abs ha hb hsum
  have hmaj : |z.val| ≤ |toOne 2 (M k • oneLp 2)| := by
    change |z| ≤ |embed h (M k • oneLp 2)|
    rw [map_smul]
    exact hz.trans (le_abs_self a)
  obtain ⟨y,hy,hy'⟩ := square_lift hmaj
  have hzy : embed h y = z := Space.ext hy'
  refine ⟨y,?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (hM k).le,sq_unit,mul_one] at hy
    exact hy
  · have hm : |toOne 2 y| ≤ M k • oneLp 1 := by
      rw [hy']
      change |z.val| ≤ _
      have h' : (|z|).val ≤ (M k • oneVector h).val := hz
      rwa [val_abs,val_smul,unit_val] at h'
    filter_upwards [(Lp.coeFn_le _ _).mpr hm, Lp.coeFn_abs (toOne 2 y),
      toOne_ae 2 y, Lp.coeFn_smul (M k) (oneLp 1), oneLp_ae 1] with t ht ht₁ ht₂ ht₃ ht₄
    simpa only [Real.norm_eq_abs,ht₁,ht₂,ht₃,Pi.smul_apply,ht₄,smul_eq_mul,mul_one] using ht
  · rw [hzy]
    exact (norm_le_norm_of_abs_le_abs (hrest.trans hb')).trans hx
  · rw [hzy,← φ_abs]
    exact (φ_mono P hrest).trans
      (htail k |x| (abs_nonneg _) ((norm_abs_eq_norm _).le.trans hx))


theorem clip_uniform (h : P.SquareBound) (hr : P.Regular) {H M : ℕ → ℝ}
    (hHlim : Tendsto H atTop atTop) (hM : ∀ k, 0 < M k) (htail : StageTail h H M)
    (T : P.Space →L[ℝ] P.Space) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : P.Space, ‖x‖ ≤ 1 →
      ∃ y : SquareSpace, (∀ᵐ t ∂μI, ‖y t‖ ≤ R) ∧ ‖(T (x - embed h y)).val‖ ≤ ε := by
  by_contra! hfail
  choose x hx hbad using fun k => hfail (M k) (hM k)
  choose y _ hy ha hb using fun k => clip h hM htail k (x k) (hx k)
  let z (k : ℕ) := x k - embed h (y k)
  have hz : ∃ C : ℝ, ∀ k, ‖z k‖ ≤ C := ⟨1,ha⟩
  have ht : Tendsto (fun k => ‖(z k).val‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) hb ?_
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hHlim).const_mul (2:ℝ)
  have hsmall := images P.profile z hz (hr _ hz ht) T (φ P) (φ_mono P)
  obtain ⟨k,hk⟩ := (hsmall.eventually_lt_const hε).exists
  rw [φ_abs] at hk
  exact hk.not_ge (hbad k (y k) (hy k)).le

end Weak
end BL.Q3
end
