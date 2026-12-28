import Lean_Code.Dyadic.Weak.Detect
import Lean_Code.Dyadic.Mass.Selection

/-! # From long-average tests to weakly null sequences

The number of probes at a stage is chosen above the square of the product
of the truncation level and the stage height. Near orthogonality then
suffices to bound the sum on the whole unit ball of the first space.
-/

open Filter Topology MeasureTheory Finset
open scoped BL ENNReal
noncomputable section
namespace BL.Q3
open BL.Q8 BL.Q8.Spec BL.Q8.Spec.Space

namespace Weak

variable {P : Spec} {H M : ℕ → ℝ} {m : ℕ → ℕ}

private theorem lower_bound (h : P.SquareBound) (hH : ∀ k, 0 < H k)
    (hM : ∀ k, 0 < M k) (hm : ∀ k, 0 < m k)
    (hm' : ∀ k, (M k * H k)^2 ≤ (m k : ℝ)) (htail : StageTail h H M)
    (T : P.Space →L[ℝ] P.Space) {a c : ℝ} (ha : 0 < a)
    (g : ℕ → Probe) (hg : ∀ i, ‖g i‖ ≤ 2)
    (k : ℕ) (A : Set unitInterval) (hA : MeasurableSet A)
    (hsize : c * thinDensity m k ≤ μI.real A)
    (s : Finset ℕ) (hs : s.card = m k)
    (hnear : ∀ i ∈ s, ∀ j ∈ s, i < j → Near g i j)
    (htest : ∀ i ∈ s, a * μI.real A ≤ g i (T (embed h (indicLp 2 hA))).val) :
    a*c/7 ≤ ‖T ((thinDensity m k * H k)⁻¹ • embed h (indicLp 2 hA))‖ := by
  let δ := thinDensity m k
  let z := embed h (indicLp 2 hA)
  let y := (δ * H k)⁻¹ • z
  let G := ∑ i ∈ s, g i
  have hd : 0 < δ := by unfold δ thinDensity; positivity
  have hH' := hH k
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast hs.symm ▸ hm k
  have he : z = (δ * H k) • y := (smul_inv_smul₀ (by positivity : δ * H k ≠ 0) z).symm
  have hlow : s.card * (a * (c * δ)) ≤ G (T z).val := by
    refine le_trans (b := ∑ _i ∈ s, a * μI.real A) ?_ ?_
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize ha.le) hcard.le
    · unfold G
      rw [_root_.sum_apply]
      exact sum_le_sum htest
  have hupper : G (T y).val ≤ 7 * s.card / H k * ‖T y‖ :=
    dualBound h hH hM htail k hg s hnear (by rw [hs]; exact hm' k) (T y)
  rw [he,map_smul,val_smul,map_smul,smul_eq_mul] at hlow
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 7) hcard) hd)
  calc
    _ = s.card * (a * (c * δ)) := by ring
    _ ≤ _ := hlow
    _ ≤ δ * H k * (7 * s.card / H k * ‖T y‖) :=
      mul_le_mul_of_nonneg_left hupper (mul_pos hd hH').le
    _ = 7 * s.card * δ * ‖T y‖ := by
      rw [← mul_assoc, mul_assoc δ, mul_div_cancel₀ _ hH'.ne',mul_comm δ]

theorem toL1 (h : P.SquareBound) (hr : P.Regular) (H M : ℕ → ℝ) (m l : ℕ → ℕ)
    (hH : ∀ k, 0 < H k) (hHlim : Tendsto H atTop atTop)
    (hM : ∀ k, 0 < M k) (hm : ∀ k, 0 < m k)
    (hm' : ∀ k, (M k * H k)^2 ≤ (m k : ℝ))
    (htail : StageTail h H M) (hthin : StageThin h H m l)
    (T : P.Space →L[ℝ] P.Space) (hT : K P.profile T) (x : ℕ → P.Space)
    (hb : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C)
    (hw : ∀ f : P.Space →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(T (x n)).val‖) atTop (𝓝 0) := by
  by_contra hbad
  obtain ⟨g,B,a,hnull,hg,hB,hmeasure,ha,htest⟩ :=
    detected h hr hHlim hM htail T x hb hw hbad
  obtain ⟨c,hc,hsel⟩ := thin_selection B hB hmeasure (Near g) (near_eventually hnull) m l hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsel
  have pick (k : ℕ) : ∃ A : Set unitInterval, MeasurableSet A ∧
      (∀ i : Node (l k), μI.real (A ∩ region ⟨l k,i⟩) ≤
        thinDensity m k * μI.real (region ⟨l k,i⟩)) ∧
      (N ≤ k → c * thinDensity m k ≤ μI.real A ∧ ∃ s : Finset ℕ,
        s.card = m k ∧ (∀ i ∈ s, A ⊆ B i) ∧ (∀ i ∈ s, ∀ j ∈ s, i < j → Near g i j)) := by
    by_cases hn : N ≤ k
    · obtain ⟨A,s,hA,hsize,hcell,hs,hsub,hnear⟩ := hN k hn
      exact ⟨A,hA,hcell,fun _ => ⟨hsize,s,hs,hsub,hnear⟩⟩
    · refine ⟨∅,MeasurableSet.empty,?_,fun h => (hn h).elim⟩
      intro i
      rw [Set.empty_inter,measureReal_empty]
      exact mul_nonneg (by unfold thinDensity; positivity) measureReal_nonneg
  choose A hA hcell hsel' using pick
  have ht := hT _ (hthin A hA hcell)
  obtain ⟨k,hk,hsmall⟩ := ((eventually_ge_atTop N).and
    (ht.eventually_lt_const (by positivity : 0 < a*c/7))).exists
  obtain ⟨hsize,s,hs,hsub,hnear⟩ := hsel' k hk
  exact hsmall.not_ge (lower_bound h hH hM hm hm' htail T ha g hg k _ (hA k) hsize
    s hs hnear (fun i hi => htest i _ _ (hsub i hi)))

end Weak

/-- Abstract weak-null criterion for the first norm. -/
theorem weak {P : Spec} (h : P.SquareBound) (hr : P.Regular) (H M : ℕ → ℝ) (m l : ℕ → ℕ)
    (hH : ∀ k, 0 < H k) (hHlim : Tendsto H atTop atTop)
    (hM : ∀ k, 0 < M k) (hm : ∀ k, 0 < m k)
    (hm' : ∀ k, (M k * H k)^2 ≤ (m k : ℝ))
    (htail : StageTail h H M) (hthin : StageThin h H m l) :
    WeakTest P.profile := by
  intro T hT x hb hw
  obtain ⟨C,hC⟩ := hb
  exact hr _ ⟨_,fun i => T.le_opNorm_of_le (hC i)⟩
    (Weak.toL1 h hr H M m l hH hHlim hM hm hm' htail hthin T hT x ⟨C,hC⟩ hw)

end BL.Q3
end
