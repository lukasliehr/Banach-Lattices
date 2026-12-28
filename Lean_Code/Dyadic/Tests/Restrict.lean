import Lean_Code.Dyadic.Tests.Defs

/-! # Restriction of long averages and stability of test sequences -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8

/-- Coordinatewise multiplication on the finite-support vector space. -/
def mask (a : ℕ → ℝ) : Vec →ₗ[ℝ] Vec :=
  Finsupp.linearCombination ℝ (fun i => a i • unit i)

theorem mask_apply (a : ℕ → ℝ) (x : Vec) (k : ℕ) : mask a x k = a k * x k := by
  rw [mask,Finsupp.linearCombination_apply,Finsupp.sum_apply]
  by_cases hk : k ∈ x.support
  · rw [Finsupp.sum, sum_eq_single_of_mem k hk]
    · simp [unit,mul_comm]
    · exact fun i _ hi => by simp [unit,Finsupp.single_eq_of_ne hi.symm]
  · have hh : x k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [hh,mul_zero,Finsupp.sum]
    exact sum_eq_zero fun i hi => by
      have he : k ≠ i := ne_of_mem_of_not_mem hi hk |>.symm
      simp [unit, Finsupp.single_eq_of_ne he]

theorem mask_support (a : ℕ → ℝ) (x : Vec) : (mask a x).support ⊆ x.support := by
  intro i hi
  rw [Finsupp.mem_support_iff,mask_apply] at hi
  exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)

theorem Average.restrict {v : Vec} {r : ℕ} {C : ℝ} (h : Average v r C)
    {q : Vec} (hq : 0 ≤ q) (hle : q ≤ v) : Average q r C := by
  let a := fun i => q i / v i
  have hv := h.positive
  have ha (i : ℕ) : 0 ≤ a i ∧ a i ≤ 1 := by
    refine ⟨div_nonneg (hq i) (hv i),?_⟩
    rcases (show 0 ≤ v i from hv i).eq_or_lt with he | hp
    · simp [a,← he]
    · exact (div_le_one hp).mpr (hle i)
  have he : mask a v = q := by
    ext i
    rw [mask_apply]
    by_cases hz : v i = 0
    · rw [hz,mul_zero]
      exact le_antisymm (hq i) ((hle i).trans hz.le)
    · exact div_mul_cancel₀ _ hz
  obtain ⟨hr,y,hy,hg,heq⟩ := h
  refine ⟨hr,fun i => mask a (y i),?_,?_,?_⟩
  · exact fun i hi j hj hij => (hy i hi j hj hij).subset (mask_support ..) (mask_support ..)
  · intro i hi
    have hu : 0 ≤ mask a (y i) := by
      intro k
      rw [mask_apply]
      exact mul_nonneg (ha k).1 ((hg i hi).1 k)
    have hle' : mask a (y i) ≤ y i := by
      intro k
      rw [mask_apply]
      exact mul_le_of_le_one_left ((hg i hi).1 k) (ha k).2
    exact ⟨hu,(gauge_mono hu hle').trans (hg i hi).2⟩
  · calc
      _ = mask a v := he.symm
      _ = _ := by rw [heq,map_smul,map_sum]

/-- Approximation errors do not increase when the target is decreased.
Clipping also confines the approximant to the new target's support. -/
theorem Average.clip {v x y : Vec} {r : ℕ} {C : ℝ} (h : Average v r C)
    (hy : 0 ≤ y) (hle : y ≤ x) :
    ∃ z, Average z r C ∧ z.support ⊆ y.support ∧ gauge (y-z) ≤ gauge (x-v) := by
  have hz : 0 ≤ y ⊓ v := le_inf hy h.positive
  refine ⟨y ⊓ v,h.restrict hz inf_le_right,?_,gauge_solid ?_⟩
  · intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro he
    exact hi (le_antisymm (le_trans (show (y ⊓ v) i ≤ y i from inf_le_left) he.le) (hz i))
  · intro i
    change |y i - min (y i) (v i)| ≤ |x i - v i|
    have h' : y i ≤ x i := hle i
    rcases le_total (y i) (v i) with h | h
    · rw [min_eq_left h,sub_self,abs_zero]
      exact abs_nonneg _
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (sub_le_sub_right h' _).trans (le_abs_self _)

end BL.Q8

namespace BL.Q3
open BL.Q8
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {P : Profile X} {x y : ℕ → X}

theorem TestSeq.subseq (h : TestSeq P x) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    TestSeq P (x ∘ g) := by
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨C,hC,havg⟩ := h.average
  exact ⟨⟨M,fun i => hM (g i)⟩,fun c => (h.null c).comp hg,
    C,hC,fun k ε hε => hg.eventually (havg k ε hε)⟩

theorem TestSeq.mono (h : TestSeq P x) (hxy : ∀ i c, P.b (y i) c ≤ P.b (x i) c) :
    TestSeq P y := by
  have he (i) (c) : |P.b (y i) c| ≤ |P.b (x i) c| := by
    rw [abs_of_nonneg (P.nonneg _ _), abs_of_nonneg (P.nonneg _ _)]
    exact hxy i c
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨C,hC,havg⟩ := h.average
  refine ⟨⟨M,fun i => P.norm_le fun s => (test_mono Subset.rfl (fun c _ => he i c)).trans
    ((P.test_le _ s).trans (hM i))⟩,?_,C,hC,?_⟩
  · intro c
    exact squeeze_zero (fun i => P.nonneg _ _) (fun i => hxy i c) (h.null c)
  · intro k ε hε
    filter_upwards [havg k ε hε] with i hi
    intro s
    obtain ⟨r,v,hr,hv,he'⟩ := hi s
    obtain ⟨z,hz,_,hsmall⟩ := hv.clip (W_nonneg s (P.b (y i)))
      (W_mono Subset.rfl (fun c _ => he i c))
    exact ⟨r,z,hr,hz,hsmall.trans he'⟩


namespace K

variable {A B : X →L[ℝ] X}

theorem add (hA : K P A) (hB : K P B) : K P (A + B) := by
  intro x hx
  have ht := (hA x hx).add (hB x hx)
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) ht

theorem neg (hA : K P A) : K P (-A) := by
  intro x hx
  simpa only [neg_apply,norm_neg] using hA x hx

theorem sub (hA : K P A) (hB : K P B) : K P (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem left (A : X →L[ℝ] X) (hB : K P B) : K P (A.comp B) := by
  intro x hx
  have ht := (hB x hx).const_mul ‖A‖
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => A.le_opNorm _) ht

theorem right (hA : K P A) (hB : ∀ x c, P.b (B x) c ≤ P.b x c) : K P (A.comp B) :=
  fun x hx => hA (B ∘ x) (hx.mono fun i c => hB (x i) c)

theorem right_of_diff (hA : K P A) {Q : X →L[ℝ] X} (hB : ∀ x c, P.b (B x) c ≤ P.b x c)
    (hQ : K P (B - Q)) : K P (A.comp Q) := by
  have he : A.comp Q = A.comp B - A.comp (B-Q) := by
    ext x
    change A (Q x) = A (B x) - A (B x - Q x)
    rw [map_sub,sub_sub_cancel]
  rw [he]
  exact (hA.right hB).sub (left _ hQ)

end K

end BL.Q3
end
