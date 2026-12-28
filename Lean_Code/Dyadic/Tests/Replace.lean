import Lean_Code.Dyadic.Tests.Restrict

/-! # Replacing retained blocks by long averages in a common subsequence -/

open Filter Topology Finset Classical
noncomputable section
namespace BL.Q8

theorem Blocks.subseq {x : ℕ → Vec} (h : Blocks x) {g : ℕ → ℕ} (hg : StrictMono g) :
    Blocks (x ∘ g) := fun _ _ hij => h _ _ (hg hij)

theorem Lower.subseq {x : ℕ → Vec} (h : Lower x) (g : ℕ → ℕ) : Lower (x ∘ g) := by
  obtain ⟨a,ha,hl⟩ := h
  exact ⟨a,ha,fun i => hl (g i)⟩

theorem Dominates.subseq {x y : ℕ → Vec} (h : Dominates x y)
    {g : ℕ → ℕ} (hg : Function.Injective g) : Dominates (x ∘ g) (y ∘ g) := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  intro s c hc
  let d := Function.extend g c (fun _ => (0 : ℝ))
  have hd (j : ℕ) : 0 ≤ d j := by
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [show d (g i) = c i from hg.extend_apply ..]
      exact hc _
    · simp [d,hj]
  have he := hh (s.image g) d hd
  rw [sum_image hg.injOn,sum_image hg.injOn] at he
  simpa only [d,hg.extend_apply,Function.comp_apply] using he

theorem Dominates.trans {x y z : ℕ → Vec} (h : Dominates x y) (h' : Dominates y z) :
    Dominates x z := by
  obtain ⟨K,hK,hh⟩ := h
  obtain ⟨M,hM,hu⟩ := h'
  refine ⟨K*M,mul_nonneg hK hM,?_⟩
  intro s c hc
  rw [mul_assoc]
  exact (hh s c hc).trans (mul_le_mul_of_nonneg_left (hu s c hc) hK)

open BL.Q8.Transfer

theorem dominates_close {x z : ℕ → Vec} {a : ℝ} (ha : 0 < a)
    (hx : ∀ i, a ≤ gauge (x i)) (hz : Positive z)
    (he : ∀ i, gauge (x i - z i) ≤ budget a i) :
    Lower z ∧ Dominates x z := by
  have hlo (i : ℕ) : a/2 ≤ gauge (z i) := by
    have hu := gauge_add (x i - z i) (z i)
    rw [sub_add_cancel] at hu
    linarith [hx i,he i,budget_small ha i]
  refine ⟨⟨a/2, by positivity,hlo⟩,2,by norm_num,?_⟩
  intro s c hc
  let y := ∑ i ∈ s, c i • z i
  have hp (i) (_ : i ∈ s) : 0 ≤ c i • z i := smul_nonneg (hc i) (hz i)
  have hc' (i) (hi : i ∈ s) : |c i| * (a/2) ≤ gauge y := by
    have h := gauge_mono (hp i hi) (single_le_sum hp hi)
    rw [gauge_smul] at h
    exact (mul_le_mul_of_nonneg_left (hlo i) (abs_nonneg _)).trans h
  have herr : gauge (∑ i ∈ s, c i • (x i - z i)) ≤ gauge y / 2 := by
    refine (gauge_sum ..).trans ((sum_le_sum ?_).trans
      (weighted_budget a s c (gauge_nonneg y) hc'))
    exact fun i _ => by rw [gauge_smul]; exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  simp only [smul_sub,sum_sub_distrib] at herr
  change gauge ((∑ i ∈ s, c i • x i) - y) ≤ gauge y / 2 at herr
  have hh := gauge_add ((∑ i ∈ s, c i • x i) - y) y
  rw [sub_add_cancel] at hh
  change _ ≤ 2 * gauge y
  linarith [gauge_nonneg y]

end BL.Q8

namespace BL.Q3
open BL.Q8 BL.Q8.Transfer
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {P : Profile X} {x : ℕ → X}

/-- Small perturbations on the input side preserve domination and disjoint
supports. We allow a fresh subsequence to make the errors summable. -/
theorem TestSeq.replace (h : TestSeq P x) (F : ℕ → Finset Cell)
    (htr : Tracks x (retained P x F)) :
    ∃ (g : ℕ → ℕ) (z : ℕ → Vec), StrictMono g ∧ Blocks z ∧ Lower z ∧ LongAverages z ∧
      (∀ i, (z i).support ⊆ (retained P x F (g i)).support) ∧
      Dominates (retained P x F ∘ g) z := by
  obtain ⟨a,ha,hlo⟩ := htr.lower
  obtain ⟨C,hC,havg⟩ := h.average
  obtain ⟨g,hg,hg'⟩ := extraction_forall_of_frequently
    (fun i => (havg i _ (budget_pos ha i)).frequently)
  have hs (i : ℕ) : ∃ r z, i ≤ r ∧ Average z r C ∧
      (z.support ⊆ (retained P x F (g i)).support) ∧
      gauge (retained P x F (g i) - z) ≤ budget a i := by
    obtain ⟨r,v,hr,hv,he⟩ := hg' i (F (g i))
    obtain ⟨z,hz,hsub,herr⟩ := hv.clip (W_nonneg _ _) le_rfl
    exact ⟨r,z,hr,hz,hsub,herr.trans he⟩
  choose r z hr hz hsub he using hs
  obtain ⟨hl,hd⟩ := dominates_close (x := retained P x F ∘ g) (z := z)
    ha (fun i => hlo (g i)) (fun i => (hz i).positive) he
  refine ⟨g,z,hg,?_,hl,⟨C,hC,?_⟩,hsub,hd⟩
  · exact fun i j hij => (htr.blocks _ _ (hg hij)).subset (hsub i) (hsub j)
  · intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    exact ⟨r i,hi.trans (hr i),hz i⟩

theorem test_separated (P : Profile X) (x y : ℕ → X) (A B : ℕ → Set Cell)
    (hx : Semi x) (hy : Semi y) (ht : TestSeq P x) (hny : CoordNull P y)
    (hA : SmallOutside P x A) (hB : SmallOutside P y B) (hdis : ∀ i, Disjoint (A i) (B i)) :
    ¬ Compare y x := by
  intro h
  obtain ⟨q,F,G,hq,ho,hF,hG,hx',hy'⟩ := transfer_pair P x y A B hx hy ht.null hny hA hB
  have hsep := transfer_disjoint (P := P) (x := x) (y := y) ho hF hG hdis
  obtain ⟨g,z,hg,hblock,hlower,havg,hsub,hdom⟩ := (ht.subseq hq.tendsto_atTop).replace F hx'
  have hu := hy'.compare hx' (h.subseq hq.injective)
  refine oneSided (hy'.blocks.subseq hg) hblock (fun i => hy'.positive (g i))
    (hy'.lower.subseq g) hlower ?_ havg ((hu.subseq hg.injective).trans hdom)
  exact fun i j => Disjoint.mono_right (hsub j) (hsep (g j) (g i)).symm

end BL.Q3
end
