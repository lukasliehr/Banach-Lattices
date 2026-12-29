import Lean_Code.AB.Compact

/-! # One step for every increasing family -/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace BL.AB

private theorem finite_cover {A : Set E} (hA : A.Nonempty)
    (hp : ∀ a ∈ A, 0 ≤ a) {f : E} (hl : IsLUB A f)
    (n : Level) (P : Finset Path) (c : Path → ℝ≥0) (δ : ℝ≥0)
    (hb : ∀ a ∈ A, ∀ v : Code, a (point n v) ≤
      (∑ t ∈ P, (c t:ℝ) * mark t v) + (δ:ℝ)) :
    cover n ((P.toList.map (fun t => (t, c t))) ++ [([],δ)]) f := by
  obtain ⟨a, ha⟩ := hA
  have hf := (hp a ha).trans (hl.1 ha)
  intro v
  obtain ⟨U, hU, hv, hs, ht⟩ := mark_open n v P
  rw [abs_of_nonneg (show 0 ≤ f (point n v) from ContinuousMap.le_def.mp hf _)]
  rw [eval, dot_append, dot_finite, dot_cons, dot_nil, mark_nil, mul_one, add_zero]
  apply localBound hl hU (hs.trans (point_local_dense n)) _ hv
  rintro g hg _ ⟨hx, w, rfl⟩
  have he : ∑ t ∈ P, (c t:ℝ) * mark t w = ∑ t ∈ P, (c t:ℝ) * mark t v :=
    Finset.sum_congr rfl fun t hm => by rw [ht w hx t hm]
  exact (hb g hg w).trans_eq (congrArg (· + (δ:ℝ)) he)

variable {L : ℝ} (hL : 1 < L)

include hL

theorem lower (j : ℕ) {A : Set E} {f : E} (hA : A.Nonempty) (hd : DirectedOn (· ≤ ·) A)
    (hp : ∀ a ∈ A, 0 ≤ a) (hl : IsLUB A f)
    {M : ℝ} (hM : ∀ a ∈ A, globalNorm L j a ≤ M) :
    globalNorm L (j+1) f ≤ M := by
  apply supGauge_le
  intro n
  apply le_of_forall_pos_le_add
  intro ε hε
  have he := half_pos hε
  have hb (b : A) : ∃ l : Entries, cover n l b.val ∧ cost L n j l ≤ M + ε / 2 := by
    obtain ⟨l, hc, h⟩ := choose_cover (L := L) n j b.val he
    exact ⟨l, hc, h.le.trans (add_le_add_left
      ((le_global hL n j b.val).trans (hM b.val b.property)) _)⟩
  obtain ⟨c, hc, budget, test⟩ := simultaneous hL hA hd n j hb
  obtain ⟨P, ht⟩ := truncate hL n j c hc budget he
  let c' : Path → ℝ≥0 := fun t => ⟨c t, hc t⟩
  let δ : ℝ≥0 := ⟨ε/2, he.le⟩
  have hc' (a) (ha : a ∈ A) (v : Code) :
      a (point n v) ≤ (∑ t ∈ P, (c' t:ℝ) * mark t v) + (δ:ℝ) := by
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨F, hF⟩ := test a ha v η hη
    exact sub_le_iff_le_add.mp (hF.trans (ht F v))
  apply le_trans (piece_le hL (j+1) (finite_cover hA hp hl n P c' δ hc'))
  rw [cost, dot_append, dot_finite, dot_cons, dot_nil, add_zero]
  change (∑ t ∈ P, c t * weight L n (j+1) t) + ε / 2 * weight L n (j+1) [] ≤ M + ε
  have hw := mul_le_of_le_one_right he.le (weight_le hL n (j+1) [])
  linarith [budget P]

theorem stage_weak (j : ℕ) : Weak True (globalNorm L j) L := by
  refine ⟨hL.le, fun A f hA hd hp hl M hM => ?_⟩
  exact (stage_factor hL j f).trans (mul_le_mul_of_nonneg_left
    (lower hL j hA hd (hp trivial) hl hM) (zero_lt_one.trans hL).le)

end BL.AB
