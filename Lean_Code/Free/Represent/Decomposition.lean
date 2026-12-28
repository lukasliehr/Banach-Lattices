import Lean_Code.Free.Represent.Cut

/-!
# Decompose a positive functional into principal pieces

Each admitted piece is supported on a positive vector at which the whole
family already attains the original functional. A chain union preserves
these equalities. Any nonzero remainder produces a fresh admissible piece.
-/

open Filter Topology Set

namespace BL.F8.Rep

private theorem finite_in_chain {α : Type*} {c : Set (Set α)} (hne : c.Nonempty)
    (hc : IsChain (· ⊆ ·) c) (F : Finset α) :
    ∃ S ∈ c, ∀ i ∈ F, i ∈ ⋃₀ c → i ∈ S := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨hne.choose, hne.choose_spec, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨S, hS, h⟩ := ih
    by_cases hi : i ∈ ⋃₀ c
    · obtain ⟨T, hT, hit⟩ := mem_sUnion.mp hi
      obtain ⟨U, hU, hSU, hTU⟩ := hc.directedOn S hS T hT
      refine ⟨U, hU, ?_⟩
      intro j hj hj'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hTU hit
      · exact hSU (h j hj hj')
    · refine ⟨S, hS, ?_⟩
      intro j hj hj'
      exact h j ((Finset.mem_insert.mp hj).resolve_left (fun e => hi (e ▸ hj'))) hj'

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

abbrev Tag (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X × Form X

private noncomputable def piece (S : Set (Tag X)) (i : Tag X) : Form X :=
  S.indicator Prod.snd i

private structure Good (f : Form X) (S : Set (Tag X)) : Prop where
  localize : ∀ i ∈ S, 0 ≤ i.1 ∧ Monotone i.2 ∧ Local i.1 i.2
  total : ∀ x, 0 ≤ x → Summable (fun i => piece S i x) ∧ (∑' i, piece S i x) ≤ f x
  full : ∀ i ∈ S, f i.1 ≤ ∑' j, piece S j i.1

variable {f : Form X} {S : Set (Tag X)}

private theorem piece_mono (h : Good f S) (i : Tag X) : Monotone (piece S i) := by
  by_cases hi : i ∈ S
  · rw [piece, indicator_of_mem hi]
    exact (h.localize _ hi).2.1
  · rw [piece, indicator_of_notMem hi]
    exact fun _ _ _ => le_rfl

private theorem chain_good {c : Set (Set (Tag X))} (hne : c.Nonempty)
    (hc : IsChain (· ⊆ ·) c) (h : ∀ S ∈ c, Good f S) : Good f (⋃₀ c) := by
  have loc : ∀ i ∈ ⋃₀ c, 0 ≤ i.1 ∧ Monotone i.2 ∧ Local i.1 i.2 := by
    intro i hi
    obtain ⟨T, hT, hit⟩ := mem_sUnion.mp hi
    exact (h T hT).localize i hit
  have pos (x : X) (hx : 0 ≤ x) (i : Tag X) : 0 ≤ piece (⋃₀ c) i x := by
    by_cases hi : i ∈ ⋃₀ c
    · rw [piece, indicator_of_mem hi]
      exact mono_pos (loc _ hi).2.1 hx
    · simp [piece, hi]
  have total (x : X) (hx : 0 ≤ x) :
      Summable (fun i => piece (⋃₀ c) i x) ∧ (∑' i, piece (⋃₀ c) i x) ≤ f x := by
    have hu (F : Finset (Tag X)) : ∑ i ∈ F, piece (⋃₀ c) i x ≤ f x := by
      obtain ⟨T, hT, hF⟩ := finite_in_chain hne hc F
      obtain ⟨hs, he⟩ := (h T hT).total x hx
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
        ((hs.sum_le_tsum F (fun i _ => mono_pos (piece_mono (h T hT) i) hx)).trans he)
      intro i hi
      by_cases hj : i ∈ ⋃₀ c
      · simp [piece, hj, hF i hi hj]
      · have : i ∉ T := fun hit => hj (subset_sUnion_of_mem hT hit)
        simp [piece, hj, this]
    have hs := summable_of_sum_le (f := fun i => piece (⋃₀ c) i x) (pos x hx) hu
    exact ⟨hs, hs.tsum_le_of_sum_le hu⟩
  refine ⟨loc, total, ?_⟩
  intro i hi
  obtain ⟨T, hT, hit⟩ := mem_sUnion.mp hi
  have hp := (h T hT).localize i hit |>.1
  refine ((h T hT).full i hit).trans
    (((h T hT).total i.1 hp).1.tsum_le_tsum ?_ (total i.1 hp).1)
  intro j
  by_cases hj : j ∈ T
  · simp [piece, hj, subset_sUnion_of_mem hT hj]
  · simpa only [piece, indicator_of_notMem hj, zero_apply] using pos i.1 hp j

variable [IsOrderedAddMonoid X] [HasSolidNorm X]

private theorem residual (h : Good f S) :
    ∃ r : Form X, Monotone r ∧ ∀ x, 0 ≤ x → r x = f x - ∑' i, piece S i x := by
  refine cone_lift (fun x => f x - ∑' i, piece S i x) f ?_ ?_
  · intro x hx
    exact ⟨sub_nonneg.mpr (h.total x hx).2,
      sub_le_self _ (tsum_nonneg (fun i => mono_pos (piece_mono h i) hx))⟩
  · intro x y hx hy
    simp only [map_add, (h.total x hx).1.tsum_add (h.total y hy).1]
    ring

omit [IsOrderedAddMonoid X] [HasSolidNorm X] in
private theorem good_insert (h : Good f S) (r : Form X)
    (hr : ∀ x, 0 ≤ x → r x = f x - ∑' i, piece S i x) (u : X) (hu : 0 ≤ u)
    (g : Form X) (hg : Monotone g) (hl : Local u g) (hle : Monotone (r-g))
    (he : g u = r u) (hnew : (u,g) ∉ S) : Good f (insert (u,g) S) := by
  classical
  have hsum (x : X) (hx : 0 ≤ x) : HasSum (fun i => piece (insert (u,g) S) i x)
      ((∑' i, piece S i x) + g x) := by
    have h' := (h.total x hx).1.hasSum.add (hasSum_ite_eq (u,g) (g x))
    refine h'.congr_fun ?_
    intro i
    by_cases hi : i = (u,g)
    · subst i
      simp [piece, hnew]
    · by_cases hj : i ∈ S <;> simp [piece, hi, hj]
  refine ⟨?_, ?_, ?_⟩
  · rintro i (rfl | hi)
    · exact ⟨hu, hg, hl⟩
    · exact h.localize i hi
  · intro x hx
    refine ⟨(hsum x hx).summable, ?_⟩
    rw [(hsum x hx).tsum_eq]
    have hb := mono_pos hle hx
    rw [sub_apply, hr x hx] at hb
    linarith
  · rintro i (rfl | hi)
    · rw [(hsum u hu).tsum_eq, he, hr u hu]
      exact (add_sub_cancel _ _).ge
    · have hp := (h.localize i hi).1
      rw [(hsum i.1 hp).tsum_eq]
      exact (h.full _ hi).trans (le_add_of_nonneg_right (mono_pos hg hp))

variable [PosSMulMono ℝ X]

/-- Every positive functional is a pointwise sum of positive functionals
which are approximable on a principal ideal in their own seminorm. -/
theorem decompose (f : Form X) (hf : Monotone f) :
    ∃ (u : Tag X → X) (g : Tag X → Form X),
      (∀ i, 0 ≤ u i ∧ Monotone (g i) ∧ Local (u i) (g i)) ∧
      ∀ x, 0 ≤ x → HasSum (fun i => g i x) (f x) := by
  have h0 : Good f ∅ := by
    refine ⟨by simp, ?_, by simp⟩
    intro x hx
    simpa [piece] using mono_pos hf hx
  obtain ⟨S, _, hmax⟩ := zorn_subset_nonempty {A | Good f A} (by
    intro c hc hh hne
    exact ⟨⋃₀ c, chain_good hne hh (fun _ hS => hc hS), fun _ hS => subset_sUnion_of_mem hS⟩)
    ∅ h0
  have h : Good f S := hmax.1
  refine ⟨fun i => |i.1|, piece S, ?_, ?_⟩
  · intro i
    refine ⟨abs_nonneg _, piece_mono h i, ?_⟩
    by_cases hi : i ∈ S

    · change Local |i.1| (piece S i)
      rw [piece, indicator_of_mem hi, abs_of_nonneg (h.localize i hi).1]
      exact (h.localize i hi).2.2
    · intro x ε hε
      exact ⟨0, BoundedBy.zero _, by simpa [piece, hi] using hε⟩
  · intro x hx
    obtain ⟨hs, he⟩ := h.total x hx
    suffices hge : f x ≤ ∑' i, piece S i x by
      rw [le_antisymm hge he]
      exact hs.hasSum
    by_contra! hlt
    obtain ⟨r, hr, her⟩ := residual h
    obtain ⟨g, hg, hl, hle, hu, _⟩ := cut r hr x hx
    have hnew : (x,g) ∉ S := fun hi => hlt.not_ge (h.full (x,g) hi)
    have h' := good_insert h r her x hx g hg hl hle hu hnew
    exact hnew (hmax.2 h' (subset_insert _ _) (mem_insert _ _))

end BL.F8.Rep
