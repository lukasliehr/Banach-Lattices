import Lean_Code.Preduals.Selection.Defs

/-! # Thinning a large family to compatible sources and distinct targets -/

open Set Cardinal
open scoped Classical
noncomputable section

namespace BL.A3.Selection

variable {K : Type}

/-- A maximal pairwise compatible set still has full cardinality, since
each of its points rules out only a small set. -/
theorem thin_sources (hr : (#K).IsRegular) (R : K → K → Prop)
    (hs : ∀ i j, R i j → R j i) (hsmall : ∀ i, #{j | ¬R i j} < #K) :
    ∃ T : Set K, #K ≤ #T ∧ T.Pairwise R := by
  let S := {T : Set K | T.Pairwise R}
  have hub (u : Set (Set K)) (hu : u ⊆ S) (h : IsChain (· ⊆ ·) u) :
      ∃ V ∈ S, ∀ T ∈ u, T ⊆ V := by
    refine ⟨⋃₀ u,?_,fun _ ht => subset_sUnion_of_mem ht⟩
    rintro i ⟨A,hA,hi⟩ j ⟨B,hB,hj⟩ hij
    rcases h.total hA hB with hab | hba
    · exact hu hB (hab hi) hj hij
    · exact hu hA hi (hba hj) hij
  obtain ⟨T,ht⟩ := zorn_subset S hub
  have hp : T.Pairwise R := ht.prop
  let bad (i : K) := {j | ¬R i j}
  have cover : Set.univ ⊆ T ∪ ⋃ i ∈ T, bad i := by
    intro x _
    by_cases h : x ∈ ⋃ i ∈ T, bad i
    · exact Or.inr h
    have hc (i : K) (hi : i ∈ T) : R i x :=
      by_contra fun hn => h (mem_iUnion₂.mpr ⟨i,hi,hn⟩)
    have h' : insert x T ∈ S := hp.insert fun i hi _ => ⟨hs i x (hc i hi),hc i hi⟩
    exact Or.inl (ht.le_of_ge h' (subset_insert _ _) (mem_insert _ _))
  refine ⟨T,?_,hp⟩
  by_contra! h
  have hb : #(⋃ i ∈ T, bad i) < #K :=
    (card_biUnion_lt_iff_forall_of_isRegular hr h).mpr (fun i _ => hsmall i)
  have := (mk_le_mk_of_subset cover).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hr.aleph0_le h hb))
  simp at this

/-- Either one target is hit infinitely often or there is a full-size
subfamily on which the target map is injective. -/
theorem thin_targets (hr : (#K).IsRegular) {T : Set K} (hT : #K ≤ #T) (t : K → K) :
    (∃ j, {i | i ∈ T ∧ t i = j}.Infinite) ∨
    ∃ U ⊆ T, #K ≤ #U ∧ InjOn t U := by
  by_cases h : ∃ j, {i | i ∈ T ∧ t i = j}.Infinite
  · exact Or.inl h
  have hfin (j : K) : {i | i ∈ T ∧ t i = j}.Finite :=
    Set.not_infinite.mp fun hi => h ⟨j,hi⟩
  have him : #K ≤ #(t '' T) := by
    by_contra! hsmall
    have hu : #(⋃ j ∈ t '' T, {i | i ∈ T ∧ t i = j}) < #K :=
      (card_biUnion_lt_iff_forall_of_isRegular hr hsmall).mpr fun j _ =>
        (lt_aleph0_iff_subtype_finite.mpr (hfin j)).trans_le hr.aleph0_le
    have hsub : T ⊆ ⋃ j ∈ t '' T, {i | i ∈ T ∧ t i = j} :=
      fun i hi => mem_iUnion₂.mpr ⟨t i,mem_image_of_mem t hi,hi,rfl⟩
    exact hT.not_gt ((mk_le_mk_of_subset hsub).trans_lt hu)
  obtain ⟨U,hu,hinj,he⟩ := (show SurjOn t T (t '' T) from Subset.rfl).exists_subset_injOn_image_eq
  rw [← he] at him
  exact Or.inr ⟨U,hu,him.trans mk_image_le,hinj⟩

/-- Transport the two colors selected on a subtype back to the original
source indices. -/
theorem pair_cliques {D : Coordinate} {c : Coloring D K} (hc : StrongColoring c)
    {U : Set K} (hU : #K ≤ #U) {t : K → K} (ht : InjOn t U)
    (hne : ∀ i ∈ U, i ≠ t i) (n : ℕ) :
    ∃ s : Finset K, (s : Set K) ⊆ U ∧ s.card = n ∧
      Clique c none s ∧ Clique c (some D.unit) (s.image t) := by
  let src : U → K := Subtype.val
  let dst : U → K := t ∘ src
  have hd : Function.Injective dst := fun _ _ h => Subtype.ext (ht (Subtype.property _)
    (Subtype.property _) h)
  obtain ⟨p,hp,hps,hpt⟩ := hc.pairs src dst hU Subtype.val_injective hd
    (fun i => hne i i.property) none (some D.unit) n
  let s := p.image src
  have hs : (s : Set K) ⊆ U := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact a.property
  refine ⟨s,hs,(Finset.card_image_of_injective p Subtype.val_injective).trans hp,?_,?_⟩
  · intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact hps a ha b hb (fun he => hij (congrArg src he))
  · intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact hpt u hu v hv (fun he => hij (congrArg dst he))

end BL.A3.Selection
