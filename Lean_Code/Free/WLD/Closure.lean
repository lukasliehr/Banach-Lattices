import Lean_Code.Free.WLD.Blocks

/-!
# Closing under countable requests

Every finite request is processed in the next round. The union of the
countably many rounds has the same infinite cardinal bound as the seed.
No regularity of that bound is required.
-/

open Cardinal Set
noncomputable section

namespace BL.F8.Support
universe u

variable {X : Type u}

private def adjoin (C : Finset X → Set X) (A : Set X) : Set X :=
  A ∪ (⋃ s : Finset A, C (s.map (Function.Embedding.subtype _)))

private theorem request_subset {C : Finset X → Set X} {A : Set X} {s : Finset X}
    (hs : (s : Set X) ⊆ A) : C s ⊆ adjoin C A := by
  classical
  intro x hx
  refine Or.inr (mem_iUnion.mpr ⟨s.subtype (· ∈ A), ?_⟩)
  rwa [Finset.subtype_map_of_mem (fun _ hi => hs hi)]

private theorem adjoin_mono (C : Finset X → Set X) : Monotone (adjoin C) := by
  intro A B hab x hx
  rcases hx with hx | hx
  · exact Or.inl (hab hx)
  obtain ⟨s, hs⟩ := mem_iUnion.mp hx
  exact request_subset (s.map_subtype_subset.trans hab) hs

private theorem adjoin_size {C : Finset X → Set X} (hc : ∀ s, (C s).Countable)
    {c : Cardinal.{u}} (h : ℵ₀ ≤ c) {A : Set X} (ha : #A ≤ c) : #(adjoin C A) ≤ c := by
  have hf : #(Finset A) ≤ c := by
    rcases finite_or_infinite A with hA | hA
    · exact (Cardinal.lt_aleph0_of_finite _).le.trans h
    · rwa [mk_finset_of_infinite]
  refine (mk_union_le _ _).trans ?_
  have hi : #(⋃ s : Finset A, C (s.map (Function.Embedding.subtype _))) ≤ c := by
    refine (mk_iUnion_le _).trans ((mul_le_mul' hf ?_).trans_eq (Cardinal.mul_eq_self h))
    exact ciSup_le' fun s => (le_aleph0_iff_set_countable.mpr (hc _)).trans h
  exact (add_le_add ha hi).trans_eq (Cardinal.add_eq_self h)

def saturate (C : Finset X → Set X) (A : Set X) : Set X := ⋃ n : ℕ, (adjoin C)^[n] A

theorem seed_subset (C : Finset X → Set X) (A : Set X) : A ⊆ saturate C A :=
  fun _ hx => mem_iUnion.mpr ⟨0, hx⟩

theorem saturate_mono (C : Finset X → Set X) : Monotone (saturate C) := by
  intro A B h
  exact iUnion_mono fun n => (adjoin_mono C).iterate n h

theorem saturated (C : Finset X → Set X) (A : Set X) : Stable C (saturate C A) := by
  have hm : Monotone (fun n : ℕ => (adjoin C)^[n] A) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact subset_union_left
  intro _ s hs
  obtain ⟨n, hn⟩ := hm.directed_le.exists_mem_subset_of_finset_subset_biUnion hs
  intro x hx
  refine mem_iUnion.mpr ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact request_subset hn hx

theorem saturate_subset {C : Finset X → Set X} {K A : Set X} (hc : ∀ s, C s ⊆ K)
    (ha : A ⊆ K) : saturate C A ⊆ K := by
  apply iUnion_subset
  intro n
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact union_subset ih (iUnion_subset fun _ => hc _)

theorem saturate_size {C : Finset X → Set X} (hc : ∀ s, (C s).Countable)
    {c : Cardinal.{u}} (h : ℵ₀ ≤ c) {A : Set X} (ha : #A ≤ c) :
    #(saturate C A) ≤ c := by
  let f (n : ℕ) := (adjoin C)^[n] A
  have hf (n : ℕ) : #(f n) ≤ c := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      unfold f
      rw [Function.iterate_succ_apply']
      exact adjoin_size hc h ih
  change #(⋃ n, f n) ≤ c
  rw [← sUnion_range]
  refine (mk_sUnion_le _).trans ((mul_le_mul'
    ((le_aleph0_iff_set_countable.mpr (countable_range f)).trans h) ?_).trans_eq
      (Cardinal.mul_eq_self h))
  apply ciSup_le'
  rintro ⟨_, n, rfl⟩
  exact hf n

variable {ι : Type*} [LinearOrder ι] {A : ι → Set X}

/-- Union through all stages in an arbitrary subset of the chain. -/
def through (A : ι → Set X) (S : Set ι) := ⋃ i ∈ S, A i

omit [LinearOrder ι] in
theorem subset_through {S : Set ι} {i : ι} (hi : i ∈ S) : A i ⊆ through A S :=
  fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩

theorem gather (hm : Monotone A) {S : Set ι} (hne : S.Nonempty)
    {s : Finset X} (hs : (s : Set X) ⊆ through A S) :
    ∃ i ∈ S, (s : Set X) ⊆ A i := by
  refine DirectedOn.exists_mem_subset_of_finset_subset_biUnion hne ?_ hs
  intro i hi j hj
  rcases le_total i j with h | h
  · exact ⟨j, hj, hm h, Subset.rfl⟩
  · exact ⟨i, hi, Subset.rfl, hm h⟩

theorem stable_through {C : Finset X → Set X} (hm : Monotone A)
    (hs : ∀ i, Stable C (A i)) (S : Set ι) : Stable C (through A S) := by
  classical
  rintro ⟨x, hx⟩ s h
  obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp hx
  have h' : (↑(insert x s) : Set X) ⊆ through A S := by
    rw [Finset.coe_insert]
    exact insert_subset hx h
  obtain ⟨i, hi, hsub⟩ := gather hm ⟨j,hj⟩ h'
  rw [Finset.coe_insert, insert_subset_iff] at hsub
  exact (hs i ⟨x, hsub.1⟩ s hsub.2).trans (subset_through hi)

theorem before_le (hm : Monotone A) (i : ι) : through A (Iio i) ⊆ A i := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
  exact hm (le_of_lt hj) hxj

/-- All members of the chain have cardinality strictly below the
uncountable size of the set being scheduled. -/
theorem stages {C : Finset X → Set X} {K D : Set X} (hd : D ⊆ K)
    (hD : ℵ₀ < #D) (hc : ∀ s, (C s).Countable) (hk : ∀ s, C s ⊆ K) :
    ∃ A : (#D).ord.ToType → Set X, Monotone A ∧ D ⊆ through A univ ∧
      (∀ i, A i ⊆ K) ∧ (∀ i, Stable C (A i)) ∧ ∀ i, #(A i) < #D := by
  classical
  let J := (#D).ord.ToType
  have hJ : #J = #D := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp hJ
  let a (i : J) : X := e i
  let A (i : J) := saturate C (a '' Iic i)
  refine ⟨A, fun _ _ h => saturate_mono C (Set.image_mono (Iic_subset_Iic.mpr h)), ?_,
    fun i => saturate_subset hk ?_, fun _ => saturated _ _, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    refine subset_through (A := A) (mem_univ i) (seed_subset C _ ?_)
    exact ⟨i, self_mem_Iic, congrArg Subtype.val hi⟩
  · rintro _ ⟨i, _, rfl⟩
    exact hd (e i).property
  · intro i
    have hi : #(Iic i) < #D := by
      have htype : (#J).ord = Ordinal.type (α := J) (· < ·) := by
        rw [hJ]
        exact (Ordinal.type_toType _).symm
      exact (Cardinal.mk_Iic_lt i htype (hD.le.trans_eq hJ.symm)).trans_eq hJ
    exact (saturate_size hc (le_max_left ℵ₀ #(Iic i))
      ((mk_image_le (f := a) (s := Iic i)).trans (le_max_right _ _))).trans_lt (max_lt hD hi)

end BL.F8.Support
