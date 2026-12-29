import Lean_Code.CM.Color.Charge

/-! # The countably additive part via increasing covers

The cost of a cover is bounded by c if all its partial unions cost at most c.
Taking the infimum over these bounds avoids manipulating infinite sums of
differences of charges.
-/
open Set Filter Topology
open scoped Classical
noncomputable section
namespace BL.CM.Color.Charge

variable {Q : Type} (ν : Charge Q)

def costs (A : Set Q) : Set ℝ :=
  {c | ∃ C : ℕ → Set Q, Monotone C ∧ A ⊆ ⋃ n, C n ∧ ∀ n, ν (C n) ≤ c}

theorem mem_costs (A : Set Q) : ν A ∈ ν.costs A :=
  ⟨fun _ => A,monotone_const,subset_iUnion (fun _ : ℕ => A) 0,fun _ => le_rfl⟩

theorem cost_nonneg (A : Set Q) : 0 ∈ lowerBounds (ν.costs A) := by
  rintro c ⟨C,_,_,hc⟩
  exact (ν.nonneg _).trans (hc 0)

def cost (A : Set Q) := sInf (ν.costs A)

theorem cost_le {A : Set Q} {c : ℝ} (hc : c ∈ ν.costs A) : ν.cost A ≤ c :=
  csInf_le ⟨0, ν.cost_nonneg A⟩ hc

theorem cost_approx (A : Set Q) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ → Set Q, Monotone C ∧ A ⊆ ⋃ n, C n ∧ ∀ n, ν (C n) ≤ ν.cost A + ε := by
  obtain ⟨c,⟨C,hC,hU,hc⟩,hl⟩ :=
    exists_lt_of_csInf_lt ⟨_,ν.mem_costs A⟩ (lt_add_of_pos_right _ he)
  exact ⟨C,hC,hU,fun n => (hc n).trans hl.le⟩

theorem cost_lower (A : Set Q) (C : ℕ → Set Q) (hC : Monotone C) (hU : A ⊆ ⋃ n, C n)
    {c : ℝ} (hc : c < ν.cost A) : ∀ᶠ n in atTop, c < ν (A ∩ C n) := by
  have he : ∃ n, c < ν (A ∩ C n) := by
    by_contra! h
    exact hc.not_ge (ν.cost_le ⟨fun n => A ∩ C n,
      fun i j hij => inter_subset_inter_right _ (hC hij),by rw [← inter_iUnion,inter_eq_self_of_subset_left hU],h⟩)
  obtain ⟨n,hn⟩ := he
  filter_upwards [eventually_ge_atTop n] with i hi
  exact hn.trans_le (ν.mono (inter_subset_inter_right _ (hC hi)))

theorem cost_add (A B : Set Q) (hd : Disjoint A B) :
    ν.cost (A ∪ B) = ν.cost A + ν.cost B := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨C,hC,hU,hc⟩ := ν.cost_approx A (half_pos he)
    obtain ⟨D,hD,hV,hd'⟩ := ν.cost_approx B (half_pos he)
    apply ν.cost_le
    refine ⟨fun n => C n ∪ D n,fun i j hij => union_subset_union (hC hij) (hD hij),?_,fun n => ?_⟩
    · exact union_subset (hU.trans (iUnion_mono fun _ => subset_union_left))
        (hV.trans (iUnion_mono fun _ => subset_union_right))
    · exact (ν.union_le ..).trans (by linarith [hc n, hd' n])
  · apply le_csInf ⟨_,ν.mem_costs _⟩
    rintro c ⟨C,hC,hU,hc⟩
    apply le_of_forall_pos_sub_le
    intro ε he
    obtain ⟨n,h1,h2⟩ := ((ν.cost_lower A C hC (subset_union_left.trans hU)
      (sub_lt_self _ (half_pos he))).and (ν.cost_lower B C hC (subset_union_right.trans hU)
      (sub_lt_self _ (half_pos he)))).exists
    have hu := (ν.mono (union_subset (inter_subset_right (s := A) (t := C n))
      (inter_subset_right (s := B)))).trans (hc n)
    rw [ν.add _ _ (hd.mono inter_subset_left inter_subset_left)] at hu
    linarith

def measure : Charge Q where
  val := ν.cost
  empty := le_antisymm ((ν.cost_le (ν.mem_costs _)).trans_eq ν.empty)
    (le_csInf ⟨_,ν.mem_costs _⟩ (fun _ h => ν.cost_nonneg _ h))
  nonneg A := le_csInf ⟨_,ν.mem_costs A⟩ (fun _ h => ν.cost_nonneg _ h)
  add := ν.cost_add


theorem measure_le (A : Set Q) : ν.measure A ≤ ν A := ν.cost_le (ν.mem_costs A)

theorem measure_union (A : ℕ → Set Q) {c : ℝ} (hc : ∀ s : Finset ℕ, ∑ i ∈ s, ν.measure (A i) ≤ c) :
    ν.measure (⋃ i, A i) ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ,hδ,ht⟩ := budget he
  choose C hC hU hh using fun i => ν.cost_approx (A i) (hδ i)
  apply ν.cost_le
  refine ⟨fun n => ⋃ i ∈ Finset.range n, C i n,?_,?_,?_⟩
  · intro n m hnm x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,Finset.range_mono hnm hi,hC i hnm hx⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hU i hi)
    exact mem_iUnion.mpr ⟨n+i+1,mem_iUnion₂.mpr
      ⟨i,Finset.mem_range.mpr (by omega),hC i (show n ≤ n+i+1 by omega) hn⟩⟩
  · intro n
    refine (ν.cover_le _ _).trans ((Finset.sum_le_sum fun i _ => hh i n).trans ?_)
    rw [Finset.sum_add_distrib]
    exact add_le_add (hc _) (ht _)

theorem measure_continuous (A : ℕ → Set Q) (hA : Monotone A) :
    Tendsto (fun n => ν.measure (A n)) atTop (𝓝 (ν.measure (⋃ i, A i))) := by
  have hb : BddAbove (range fun n => ν.measure (A n)) :=
    ⟨ν.measure (⋃ i, A i), by rintro _ ⟨n,rfl⟩; exact ν.measure.mono (subset_iUnion A n)⟩
  have he : ν.measure (⋃ i, A i) = ⨆ n, ν.measure (A n) := by
    refine le_antisymm ?_ (ciSup_le fun n => ν.measure.mono (subset_iUnion A n))
    rw [← iUnion_disjointed]
    apply ν.measure_union
    intro s
    rw [← ν.measure.cover_eq s _ (fun _ _ _ _ h => disjoint_disjointed A h)]
    refine (ν.measure.mono ?_).trans (le_ciSup hb (s.sup id))
    exact iUnion₂_subset fun i hi => (disjointed_subset A i).trans (hA (Finset.le_sup (f := id) hi))
  rw [he]
  exact tendsto_atTop_ciSup (fun _ _ h => ν.measure.mono (hA h)) hb

theorem cuts {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ → Set Q, Monotone C ∧ (∀ x, ∀ᶠ n in atTop, x ∈ C n) ∧
      ∀ n A, ν (A ∩ C n) ≤ ν.measure A + ε := by
  obtain ⟨C,hC,hU,hc⟩ := ν.cost_approx univ (half_pos he)
  have heq : ⋃ n, C n = univ := eq_univ_of_univ_subset hU
  have ht := ν.measure_continuous C hC
  rw [heq] at ht
  refine ⟨C,hC,fun x => ?_,fun n A => ?_⟩
  · obtain ⟨n,hn⟩ := mem_iUnion.mp (hU (mem_univ x))
    exact (eventually_ge_atTop n).mono fun _ hm => hC hm hn
  · obtain ⟨m,hnm,hm⟩ := ((eventually_ge_atTop n).and (ht.eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos he))))).exists
    have le : ν.measure (C m \ A) ≤ ν (C m \ A) := ν.measure_le _
    have hl := ν.measure.remove (C m) A
    have hu : ν (A ∩ C n) + ν (C m \ A) ≤ ν (C m) := by
      rw [← ν.add _ _ (disjoint_sdiff_right.mono_left inter_subset_left)]
      exact ν.mono (union_subset (inter_subset_right.trans (hC hnm)) sdiff_subset)
    have h' : ν (C m) ≤ ν.measure univ + ε / 2 := hc m
    change ν.measure univ - ε / 2 < ν.measure (C m) at hm
    linarith

end BL.CM.Color.Charge
