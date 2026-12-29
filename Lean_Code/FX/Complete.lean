import Lean_Code.FX.Borel

/-! # Countable reduction of order suprema and completeness -/

open Filter Topology TopologicalSpace Set
noncomputable section
namespace BL.FX.X
open Borel

private theorem cut {I : Type} (x : I → X) (q : ℚ) :
    ∃ S : Set I, S.Countable ∧ ∀ i : I, ∀ᶠ t in res,
      (q : ℝ) < (x i).rep t → ∃ j ∈ S, (q : ℝ) < (x j).rep t := by
  have H (i : I) := (measurableSet_lt (measurable_const (a := (q : ℝ)))
    (x i).meas_rep).residualEq_isOpen
  choose U hu he using H
  obtain ⟨S,hS,hU⟩ := isOpen_iUnion_countable U hu
  let : Countable S := hS
  have ht : ∀ᶠ t in res, ∀ i : S, ((q : ℝ) < (x i).rep t ↔ t ∈ U i) :=
    eventually_countable_forall.mpr fun i => (he i).mem_iff
  refine ⟨S,hS,fun i => ?_⟩
  filter_upwards [ht, (he i).mem_iff] with t h r hi
  have hm : t ∈ ⋃ j, ⋃ _ : j ∈ S, U j := by
    rw [hU]
    exact mem_iUnion.mpr ⟨i,r.mp hi⟩
  obtain ⟨j,hj,hjt⟩ := mem_iUnion₂.mp hm
  exact ⟨j,hj,(h ⟨j,hj⟩).mpr hjt⟩

private theorem reduce {I : Type} [Nonempty I] (x : I → X) :
    ∃ S : Set I, S.Countable ∧ S.Nonempty ∧
      ∀ y : X, (∀ i ∈ S, x i ≤ y) → ∀ i, x i ≤ y := by
  choose T hT ht using cut x
  let i₀ := Classical.arbitrary I
  let S := insert i₀ (⋃ q : ℚ, T q)
  have hc : S.Countable := (countable_iUnion hT).insert _
  let : Countable S := hc
  refine ⟨S,hc,⟨i₀,mem_insert _ _⟩,?_⟩
  intro y hy i
  have hr : ∀ᶠ t in res, ∀ j : S, (x j).rep t ≤ y.rep t :=
    eventually_countable_forall.mpr fun j => le_rep.mp (hy j j.2)
  apply le_rep.mpr
  filter_upwards [hr,eventually_countable_forall.mpr (fun q => ht q i)] with t h h'
  apply le_of_forall_rat_lt_imp_le
  intro q hq
  obtain ⟨j,hj,he⟩ := h' q hq
  exact he.le.trans (h ⟨j,mem_insert_of_mem _ (mem_iUnion.mpr ⟨q,hj⟩)⟩)

private theorem countable_lub {I : Type} [Countable I] [Nonempty I] (x : I → X)
    (b : X) (hb : ∀ i, x i ≤ b) :
    ∃ y : X, (∀ i, x i ≤ y) ∧ ∀ z, (∀ i, x i ≤ z) → y ≤ z := by
  let f : Ω → ℝ := fun t => ⨆ i : I, (x i).rep t
  have ht : ∀ᶠ t in res, ∀ i : I, (x i).rep t ≤ b.rep t :=
    eventually_countable_forall.mpr fun i => le_rep.mp (hb i)
  have upper (i : I) : (x i).val ≤ mk f := by
    rw [← mk_rep]
    apply mk_le.mpr
    filter_upwards [ht] with t h
    exact le_ciSup (f := fun j => (x j).rep t)
      ⟨b.rep t,by rintro _ ⟨j,rfl⟩; exact h j⟩ i
  have least (z : X) (hz : ∀ i, x i ≤ z) : mk f ≤ z.val := by
    rw [← mk_rep]
    apply mk_le.mpr
    have hu : ∀ᶠ t in res, ∀ i : I, (x i).rep t ≤ z.rep t :=
      eventually_countable_forall.mpr fun i => le_rep.mp (hz i)
    filter_upwards [hu] with t h
    exact ciSup_le h
  let i₀ := Classical.arbitrary I
  have hmem : mk f ∈ Borel.sub :=
    ⟨⟨f,Measurable.iSup fun i => (x i).meas_rep,rfl⟩,
      bounded_of_le (x i₀).mem.2 b.mem.2 (upper i₀) (least b hb)⟩
  exact ⟨ofG _ hmem,fun i => le_iff.mpr (upper i),fun z h => le_iff.mpr (least z h)⟩

theorem dc : BL.IsDedekindComplete X := by
  rintro s hs ⟨b,hb⟩
  let : Nonempty s := hs.to_subtype
  obtain ⟨S,hc,hn,hr⟩ := reduce (fun i : s => i.val)
  let : Countable S := hc
  let : Nonempty S := hn.to_subtype
  obtain ⟨y,hy,hl⟩ := countable_lub (fun i : S => i.val.val) b (fun i => hb i.val.2)
  exact ⟨y,fun z hz => hr y (fun i hi => hy ⟨i,hi⟩) ⟨z,hz⟩,
    fun z hz => hl z (fun i => hz i.val.2)⟩

private theorem cauchy_limit (u : ℕ → X) (h : CauchySeq u) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨R,_,hR⟩ := cauchySeq_bdd h
  have ball (m n) : u m - u n ≤ R • unit := by
    have hb := (hR m n).le
    rw [dist_eq_norm] at hb
    exact (le_abs_self _).trans (norm_le.mp hb)
  let s (n : ℕ) := u '' Ici n
  have hsup (n : ℕ) : ∃ x, IsLUB (s n) x := by
    apply dc (s n) ⟨u n, n, self_mem_Ici, rfl⟩
    refine ⟨R • unit + u 0, ?_⟩
    rintro _ ⟨m,_,rfl⟩
    exact sub_le_iff_le_add.mp (ball m 0)
  choose b hb using hsup
  have htail (n m : ℕ) (hm : n ≤ m) : u m ≤ b n := (hb n).1 ⟨m,hm,rfl⟩
  have hn : BddAbove (range fun n => -b n) := by
    refine ⟨R • unit - u 0,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg]
    exact (sub_le_sub_left (htail n n le_rfl) _).trans (ball 0 n)
  obtain ⟨w,hw⟩ := dc _ (range_nonempty _) hn
  refine ⟨-w,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h (ε/2) (by positivity)
  have local_bound (m : ℕ) (hm : m ≥ N) (n : ℕ) (hn : n ≥ N) :
      u m - u n ≤ (ε/2) • unit := by
    have hmn := (hN m hm n hn).le
    rw [dist_eq_norm] at hmn
    exact (le_abs_self _).trans (norm_le.mp hmn)
  refine ⟨N,fun m hm => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply norm_le.mpr
  rw [abs_le',neg_sub]
  constructor
  · rw [sub_neg_eq_add, add_comm, ← le_sub_iff_add_le]
    apply hw.2
    rintro _ ⟨n,rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg]
    exact (sub_le_sub_left (htail n (max n N) (le_max_left ..)) _).trans
      (local_bound m hm _ (le_max_right ..))
  · have hh : -w ≤ b N := neg_le.mp (hw.1 (mem_range_self N))
    apply sub_le_iff_le_add.mpr
    apply hh.trans
    apply (hb N).2
    rintro _ ⟨n,hn,rfl⟩
    exact sub_le_iff_le_add.mp (local_bound n hn m hm)

instance : CompleteSpace X := Metric.complete_of_cauchySeq_tendsto cauchy_limit

end BL.FX.X
