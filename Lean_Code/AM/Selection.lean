import Lean_Code.AM.Selection.Construction

/-!
# Simultaneous selection of almost disjoint patterns

The support labels used in the tree are internal to the construction.
Every binary branch indexes one generator. The countably many potentially
nonzero columns of the beta array enter as ordinary scalar observations.
Their common limit on the distinguished generator contributes only to the
constant term.
-/

open Filter Topology Set
noncomputable section

namespace BL.Q5
open Select

private def fromEntries (e : Rank → Entry) (he : Function.Injective (fun i => (e i).label))
    (name : Branch ≃ Rank) : System where
  B ξ := range (e (name ξ)).r
  s ξ := (e (name ξ)).color
  inter ξ η hne :=
    (path_inter (ξ := (e (name ξ)).label) (η := (e (name η)).label)
      (fun h => hne (name.injective (he h)))).subset
      (inter_subset_inter (e _).path_subset (e _).path_subset)
  recur ξ := (e (name ξ)).recurring

/-- A single system for every sequence of bounded row tests with the
stated diagonal lower bound. -/
theorem system (v : S → V) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ P : System, Selects P v := by
  obtain ⟨name⟩ := naming
  obtain ⟨t, ht⟩ := schedule
  obtain ⟨e, he, hf, hother⟩ := construction t v hv
  let P := fromEntries e he name
  refine ⟨P, ?_⟩
  intro a β M δ ha hb hβ hc hδ had
  let D := ⋃ n, Function.support (β n)
  obtain ⟨g, hg⟩ := countable_iff_exists_subset_range.mp
    (show D.Countable from countable_iUnion hc)
  let T : Test :=
    ⟨a, fun n k => β n (g k), M, δ, ⟨ha,hb⟩, fun n k => hβ n (g k), hδ, had⟩
  obtain ⟨k, hk⟩ := ht T
  have fit : Fits T v (e k) := hk ▸ hf k
  let ξ := name.symm k
  have hξ : name ξ = k := name.apply_symm_apply k
  have hgen : P.gen v ξ = (e k).vector v := by
    change (e (name ξ)).vector v = _
    rw [hξ]
  have hcols (η : Branch) : HasLimit fun n => β ((e k).r n) η := by
    by_cases h : η ∈ D
    · obtain ⟨l,rfl⟩ := hg h
      exact fit.obs l
    · refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)⟩
      exact (Function.notMem_support.mp
        (show η ∉ Function.support (β ((e k).r n)) from fun he =>
          h (mem_iUnion.mpr ⟨_,he⟩))).symm
  obtain ⟨z,c,hz,ho⟩ := fit.own
  obtain ⟨d,hd⟩ := hcols ξ
  refine ⟨ξ, fun i => (e k).r ∘ stride i, z, c + d, hz, fun i =>
    (e k).inc.comp (stride_inc i), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨b,hb'⟩ := fit.c0 x hx
    exact ⟨b, fun i => hb'.comp (stride_inc i).tendsto_atTop⟩
  · intro η hη
    have hne : name η ≠ k := fun heq => hη (name.injective (heq.trans hξ.symm))
    have hh := hother k (name η) hne
    rw [hk] at hh
    obtain ⟨b,hb'⟩ := hh.add (hcols η)
    exact ⟨b, fun i => hb'.comp (stride_inc i).tendsto_atTop⟩
  · intro i
    rw [hgen, add_right_comm c d]
    exact (ho i).add (hd.comp (stride_inc i).tendsto_atTop)

end BL.Q5
