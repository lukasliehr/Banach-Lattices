import Lean_Code.Dyadic.Basis.Hilbert
import Lean_Code.Dyadic.Basis.Lower
import Lean_Code.Dyadic.Basis.Reindex

/-! # The obstruction to unconditional bases in a separable reflexive lattice -/

open Filter Topology TopologicalSpace MeasureTheory
open scoped BL unitInterval
noncomputable section

namespace BL.Q6
open BL.Q8

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [HasSolidNorm X] [PosSMulMono ℝ X] in
theorem function_disjoint (h : FunctionLattice X) :
    ∃ x : ℕ → X, (∀ i, x i ≠ 0) ∧ Pairwise (fun i j => DisjointVec (x i) (x j)) := by
  obtain ⟨V,hi,ha,hI,hone⟩ := h
  let A (i : ℕ) := region (branch 0 i) \ region (branch 0 (i+1))
  have hm (i) : MeasurableSet (A i) := (region_measurable _).diff (region_measurable _)
  have hp (i) : 0 < volume.real (A i) := by
    unfold A
    rw [measureReal_sdiff (region_nested (Nat.le_succ i) _) (region_measurable _),
      region_mass,region_mass,level_branch,level_branch]
    change 0 < mesh i - mesh (i+1)
    rw [mesh_succ]
    linarith [mesh_pos i]
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rcases lt_or_gt_of_ne hij with h | h
    · exact ht.2 (region_nested h 0 ht'.1)
    · exact ht'.2 (region_nested h 0 ht.1)
  let y (i) := cut (hm i) (oneLp 1)
  have hy (i) : y i ∈ V.range := hI hone (cut_abs_le (hm i) _)
  have hne (i) : y i ≠ 0 := by
    apply norm_pos_iff.mp
    unfold y
    rw [cut_one,indicLp,norm_indicatorConstLp (by norm_num) (by norm_num)]
    simpa using hp i
  have hd : Pairwise (fun i j => DisjointVec (y i) (y j)) := by
    intro i j hij
    apply (cut_band (hm i)).disjoint ((cut_band (hm i)).idem _)
    unfold y
    rw [cut_inter]
    apply Lp.ext
    filter_upwards [cut_ae ((hm i).inter (hm j)) (oneLp 1),
      Lp.coeFn_zero ℝ 1 (volume : Measure I)] with t ht ht'
    rw [ht,ht',Set.indicator_of_notMem]
    · rfl
    exact fun h => Set.disjoint_left.mp (hdis hij) h.1 h.2
  choose x hx using hy
  change ∀ i, V (x i) = y i at hx
  have hmono : Monotone V := by
    intro u v huv
    have hh := ha (v-u)
    rw [abs_of_nonneg (sub_nonneg.mpr huv),map_sub] at hh
    exact sub_nonneg.mp (hh.ge.trans' (abs_nonneg _))
  refine ⟨x,fun i he => hne i ((hx i).symm.trans (by rw [he,map_zero])),?_⟩
  intro i j hij
  apply hi
  rw [map_zero]
  have hh : V (|x i| ⊓ |x j|) ≤ V |x i| ⊓ V |x j| :=
    le_inf (hmono inf_le_left) (hmono inf_le_right)
  rw [ha,ha,hx,hx] at hh
  exact le_antisymm (hh.trans_eq (hd hij))
    ((map_zero V).symm.le.trans (hmono (le_inf (abs_nonneg _) (abs_nonneg _))))

omit [HasSolidNorm X] [PosSMulMono ℝ X] [IsOrderedAddMonoid X] in
private theorem contradiction (hn : NoDisjointSpan X)
    (x : ℕ → X) (hx : ∀ i, x i ≠ 0) (hd : Pairwise fun i j => DisjointVec (x i) (x j))
    (h : (Submodule.span ℝ (Set.range x)).topologicalClosure.ClosedComplemented) : False := by
  let M := (Submodule.span ℝ (Set.range x)).topologicalClosure
  obtain ⟨T,ht⟩ := h
  refine hn x hx hd (M.subtypeL.comp T) ?_ (fun z => (T z).property)
  intro i
  exact congrArg Subtype.val
    (ht ⟨x i,Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩)

variable [CompleteSpace X] [SeparableSpace X]

/-- Every separable reflexive lattice with an unconditional basis and
infinitely many disjoint nonzero vectors has a complemented disjoint span.
No representation as a function ideal is used here. -/
theorem alternative_of_disjoint (hr : Reflexive X) (x : ℕ → X)
    (hx : ∀ i, x i ≠ 0) (hd : Pairwise fun i j => DisjointVec (x i) (x j))
    {v : ι → X} (hv : basis v) : ¬NoDisjointSpan X := by
  intro hn
  by_cases hf : FiniteDimensional ℝ X
  · exact contradiction hn x hx hd (Submodule.ClosedComplemented.of_finiteDimensional _)
  obtain ⟨b₀⟩ := nat_basis hv hf
  obtain ⟨b,hb⟩ := normalize b₀
  obtain ⟨K,hK,hk,_⟩ := projections b hb
  obtain ⟨C,hC,hc⟩ := square_bound hr hn b hK (fun i => (hk i).2)
  obtain ⟨B,_,hB⟩ := dual_basis b hr
  let _ := hr.separableDual
  have hu (i) : ‖B.coord i‖ ≤ 1 := by rw [hB,incl_norm,hb]
  obtain ⟨D,hD,hh⟩ := square_bound hr.dual (dualProjection hr hn) B zero_lt_one hu
  exact contradiction hn x hx hd (square_complemented b B hB hC hD hc hh _
    (Submodule.span ℝ (Set.range x)).isClosed_topologicalClosure)

/-- The function lattice version supplies the disjoint sequence by
taking differences along one dyadic branch. -/
theorem alternative (hr : Reflexive X) (hX : FunctionLattice X)
    {v : ι → X} (hv : basis v) : ¬NoDisjointSpan X := by
  obtain ⟨x,hx,hd⟩ := function_disjoint hX
  exact alternative_of_disjoint hr x hx hd hv

theorem noBasis (hr : Reflexive X) (hX : FunctionLattice X) (hn : NoDisjointSpan X)
    (v : ι → X) : ¬basis v := fun hv => alternative hr hX hv hn

theorem noSchauderBasis (hr : Reflexive X) (hX : FunctionLattice X) (hn : NoDisjointSpan X)
    (ι : Type*) : IsEmpty (UnconditionalSchauderBasis ι ℝ X) :=
  ⟨fun b => noBasis hr hX hn b.basis (basis_of_schauder b)⟩

end BL.Q6
