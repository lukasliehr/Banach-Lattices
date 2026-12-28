import Lean_Code.Dyadic.Bands.Finite

/-! # The binary tree of interval projections and a negative-index branch -/

open Filter Topology MeasureTheory Finset
open scoped BL
noncomputable section

namespace BL.Q3
open Q8 Q8.Spec Q8.Spec.Space
variable {P : Spec}

def cellOp (P : Spec) (i : Cell) := P.restrict (region_measurable i)
def childL (i : Cell) : Cell := ⟨i.1+1,leftChild i.2⟩
def childR (i : Cell) : Cell := ⟨i.1+1,rightChild i.2⟩

theorem cellOp_band (P : Spec) (i : Cell) : IsBandProjection (cellOp P i) :=
  restrict_band _

theorem cellOp_root (P : Spec) : cellOp P root = ContinuousLinearMap.id ℝ P.Space := by
  apply ContinuousLinearMap.ext
  intro x
  apply Space.ext
  change cut (region_measurable root) x.val = x.val
  apply Lp.ext
  simpa only [root,region_root,Set.indicator_univ] using cut_ae (region_measurable root) x.val

theorem cellOp_children (P : Spec) (i : Cell) :
    cellOp P i = cellOp P (childL i) + cellOp P (childR i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Space.ext
  change cut (region_measurable i) x.val =
    cut (region_measurable (childL i)) x.val + cut (region_measurable (childR i)) x.val
  apply Lp.ext
  have hdis : Disjoint (region (childL i)) (region (childR i)) :=
    region_disjoint _ (children_ne i.2)
  have he : region i = region (childL i) ∪ region (childR i) := region_children i.2
  filter_upwards [Lp.coeFn_add (cut (region_measurable (childL i)) x.val)
    (cut (region_measurable (childR i)) x.val),cut_ae (region_measurable i) x.val,
    cut_ae (region_measurable (childL i)) x.val,cut_ae (region_measurable (childR i)) x.val]
    with t ht ht' hl hr
  rw [ht,ht',Pi.add_apply,hl,hr,he,Set.indicator_union_of_disjoint hdis]

/-- Every sequence of unit vectors on cells of increasing depth is
coordinate null by the uniform small-set estimate. -/
theorem deep_null (h : P.SquareBound) (hr : P.Regular)
    (ht : UniformTail (oneVector h) (φ P)) {I : ℕ → Cell} (hi : ∀ i, i ≤ (I i).1)
    {x : ℕ → P.Space} (hx : ∀ i, ‖x i‖ = 1) (hs : ∀ i, cellOp P (I i) (x i) = x i) :
    CoordNull P.profile x := by
  apply hr _ ⟨1,fun i => (hx i).le⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := small_cells h ht (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu := hN (I n) (hn.trans (hi n)) (x n) (hx n).le
  change ‖(cellOp P (I n) (x n)).val‖ ≤ _ at hu
  rw [hs] at hu
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  exact hu.trans_lt (half_lt_self hε)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]

theorem branch_vectors (hr : P.Regular) (hl : P.Local) (hc : P.Chain)
    (hs : Inessential (K P.profile)) (U : P.Space ≃L[ℝ] Y) (hy : Reflexive Y)
    {R : Y →L[ℝ] Y} (hR : IsBandProjection R) (hna : AtomlessOn R)
    (hne : R ≠ ContinuousLinearMap.id ℝ Y) (hfd : FiniteDimensional ℝ (bandCompl R).range) :
    ∃ (I : ℕ → Cell) (x : ℕ → P.Space) (Q : ℕ → P.Space →L[ℝ] P.Space),
      (∀ i, (I i).1 = i) ∧ (∀ i, ‖x i‖ = 1) ∧
      (∀ i, cellOp P (I i) (x i) = x i) ∧
      (∀ i, K P.profile (cellOp P (I i) - Q i)) ∧
      ∀ i B, IsBandProjection B → Q i (U.symm (sign B (R (U (x i))))) = 0 := by
  obtain ⟨D,hroot,hcom,hfix,hpair⟩ := projections hy hR hna hfd hs U
  let T (i : Cell) := D (cellOp P i)
  have hp (i) : ProjectionPair (K P.profile) (cellOp P i) (T i) :=
    hpair _ (ContinuousLinearMap.ext (cellOp_band P i).idem) (cell_commutator hr hl hc i)
  have hne' : T root ≠ ContinuousLinearMap.id ℝ P.Space := by
    intro he
    unfold T at he
    rw [cellOp_root,hroot,← transport_id U] at he
    exact hne ((transport U).injective he)
  have he (i) : T i = T (childL i) + T (childR i) := by
    unfold T
    rw [cellOp_children P i,map_add]
  obtain ⟨I,x,h₀,hc',hx⟩ := negative_branch hs (cellOp P) T root childL childR hp
    (cellOp_root P) (cellOp_children P) he ((hp root).root_defect hs (cellOp_root P) hne')
  refine ⟨I,x,T ∘ I,?_,fun i => (hx i).2.1,fun i => (hx i).2.2.1,fun i => (hp _).diff,?_⟩
  · intro i
    induction i with
    | zero => rw [h₀]; rfl
    | succ i ih =>
      rcases hc' i with h | h <;> rw [h] <;> exact congrArg Nat.succ ih
  intro i B hb
  have hz : D (cellOp P (I i)) (x i) = 0 := (hx i).2.2.2
  have hmul : U.symm (sign B (R (U (x i)))) =
      transport U (sign B) (transport U R (x i)) := by rw [transport_apply,apply_transport]
  rw [hmul]
  change D _ _ = _
  rw [hcom _ _ hb,hfix,hz,map_zero]

end BL.Q3
