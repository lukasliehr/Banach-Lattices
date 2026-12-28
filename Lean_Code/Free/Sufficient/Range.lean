import Lean_Code.Free.Sufficient.Integral
import Lean_Code.Free.WLD.Basis

/-! # Countable supports and separability of operator ranges -/

open Set MeasureTheory

namespace BL.F8
universe u v

/-- The same linearly dense set works for all operators and all measures. -/
def CommonSupport (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ G : Set E, Bornology.IsBounded G ∧ Dense ((Submodule.span ℝ G) : Set E) ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) (T : E →L[ℝ] Lp ℝ 1 μ),
      {x : E | x ∈ G ∧ T x ≠ 0}.Countable

/-- The range has the subspace topology, and need not be closed. -/
def WLDAndSeparable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  WLD E ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) (T : E →L[ℝ] Lp ℝ 1 μ),
      TopologicalSpace.IsSeparable (Set.range T)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pull back a countable separating family obtained by norming a dense
subset of the range. -/
theorem countable_of_separable_range {G : Set E} (hg : Support.Sparse G)
    (T : E →L[ℝ] Y) (ht : TopologicalSpace.IsSeparable (Set.range T)) :
    {x : E | x ∈ G ∧ T x ≠ 0}.Countable := by
  obtain ⟨D, _, hc, hd⟩ := ht.exists_countable_dense_subset
  choose f hf he using fun y : Y => exists_dual_vector'' ℝ y
  have hcount : (⋃ y ∈ D, {x : E | x ∈ G ∧ ((f y).comp T) x ≠ 0}).Countable :=
    hc.biUnion fun y _ => hg ((f y).comp T)
  apply hcount.mono
  rintro x ⟨hx, hne⟩
  by_contra hn
  have hk (y : Y) (hy : y ∈ D) : f y (T x) = 0 := by
    by_contra h
    exact hn (mem_iUnion₂.mpr ⟨y, hy, hx, h⟩)
  let B := {z : Y | ‖z‖ ≤ ‖z - T x‖}
  have hclosed : IsClosed B :=
    isClosed_le continuous_norm (continuous_id.sub continuous_const).norm
  have hsub : D ⊆ B := by
    intro y hy
    have hu := (f y).le_of_opNorm_le (hf y) (y - T x)
    change ‖y‖ ≤ ‖y - T x‖
    simpa [map_sub, hk y hy, he] using hu
  have heq : ‖T x‖ ≤ ‖T x - T x‖ := closure_minimal hsub hclosed (hd ⟨x, rfl⟩)
  exact hne (norm_le_zero_iff.mp (by simpa using heq))

/-- If the operator has countable support on a linearly dense set, its
range lies in the closed span of countably many vectors. -/
theorem separable_range_of_countable {G : Set E}
    (hd : Dense ((Submodule.span ℝ G) : Set E)) (T : E →L[ℝ] Y)
    (hc : {x : E | x ∈ G ∧ T x ≠ 0}.Countable) :
    TopologicalSpace.IsSeparable (Set.range T) := by
  let D := T '' {x : E | x ∈ G ∧ T x ≠ 0}
  have hD : D.Countable := hc.image T
  have hG : G ⊆ (Submodule.span ℝ D).comap T.toLinearMap := by
    intro x hx
    change T x ∈ Submodule.span ℝ D
    by_cases hz : T x = 0
    · rw [hz]
      exact Submodule.zero_mem _
    exact Submodule.subset_span (mem_image_of_mem T ⟨hx, hz⟩)
  have hmap : Set.MapsTo T (Submodule.span ℝ G : Set E) (Submodule.span ℝ D : Set Y) :=
    fun _ hx => (Submodule.span_le.mpr hG) hx
  apply (hD.isSeparable.span (R := ℝ)).closure.mono
  rintro _ ⟨x, rfl⟩
  exact hmap.closure T.continuous (hd x)

/-- A single nonzero L¹ vector in the prescribed universe is enough to
test all scalar-valued functionals. -/
private theorem nonzero_L1 :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (μ : Measure Ω) (y : Lp ℝ 1 μ), y ≠ 0 := by
  let Ω := PUnit.{v+1}
  let : MeasurableSpace Ω := ⊤
  let μ : Measure Ω := Measure.dirac PUnit.unit
  refine ⟨Ω, inferInstance, μ, Lp.const 1 μ (1 : ℝ), ?_⟩
  apply norm_ne_zero_iff.mp
  rw [Lp.norm_const _ _ _ one_ne_zero]
  simp [μ, Measure.real]

/-- For F8, conditions (2) and (3) are equivalent for measures on any
fixed universe of sample spaces. -/
theorem separableRangeIff (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WLDAndSeparable.{u,v} E ↔ CommonSupport.{u,v} E := by
  constructor
  · rintro ⟨⟨G, hb, hd, hg⟩, hs⟩
    exact ⟨G, hb, hd, fun Ω _ μ T => countable_of_separable_range hg T (hs Ω μ T)⟩
  · rintro ⟨G, hb, hd, hs⟩
    refine ⟨⟨G, hb, hd, ?_⟩, fun Ω _ μ T => separable_range_of_countable hd T (hs Ω μ T)⟩
    obtain ⟨Ω, _, μ, y, hy⟩ := nonzero_L1.{v}
    intro f
    apply (hs Ω μ (f.smulRight y)).mono
    exact fun _ hx => ⟨hx.1, smul_ne_zero hx.2 hy⟩

end BL.F8
