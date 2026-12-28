import Mathlib

/-!
# Compact approximation by contractions

Pointwise approximation on a dense subset suffices for convergence on each
compact set. The operator-norm consequence applies to postcomposition with
the approximants, even when the compact operator has a different domain.
-/

open Filter Topology

namespace BL

/-- The metric approximation property over the real field. -/
def HasMetricApproximationProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : X →L[ℝ] X, FiniteDimensional ℝ (LinearMap.range T.toLinearMap) ∧
      ‖T‖ ≤ 1 ∧ ∀ x ∈ K, ‖T x - x‖ < ε

section Contractions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} {l : Filter ι} {T : ι → X →L[ℝ] X}

theorem contractions_uniformOnCompact_of_dense
    (hT : ∀ i, ‖T i‖ ≤ 1) {D : Set X} (hD : Dense D)
    (hpt : ∀ x ∈ D, Tendsto (fun i => T i x) l (𝓝 x))
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x => T i x) id l K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.mp hD x (ε / 3) hδ
  have hx : x ∈ Metric.ball y (ε / 3) := by
    rw [Metric.mem_ball, dist_comm]
    exact hy
  refine ⟨Metric.ball y (ε / 3), mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hpt y hyD) (ε / 3) hδ] with i hi
  intro z hz
  have hz' := Metric.mem_ball.mp hz
  have hdist : dist (T i y) (T i z) ≤ dist z y := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using (T i).le_of_opNorm_le (hT i) (z - y)
  apply (dist_triangle4 z y (T i y) (T i z)).trans_lt
  rw [dist_comm y (T i y)]
  linarith

theorem contractions_uniformOnCompact
    (hT : ∀ i, ‖T i‖ ≤ 1) (hpt : ∀ x, Tendsto (fun i => T i x) l (𝓝 x))
    {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x => T i x) id l K :=
  contractions_uniformOnCompact_of_dense hT dense_univ (fun x _ => hpt x) hK

/-- Choose one finite-rank contraction for the whole compact set. -/
theorem metricApproximation_of_contractions [l.NeBot]
    (hfin : ∀ i, FiniteDimensional ℝ (LinearMap.range (T i).toLinearMap))
    (hT : ∀ i, ‖T i‖ ≤ 1) (hpt : ∀ x, Tendsto (fun i => T i x) l (𝓝 x)) :
    HasMetricApproximationProperty X := by
  intro K hK ε hε
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (contractions_uniformOnCompact hT hpt hK) ε hε).exists
  refine ⟨T i, hfin i, hT i, fun x hx => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hi x hx

/-- A compact image of the unit ball gives convergence in operator norm. -/
theorem contractions_compact_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hT : ∀ i, ‖T i‖ ≤ 1) (hpt : ∀ x, Tendsto (fun i => T i x) l (𝓝 x))
    (S : Y →L[ℝ] X) (hS : IsCompactOperator S) :
    Tendsto (fun i => (T i).comp S) l (𝓝 S) := by
  have hK : IsCompact (closure (S '' Metric.closedBall 0 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := S.toLinearMap) hS 1
  have huc := contractions_uniformOnCompact hT hpt hK
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huc (ε / 2) hδ] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le ?_)
    (half_lt_self hε)
  intro x hx
  have hx' : S x ∈ closure (S '' Metric.closedBall 0 1) :=
    subset_closure ⟨x, by simpa [Metric.mem_closedBall] using hx.le, rfl⟩
  rw [sub_apply, ContinuousLinearMap.comp_apply, ← dist_eq_norm, dist_comm]
  exact (hi (S x) hx').le

end Contractions

end BL
