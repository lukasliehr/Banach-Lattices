import Lean_Code.Dyadic.Partition.Means

/-!
# Finite tables, rank and approximation on all finite Lp spaces
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal
noncomputable section

namespace BL.Q8

/-- The indicator of a cell, represented in Lp. -/
def cellIndicator (p : ℝ≥0∞) (c : Cell) : RealLp p :=
  indicatorConstLp p (region_measurable c) (measure_ne_top volume _) (1 : ℝ)

theorem cellIndicator_ae (p : ℝ≥0∞) (c : Cell) :
    ⇑(cellIndicator p c) =ᵐ[volume] (region c).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

theorem cellIndicator_norm (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ∞) (c : Cell) :
    ‖cellIndicator p c‖ = (mesh c.1) ^ (1 / p.toReal) := by
  rw [cellIndicator, norm_indicatorConstLp hp hp', norm_one, one_mul, region_mass]
  rfl

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The synthesis map for the finite table of a dyadic step function. -/
def tableLp (n : ℕ) : (Node n → ℝ) →ₗ[ℝ] RealLp p where
  toFun a := ∑ i, a i • cellIndicator p ⟨n,i⟩
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

omit [Fact (1 ≤ p)] in
theorem tableLp_apply (n : ℕ) (a : Node n → ℝ) :
    tableLp p n a = ∑ i, a i • cellIndicator p ⟨n,i⟩ := rfl

omit [Fact (1 ≤ p)] in
theorem tableLp_ae (n : ℕ) (a : Node n → ℝ) :
    ⇑(tableLp p n a) =ᵐ[volume] fun x => a (address n x) := by
  classical
  have he : ∀ᵐ x ∂(volume : Measure I), ∀ i : Node n,
      (a i • cellIndicator p ⟨n,i⟩ : RealLp p) x =
        if address n x = i then a i else 0 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (a i) (cellIndicator p ⟨n,i⟩), cellIndicator_ae p ⟨n,i⟩]
      with x hx he
    rw [hx, Pi.smul_apply, he, smul_eq_mul, Set.indicator_apply]
    simp only [address_eq_iff]
    split <;> simp
  rw [tableLp_apply]
  filter_upwards [he, Lp.coeFn_finsetSum Finset.univ (fun i => a i • cellIndicator p ⟨n,i⟩)]
    with x h hs
  rw [hs, Finset.sum_apply]
  simp [h]

theorem dyadicLp_table (n : ℕ) (f : RealLp p) :
    dyadicLp p n f = tableLp p n (fun i => cellAverage ⟨n,i⟩ f) :=
  Lp.ext ((dyadicLp_ae p n f).trans (tableLp_ae p n (fun i => cellAverage ⟨n,i⟩ f)).symm)

theorem dyadicLp_sum (n : ℕ) (f : RealLp p) :
    dyadicLp p n f = ∑ i : Node n, cellAverage ⟨n,i⟩ f • cellIndicator p ⟨n,i⟩ :=
  dyadicLp_table _ _ _

theorem dyadicLp_finite (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (dyadicLp p n).toLinearMap) := by
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (tableLp p n))
  rintro _ ⟨f, rfl⟩
  exact ⟨_, (dyadicLp_table p n f).symm⟩

theorem dyadic_finite (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (dyadic n).toLinearMap) :=
  dyadicLp_finite 1 n

theorem dyadicLp_fixes {m n : ℕ} (hmn : m ≤ n) (a : Node m → ℝ) :
    dyadicLp p n (tableLp p m a) = tableLp p m a := by
  have h₁ : Measurable[gridMeas m] (address m) := measurable_iff_comap_le.mpr le_rfl
  have h₂ : StronglyMeasurable[gridMeas n] (fun x => a (address m x)) :=
    ((measurable_of_countable a).comp h₁).stronglyMeasurable.mono (gridMeas_mono hmn)
  have he := tableLp_ae p m a
  have hi := (integrable_congr he).mp (integrable_realLp p _)
  apply Lp.ext
  refine (dyadicLp_condExp p n _).trans ((condExp_congr_ae he).trans ?_)
  rw [condExp_of_stronglyMeasurable (gridMeas_le n) h₂ hi]
  exact he.symm

def dyadicSteps : Set (RealLp p) :=
  {x | ∃ (n : ℕ) (a : Node n → ℝ), x = tableLp p n a}

theorem mem_dyadicSteps (n : ℕ) (f : RealLp p) : dyadicLp p n f ∈ dyadicSteps p :=
  ⟨n, _, dyadicLp_table p n f⟩

theorem tendsto_table (g : C(I, ℝ)) :
    Tendsto (fun n => tableLp p n (fun i => g (leftPoint ⟨n,i⟩))) atTop
      (𝓝 (ContinuousMap.toLp p volume ℝ g)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) _ (half_pos hε)
  filter_upwards [mesh_tendsto.eventually_lt_const hδ] with n hn
  let a := fun i : Node n => g (leftPoint ⟨n,i⟩)
  let f := ContinuousMap.toLp p volume ℝ g
  have he : ∀ᵐ x ∂(volume : Measure I), ‖(tableLp p n a - f : RealLp p) x‖ ≤ ε/2 := by
    filter_upwards [Lp.coeFn_sub (tableLp p n a) f, tableLp_ae p n a,
      ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℝ) volume g] with x hx ha hg
    change f x = g x at hg
    rw [hx, Pi.sub_apply, ha, hg, ← dist_eq_norm]
    exact (hu ((region_dist (leftPoint_mem _) (mem_address n x)).trans_lt hn)).le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (half_pos hε).le he

/-- Dyadic step functions are dense in every finite Lp on the unit interval. -/
theorem dyadicSteps_dense (hp : p ≠ ∞) : Dense (dyadicSteps p) := by
  have hd := ContinuousMap.toLp_denseRange ℝ (volume : Measure I) ℝ hp
  intro f
  refine closure_minimal ?_ isClosed_closure (hd f)
  rintro _ ⟨g, rfl⟩
  exact mem_closure_of_tendsto (tendsto_table p g)
    (Eventually.of_forall (fun n => ⟨n, _, rfl⟩))

/-- The contraction estimate transfers convergence from step functions
to all of Lp. -/
theorem tendsto_dyadicLp (hp : p ≠ ∞) (f : RealLp p) :
    Tendsto (fun n => dyadicLp p n f) atTop (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨g, hg, m, a, rfl⟩ := Metric.dense_iff.mp (dyadicSteps_dense p hp) f _ (half_pos hε)
  filter_upwards [eventually_ge_atTop m] with n hn
  let g := tableLp p m a
  have hg' : dist g f < ε/2 := hg
  have hu : dist (dyadicLp p n f) g ≤ dist g f := by
    calc
      _ = dist (dyadicLp p n f) (dyadicLp p n g) := by rw [show dyadicLp p n g = g from dyadicLp_fixes p hn a]
      _ ≤ dist f g := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact dyadicLp_norm p n _
      _ = dist g f := dist_comm _ _
  exact (dist_triangle _ g f).trans_lt (by linarith)

theorem tendsto_dyadic (f : RealLp 1) :
    Tendsto (fun n => dyadic n f) atTop (𝓝 f) := tendsto_dyadicLp 1 (by norm_num) f

theorem tendsto_dyadic_two (f : RealLp 2) :
    Tendsto (fun n => dyadicLp 2 n f) atTop (𝓝 f) := tendsto_dyadicLp 2 (by norm_num) f

theorem dyadicSteps_dense_two : Dense (dyadicSteps 2) := dyadicSteps_dense 2 (by norm_num)

end BL.Q8
