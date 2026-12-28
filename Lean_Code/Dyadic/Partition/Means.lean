import Lean_Code.Dyadic.Partition.Geometry

/-!
# Dyadic conditional means

The sub-sigma-algebra at level n is the pullback along its finite address
map. Strong measurability for this pullback forces actual constancy on
each cell. This identifies the pointwise conditional expectation with
the ordinary cell average.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal
noncomputable section

namespace BL.Q8

abbrev RealLp (p : ℝ≥0∞) := ↥(Lp ℝ p (volume : Measure I))

@[instance_reducible] def gridMeas (n : ℕ) : MeasurableSpace I :=
  MeasurableSpace.comap (address n) inferInstance

theorem gridMeas_le (n : ℕ) : gridMeas n ≤ (inferInstance : MeasurableSpace I) :=
  (measurable_address n).comap_le

theorem gridMeas_region (n : ℕ) (i : Node n) : MeasurableSet[gridMeas n] (region ⟨n,i⟩) :=
  MeasurableSpace.measurableSet_comap.mpr ⟨{i}, measurableSet_singleton i, address_preimage n i⟩

theorem gridMeas_mono : Monotone gridMeas := by
  intro m n h
  let project : Node n → Node m := fun i => address m (leftPoint ⟨n,i⟩)
  have he : address m = project ∘ address n := by
    funext x
    exact address_coarser h (((address_eq_iff n _ _).mpr (leftPoint_mem ⟨n,address n x⟩)).symm)
  rw [gridMeas, he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_of_countable project).comap_le

theorem gridMeas_const {n : ℕ} {f : I → ℝ} (hf : StronglyMeasurable[gridMeas n] f)
    {i : Node n} {x y : I} (hx : x ∈ region ⟨n,i⟩) (hy : y ∈ region ⟨n,i⟩) :
    f x = f y := by
  obtain ⟨g, _, h⟩ := StronglyMeasurable.exists_eq_measurable_comp (f := address n) hf
  rw [h, Function.comp_apply, Function.comp_apply, (address_eq_iff _ _ _).mpr hx,
    (address_eq_iff _ _ _).mpr hy]

def cellAverage (c : Cell) (f : I → ℝ) : ℝ :=
  (volume.real (region c))⁻¹ * ∫ t in region c, f t

theorem cellAverage_congr {f g : I → ℝ} (c : Cell) (h : f =ᵐ[volume] g) :
    cellAverage c f = cellAverage c g := by
  rw [cellAverage, cellAverage, integral_congr_ae (ae_restrict_of_ae h)]

theorem condExp_cell {n : ℕ} {i : Node n} {f : I → ℝ} (hf : Integrable f volume)
    {x : I} (hx : x ∈ region ⟨n,i⟩) :
    volume[f | gridMeas n] x = cellAverage ⟨n,i⟩ f := by
  have he := setIntegral_condExp (gridMeas_le n) hf (gridMeas_region n i)
  have hc : EqOn (volume[f | gridMeas n]) (fun _ => volume[f | gridMeas n] x)
      (region ⟨n,i⟩) :=
    fun _ hy => gridMeas_const stronglyMeasurable_condExp hy hx
  rw [cellAverage, ← he, setIntegral_congr_fun (region_measurable _) hc, setIntegral_const,
    smul_eq_mul, inv_mul_cancel_left₀ (region_mass_pos _).ne']

theorem condExp_table (n : ℕ) {f : I → ℝ} (hf : Integrable f volume) :
    volume[f | gridMeas n] = fun x => cellAverage (branch x n) f := by
  funext x
  exact condExp_cell hf (mem_address n x)

theorem integral_cellAverage {f : I → ℝ} (hf : Integrable f volume)
    (n : ℕ) (i : Node n) : ∫ t in region ⟨n,i⟩, cellAverage (branch t n) f =
      ∫ t in region ⟨n,i⟩, f t := by
  rw [← condExp_table n hf]
  exact setIntegral_condExp (gridMeas_le n) hf (gridMeas_region n i)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem integrable_realLp (f : RealLp p) : Integrable f volume :=
  (Lp.memLp f).integrable (Fact.out : 1 ≤ p)

private def meanFn (n : ℕ) (f : RealLp p) : RealLp p :=
  ((Lp.memLp f).condExp (m := gridMeas n) (Fact.out : 1 ≤ p)).toLp _

private theorem meanFn_ae (n : ℕ) (f : RealLp p) :
    ⇑(meanFn p n f) =ᵐ[volume] volume[f | gridMeas n] := MemLp.coeFn_toLp _

private theorem meanFn_norm (n : ℕ) (f : RealLp p) : ‖meanFn p n f‖ ≤ ‖f‖ := by
  rw [meanFn, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_condExp_le_eLpNorm _ (Fact.out : 1 ≤ p))

/-- The dyadic averaging contraction on every Lp, including infinity. -/
def dyadicLp (n : ℕ) : RealLp p →L[ℝ] RealLp p :=
  LinearMap.mkContinuous
    ({ toFun := meanFn p n
       map_add' := by
         intro f g
         apply Lp.ext
         refine (meanFn_ae p n (f+g)).trans ?_
         refine (condExp_congr_ae (Lp.coeFn_add f g)).trans ?_
         refine (condExp_add (integrable_realLp p f) (integrable_realLp p g) (gridMeas n)).trans ?_
         exact ((meanFn_ae p n f).symm.add (meanFn_ae p n g).symm).trans
           (Lp.coeFn_add _ _).symm
       map_smul' := by
         intro c f
         apply Lp.ext
         refine (meanFn_ae p n (c • f)).trans ?_
         refine (condExp_congr_ae (Lp.coeFn_smul c f)).trans ?_
         refine (condExp_smul c (⇑f) (gridMeas n)).trans ?_
         refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
         filter_upwards [meanFn_ae p n f] with x hx
         simp only [Pi.smul_apply, hx] } : RealLp p →ₗ[ℝ] RealLp p)
    1 (fun f => by rw [one_mul]; exact meanFn_norm p n f)

theorem dyadicLp_condExp (n : ℕ) (f : RealLp p) :
    ⇑(dyadicLp p n f) =ᵐ[volume] volume[f | gridMeas n] :=
  meanFn_ae p n f

theorem dyadicLp_ae (n : ℕ) (f : RealLp p) :
    ⇑(dyadicLp p n f) =ᵐ[volume] (fun x => cellAverage (branch x n) f) := by
  rw [← condExp_table n (integrable_realLp p f)]
  exact dyadicLp_condExp _ _ _

theorem dyadicLp_cell (n : ℕ) (f : RealLp p) (i : Node n) :
    ⇑(dyadicLp p n f) =ᵐ[volume.restrict (region ⟨n,i⟩)] fun _ => cellAverage ⟨n,i⟩ f := by
  filter_upwards [ae_restrict_of_ae (dyadicLp_condExp p n f),
    ae_restrict_mem (region_measurable ⟨n,i⟩)] with x hx hm
  exact hx.trans (condExp_cell (integrable_realLp p f) hm)

theorem dyadicLp_norm (n : ℕ) (f : RealLp p) : ‖dyadicLp p n f‖ ≤ ‖f‖ :=
  meanFn_norm _ _ _

theorem dyadicLp_contraction (n : ℕ) : ‖dyadicLp p n‖ ≤ 1 :=
  (dyadicLp p n).opNorm_le_bound zero_le_one fun f => by
    rw [one_mul]; exact dyadicLp_norm p n f

theorem dyadicLp_mono (n : ℕ) : Monotone (dyadicLp p n) := by
  intro f g h
  apply (Lp.coeFn_le _ _).mp
  have hc := condExp_mono (m := gridMeas n) (integrable_realLp p f)
    (integrable_realLp p g) ((Lp.coeFn_le _ _).mpr h)
  exact (dyadicLp_condExp p n f).le.trans (hc.trans (dyadicLp_condExp p n g).symm.le)

theorem dyadicLp_tower (n m : ℕ) (f : RealLp p) :
    dyadicLp p n (dyadicLp p m f) = dyadicLp p (min n m) f := by
  apply Lp.ext
  refine (dyadicLp_condExp p n _).trans ((condExp_congr_ae (dyadicLp_condExp p m f)).trans ?_)
  rcases le_total n m with h | h
  · rw [min_eq_left h]
    exact (condExp_condExp_of_le (gridMeas_mono h) (gridMeas_le m)).trans
      (dyadicLp_condExp p n f).symm
  · rw [min_eq_right h]
    have hm : StronglyMeasurable[gridMeas n] (volume[f | gridMeas m]) :=
      stronglyMeasurable_condExp.mono (gridMeas_mono h)
    rw [condExp_of_stronglyMeasurable (gridMeas_le n) hm integrable_condExp]
    exact (dyadicLp_condExp p m f).symm

/-- The fixed L¹ version for function lattices included in L¹. -/
abbrev dyadic (n : ℕ) : RealLp 1 →L[ℝ] RealLp 1 := dyadicLp 1 n

theorem dyadic_ae (n : ℕ) (f : RealLp 1) :
    ⇑(dyadic n f) =ᵐ[volume] fun x => cellAverage (branch x n) f :=
  dyadicLp_ae 1 n f

theorem dyadic_tower (n m : ℕ) (f : RealLp 1) :
    dyadic n (dyadic m f) = dyadic (min n m) f := dyadicLp_tower 1 n m f

end BL.Q8
