import Lean_Code.Dyadic.Partition.Hypotheses

/-! # Lifting measurable cuts to a normed function ideal -/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q8

theorem cut_Iic_sub {s t : I} (hst : s ≤ t) (f : RealLp 1) :
    cut (measurableSet_Iic (a := t)) f - cut (measurableSet_Iic (a := s)) f =
      cut (measurableSet_Ioc (a := s) (b := t)) f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (cut (measurableSet_Iic (a := t)) f)
    (cut (measurableSet_Iic (a := s)) f), cut_ae (measurableSet_Iic (a := t)) f,
    cut_ae (measurableSet_Iic (a := s)) f, cut_ae (measurableSet_Ioc (a := s) (b := t)) f]
    with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
  rcases le_or_gt x s with h | h
  · simp [h, h.trans hst, not_lt.mpr h]
  · by_cases ht : x ≤ t <;> simp [h, h.not_ge, ht]

theorem cut_Iic_zero (f : RealLp 1) : cut (measurableSet_Iic (a := (0 : I))) f = 0 := by
  have hn : ∀ᵐ x ∂(volume : Measure I), x ∉ Iic (0 : I) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (show volume (Iic (0 : I)) = 0 by rw [unitInterval.volume_Iic]; simp)
  apply Lp.ext
  filter_upwards [hn, cut_ae (measurableSet_Iic (a := (0 : I))) f, Lp.coeFn_zero ℝ 1 volume]
    with x hx h1 h2
  rw [h1, h2, indicator_of_notMem hx]
  rfl

theorem cut_Iic_one (f : RealLp 1) : cut (measurableSet_Iic (a := (1 : I))) f = f := by
  apply Lp.ext
  filter_upwards [cut_ae (measurableSet_Iic (a := (1 : I))) f] with x hx
  rw [hx, indicator_of_mem (show x ∈ Iic (1 : I) from x.property.2)]

theorem measurable_support (f : RealLp 1) : MeasurableSet (Function.support (⇑f)) :=
  measurableSet_support (Lp.stronglyMeasurable f).measurable

theorem cut_support (f : RealLp 1) : cut (measurable_support f) f = f := by
  apply Lp.ext
  exact (cut_ae _ _).trans (Filter.EventuallyEq.of_eq indicator_support)

private theorem cut_kill {x y : RealLp 1} (h : DisjointVec x y) (z : RealLp 1) :
    cut (measurable_support x) (cut (measurable_support y) z) = 0 := by
  apply Lp.ext
  have hn : ∀ᵐ t ∂(volume : Measure I), x t = 0 ∨ y t = 0 := by
    filter_upwards [Lp.coeFn_inf |x| |y|, Lp.coeFn_abs x, Lp.coeFn_abs y, Lp.coeFn_zero ℝ 1 volume]
      with t ht hx hy h0
    rw [show |x| ⊓ |y| = 0 from h, h0, Pi.inf_apply, hx, hy] at ht
    have hz : (0 : ℝ) = |x t| ⊓ |y t| := ht
    by_contra! hne
    exact (lt_irrefl (0 : ℝ)) ((lt_min (abs_pos.mpr hne.1) (abs_pos.mpr hne.2)).trans_eq hz.symm)
  filter_upwards [hn, cut_ae (measurable_support x) (cut (measurable_support y) z),
    cut_ae (measurable_support y) z, Lp.coeFn_zero ℝ 1 volume] with t ht hx hy h0
  rw [h0, hx]
  by_cases he : x t = 0
  · exact indicator_of_notMem (show t ∉ Function.support (⇑x) from not_not.mpr he) _
  · rw [indicator_of_mem (show t ∈ Function.support (⇑x) from he), hy,
      indicator_of_notMem (show t ∉ Function.support (⇑y) from not_not.mpr (ht.resolve_left he))]
    rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

structure CutSystem (V : X →L[ℝ] RealLp 1) where
  proj : ∀ {A : Set I}, MeasurableSet A → X →L[ℝ] X
  band : ∀ {A : Set I} (h : MeasurableSet A), IsBandProjection (proj h)
  intertwine : ∀ {A : Set I} (h : MeasurableSet A) x, V (proj h x) = cut h (V x)
  inj : Function.Injective V
  lattice : ∀ x, V |x| = |V x|

omit [PosSMulMono ℝ X] [HasSolidNorm X] in
theorem ideal_le_iff {V : X →L[ℝ] RealLp 1} (hV : Function.Injective V)
    (hav : ∀ x, V |x| = |V x|) (x y : X) : V x ≤ V y ↔ x ≤ y := by
  rw [← sub_nonneg, ← map_sub]
  conv_rhs => rw [← sub_nonneg]
  constructor
  · intro h
    exact (abs_nonneg _).trans_eq (hV ((hav _).trans (abs_of_nonneg h)))
  · intro h
    exact (abs_nonneg _).trans_eq ((hav _).symm.trans (congrArg V (abs_of_nonneg h)))

omit [PosSMulMono ℝ X] in
theorem lift_cuts (V : X →L[ℝ] RealLp 1) (hV : Function.Injective V)
    (hav : ∀ x, V |x| = |V x|) (hid : IsLatticeIdeal V.range) :
    Nonempty (CutSystem V) := by
  have h (A : Set I) (hA : MeasurableSet A) (x : X) : ∃ y : X, V y = cut hA (V x) :=
    hid (show V x ∈ V.range from ⟨x, rfl⟩) (cut_abs_le hA (V x))
  choose f hf using h
  let T (A : Set I) (hA : MeasurableSet A) : X →L[ℝ] X :=
    LinearMap.mkContinuous
      ({ toFun := f A hA
         map_add' := fun x y => hV (by simp only [map_add, hf])
         map_smul' := fun c x => hV (by simp only [RingHom.id_apply, map_smul, hf]) } : X →ₗ[ℝ] X)
      1 (by
        intro x
        rw [one_mul]
        apply norm_le_norm_of_abs_le_abs
        apply (ideal_le_iff hV hav _ _).mp
        change V |f A hA x| ≤ _
        rw [hav, hav, hf]
        exact cut_abs_le _ _)
  have he (A : Set I) (hA : MeasurableSet A) (x : X) : V (T A hA x) = cut hA (V x) :=
    hf A hA x
  refine ⟨fun {A} h => T A h, ?_, fun {_} h => he _ h, hV, hav⟩
  intro A hA
  constructor
  · intro x hx
    apply (ideal_le_iff hV hav _ _).mp
    rw [map_zero, he]
    exact (cut_band hA).pos (by simpa using (ideal_le_iff hV hav _ _).mpr hx)
  · intro x hx
    apply (ideal_le_iff hV hav _ _).mp
    rw [he]
    exact (cut_band hA).le (by simpa using (ideal_le_iff hV hav _ _).mpr hx)
  · intro x
    apply hV
    rw [he, he, (cut_band hA).idem]

namespace CutSystem

omit [PosSMulMono ℝ X] [HasSolidNorm X]

variable {V : X →L[ℝ] RealLp 1} (S : CutSystem V)

def component (x : X) : X →L[ℝ] X := S.proj (measurable_support (V x))

omit [IsOrderedAddMonoid X] in
theorem component_band (x : X) : IsBandProjection (S.component x) := S.band _

omit [IsOrderedAddMonoid X] in
theorem component_self (x : X) : S.component x x = x :=
  S.inj ((S.intertwine _ _).trans (cut_support (V x)))

theorem component_kill {x y : X} (h : DisjointVec x y) (z : X) :
    S.component x (S.component y z) = 0 := by
  have hd : DisjointVec (V x) (V y) := by
    unfold DisjointVec
    rw [← S.lattice, ← S.lattice, inf_eq_half_smul_add_sub_abs_sub' ℝ,
      ← map_sub, ← S.lattice, ← map_add, ← map_sub, ← map_smul,
      ← inf_eq_half_smul_add_sub_abs_sub' ℝ, show |x| ⊓ |y| = 0 from h, map_zero]
  apply S.inj
  rw [component, component, S.intertwine, S.intertwine, map_zero]
  exact cut_kill hd _

theorem component_other {x y : X} (h : DisjointVec x y) : S.component x y = 0 :=
  (congrArg (S.component x) (S.component_self y).symm).trans (S.component_kill h y)

def initial (t : I) := S.proj (measurableSet_Iic (a := t))

omit [IsOrderedAddMonoid X] in
theorem initial_band (t : I) : IsBandProjection (S.initial t) := S.band _

omit [IsOrderedAddMonoid X] in
theorem initial_image (t : I) (x : X) :
    V (S.initial t x) = cut (measurableSet_Iic (a := t)) (V x) :=
  S.intertwine _ _

omit [IsOrderedAddMonoid X] in
theorem initial_zero (x : X) : S.initial 0 x = 0 := by
  apply S.inj
  rw [S.initial_image, cut_Iic_zero, map_zero]

omit [IsOrderedAddMonoid X] in
theorem initial_one (x : X) : S.initial 1 x = x :=
  S.inj ((S.initial_image _ _).trans (cut_Iic_one _))

omit [IsOrderedAddMonoid X] in
theorem continuous_initial (hsmall : SmallCuts V) (x : X) :
    Continuous (fun t : I => S.initial t x) := by
  apply Metric.continuous_iff.mpr
  intro t ε hε
  obtain ⟨δ, hδ, he⟩ := hsmall x ε hε
  have bound (u v : I) (h : u ≤ v) (hd : dist v u < δ) :
      dist (S.initial v x) (S.initial u x) < ε := by
    have hu : (u : ℝ) ≤ v := h
    have hvol : volume.real (Ioc u v) < δ := by
      rwa [measureReal_def, unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu),
        ← abs_of_nonneg (sub_nonneg.mpr hu), ← Real.dist_eq, ← Subtype.dist_eq]
    rw [dist_eq_norm]
    exact he _ measurableSet_Ioc hvol _ (by rw [map_sub, S.initial_image, S.initial_image,
      cut_Iic_sub h])
  refine ⟨δ,hδ,fun s hs => ?_⟩
  rcases le_total t s with h | h
  · exact bound t s h hs
  · rw [dist_comm]
    exact bound s t h ((dist_comm _ _).trans_lt hs)

omit [IsOrderedAddMonoid X] in
theorem halfway (hsmall : SmallCuts V) (x : X) (f : X →L[ℝ] ℝ) (hf : f x = 1) :
    ∃ t : I, f (S.initial t x) = 1/2 := by
  have hc : Continuous (fun t => f (S.initial t x)) := f.continuous.comp (S.continuous_initial hsmall x)
  apply intermediate_value_univ (0 : I) (1 : I) hc
  simp only [mem_Icc, initial_zero, initial_one, map_zero, hf]
  norm_num

end CutSystem
end BL.Q8
