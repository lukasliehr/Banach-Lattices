import Lean_Code.Dyadic.Space.Regular
import Lean_Code.Dyadic.Partition.Cut
import Lean_Code.Dyadic.Reflexive.Interval
import Lean_Code.Dyadic.Reflexive.Basics

/-! # The inclusion of square integrable functions -/

open Filter Topology MeasureTheory Set
open scoped BL ENNReal
noncomputable section
namespace BL.Q8

theorem square_separable : TopologicalSpace.SeparableSpace SquareSpace :=
  (ContinuousMap.toLp_denseRange ℝ μI ℝ (by simp : (2 : ℝ≥0∞) ≠ ⊤)).separableSpace
    (ContinuousMap.toLp 2 μI ℝ).continuous

/-- Polynomials stay distinct as equivalence classes for interval measure. -/
theorem square_infinite : ¬ FiniteDimensional ℝ SquareSpace := by
  let L := (ContinuousMap.toLp 2 μI ℝ (E := ℝ)).toLinearMap.comp
    (Polynomial.toContinuousMapOnAlgHom unitInterval).toLinearMap
  have hi : Function.Injective L := by
    intro p q he
    have hu : ∀ᵐ t : unitInterval ∂μI, p.eval t.val = q.eval t.val := by
      let g := Polynomial.toContinuousMapOnAlgHom unitInterval
      have hp := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μI (g p)
      have hq := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μI (g q)
      change ContinuousMap.toLp 2 μI ℝ (g p) = ContinuousMap.toLp 2 μI ℝ (g q) at he
      rw [he] at hp
      exact hp.symm.trans hq
    apply Polynomial.eq_of_infinite_eval_eq
    by_contra hf
    have hzero := (Set.Finite.countable (Set.Finite.preimage (f := Subtype.val)
      Subtype.val_injective.injOn (Set.not_infinite.mp hf))).measure_zero μI
    have hn : ∀ᵐ t : unitInterval ∂μI, ¬p.eval t.val = q.eval t.val :=
      ae_iff.mpr (by simpa using hzero)
    obtain ⟨_, h, hh⟩ := (hu.and hn).exists
    exact hh h
  intro h
  exact Polynomial.not_finite (Module.Finite.of_injective L hi)

theorem toOne_dense : DenseRange (toOne 2) := by
  intro x
  refine closure_mono ?_ (ContinuousMap.toLp_denseRange ℝ μI ℝ (by simp : (1:ℝ≥0∞) ≠ ⊤) x)
  rintro _ ⟨f,rfl⟩
  refine ⟨ContinuousMap.toLp 2 μI ℝ f, Lp.ext ?_⟩
  exact (toOne_ae _ _).trans ((ContinuousMap.coeFn_toLp μI f).trans
    (ContinuousMap.coeFn_toLp μI f).symm)

theorem square_lift {x : IntegrableSpace} {z : SquareSpace} (h : |x| ≤ |toOne 2 z|) :
    ∃ y : SquareSpace, ‖y‖ ≤ ‖z‖ ∧ toOne 2 y = x := by
  have hm : ∀ᵐ t ∂μI, ‖x t‖ ≤ ‖z t‖ := by
    filter_upwards [Lp.coeFn_abs x, Lp.coeFn_abs (toOne 2 z), toOne_ae 2 z,
      (Lp.coeFn_le _ _).mpr h] with t hx hz he ht
    simpa only [hx,hz,he,Real.norm_eq_abs] using ht
  have hp := (Lp.memLp z).mono (Lp.aestronglyMeasurable x) hm
  let y := hp.toLp x
  have hy : ⇑y =ᵐ[μI] ⇑x := hp.coeFn_toLp
  refine ⟨y,Lp.norm_le_norm_of_ae_le ?_,Lp.ext ((toOne_ae 2 y).trans hy)⟩
  filter_upwards [hy,hm] with t ht he
  rwa [ht]


namespace Spec
open Space
variable {P : Spec}

/-- A uniform bound on the L² unit ball. -/
def SquareBound (P : Spec) : Prop :=
  ∃ C : ℝ, ∀ z : SquareSpace, P.Bounded (toOne 2 z) (C * ‖z‖)

theorem SquareBound.mem (h : P.SquareBound) (z : SquareSpace) : toOne 2 z ∈ P.finite :=
  ⟨_,h.choose_spec z⟩

def embed (h : P.SquareBound) : SquareSpace →L[ℝ] P.Space :=
  LinearMap.mkContinuous
    { toFun := fun z => Space.mk P _ (h.mem z)
      map_add' := fun x y => Space.ext (map_add (toOne 2) x y)
      map_smul' := fun a x => Space.ext (map_smul (toOne 2) a x) }
    h.choose (fun z => Space.norm_le (x := Space.mk P _ (h.mem z)) (h.choose_spec z))

@[simp] theorem embed_val (h : P.SquareBound) (z : SquareSpace) :
    (embed h z).val = toOne 2 z := rfl

theorem embed_injective (h : P.SquareBound) : Function.Injective (embed h) :=
  fun _ _ he => toOne_injective 2 (congrArg Space.val he)

theorem infinite (h : P.SquareBound) : ¬FiniteDimensional ℝ P.Space := by
  intro hi
  exact square_infinite (Module.Finite.of_injective (embed h).toLinearMap (embed_injective h))

def oneVector (h : P.SquareBound) := embed h (oneLp 2)

@[simp] theorem unit_val (h : P.SquareBound) : (oneVector h).val = oneLp 1 :=
  Lp.ext ((toOne_ae 2 _).trans ((oneLp_ae 2).trans (oneLp_ae 1).symm))

theorem unit_nonneg (h : P.SquareBound) : 0 ≤ oneVector h := by
  rw [Space.le_iff, val_zero, unit_val]
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_zero ℝ 1 μI,oneLp_ae 1] with t hz ho
  rw [hz,ho]
  exact zero_le_one

theorem lift_unit (h : P.SquareBound) : IntervalLift (oneVector h) := by
  refine intervalLift_of_ball (embed h) (hilbert_reflexive _) ‖oneLp 2‖ (norm_nonneg _) ?_
  intro x hx hx'
  have he : |x.val| ≤ |toOne 2 (oneLp 2)| := by
    change |x| ≤ |oneVector h|
    rwa [abs_of_nonneg hx,abs_of_nonneg (unit_nonneg h)]
  obtain ⟨z,hz,hz'⟩ := square_lift he
  exact ⟨z, hz, Space.ext hz'⟩


theorem embed_dense (h : P.SquareBound) (hr : P.Regular) : DenseRange (embed h) := by
  let S := (embed h).range.topologicalClosure
  have he (x : P.Space) (hx : 0 ≤ x) : x ∈ S := by
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (toOne_dense x.val)
    have hx' : 0 ≤ x.val := hx
    let y (n : ℕ) := x.val ⊓ |v n|
    have hy (n) : 0 ≤ y n := le_inf hx' (abs_nonneg _)
    have hz (n) : ∃ z, toOne 2 z = y n := by
      obtain ⟨z,hz⟩ := hv n
      have hh : |y n| ≤ |toOne 2 z| := by
        rw [abs_of_nonneg (hy n), hz]
        exact inf_le_right
      obtain ⟨w,_,hw⟩ := square_lift hh
      exact ⟨w,hw⟩
    choose z hz using hz
    let a (n : ℕ) := embed h (z n)
    have hav (n) : (a n).val = y n := hz n
    have hl : Tendsto y atTop (𝓝 x.val) := by
      have hh := (tendsto_const_nhds (x := x.val)).inf_nhds (ht.sup_nhds ht.neg)
      rw [show x.val ⊔ -x.val = x.val from abs_of_nonneg hx', inf_idem] at hh
      exact hh
    have hsmall : Tendsto (fun n => ‖(a n - x).val‖) atTop (𝓝 0) := by
      simpa only [val_sub,hav] using tendsto_iff_norm_sub_tendsto_zero.mp hl
    have hdom (n : ℕ) : |a n - x| ≤ |x| := by
      rw [Space.le_iff, val_abs,val_sub,hav,val_abs,abs_of_nonneg hx',
        abs_of_nonpos (sub_nonpos.mpr (show y n ≤ x.val from inf_le_left)), neg_sub]
      exact sub_le_self _ (hy n)
    have ht' : Tendsto a atTop (𝓝 x) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (dominated hr _ x hdom hsmall)
    exact mem_closure_of_tendsto ht' (Eventually.of_forall fun n => ⟨z n,rfl⟩)
  intro x
  have hh := S.sub_mem (he _ (posPart_nonneg x)) (he _ (negPart_nonneg x))
  rw [posPart_sub_negPart] at hh
  exact hh

theorem separable (h : P.SquareBound) (hr : P.Regular) :
    TopologicalSpace.SeparableSpace P.Space := by
  let := square_separable
  exact (embed_dense h hr).separableSpace (embed h).continuous

end Spec
end BL.Q8

