import Lean_Code.Supplements.Comparison.Rademacher

/-! # The Rademacher operator into L¹ and its nonseparable range -/

open Filter MeasureTheory TopologicalSpace
noncomputable section

namespace BL.F1.Rademacher

section Inclusion

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

private def inclFn (x : Lp ℝ 2 ν) : Lp ℝ 1 ν :=
  ((Lp.memLp x).mono_exponent one_le_two).toLp _

private theorem inclFn_ae (x : Lp ℝ 2 ν) : ⇑(inclFn ν x) =ᵐ[ν] ⇑x :=
  MemLp.coeFn_toLp _

private theorem inclFn_le (x : Lp ℝ 2 ν) : ‖inclFn ν x‖ ≤ ‖x‖ := by
  rw [inclFn,Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp x).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two (Lp.memLp x).aestronglyMeasurable)

def incl : Lp ℝ 2 ν →L[ℝ] Lp ℝ 1 ν :=
  LinearMap.mkContinuous
    { toFun := inclFn ν
      map_add' x y := by
        apply Lp.ext
        exact ((inclFn_ae ν _).trans (Lp.coeFn_add x y)).trans
          (((inclFn_ae ν x).symm.add (inclFn_ae ν y).symm).trans (Lp.coeFn_add _ _).symm)
      map_smul' c x := by
        apply Lp.ext
        refine ((inclFn_ae ν _).trans (Lp.coeFn_smul c x)).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        filter_upwards [inclFn_ae ν x] with w hw
        rw [Pi.smul_apply,Pi.smul_apply,hw] }
    1 (fun x => by rw [one_mul]; exact inclFn_le ν x)

theorem incl_le (x : Lp ℝ 2 ν) : ‖incl ν x‖ ≤ ‖x‖ := inclFn_le ν x

end Inclusion

def operator (Γ : Type*) :
    lp (fun _ : Γ => ℝ) 2 →L[ℝ] Lp ℝ 1 (μ Γ) :=
  (incl _).comp (intoL2 Γ).toContinuousLinearMap

theorem contraction (Γ : Type*) : ‖operator Γ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (incl_le _ (intoL2 Γ x)).trans_eq ((intoL2 Γ).norm_map _)

variable {Γ : Type*}

theorem dist_one {i j : Γ} (h : i ≠ j) :
    dist (incl _ (rad i)) (incl _ (rad j)) = 1 := by
  have hmul : Integrable (fun ω => r i ω * r j ω) (μ Γ) :=
    (integrable_const (1:ℝ)).mono' ((measurable i).mul (measurable j)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [norm_mul,norm_r,norm_r,one_mul])
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  calc
    _ = ∫ ω, 1 - r i ω * r j ω ∂μ Γ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (incl _ (rad i)) (incl _ (rad j)),
        (inclFn_ae _ (rad i)).trans (ae_rad i),(inclFn_ae _ (rad j)).trans (ae_rad j)]
        with ω he hi hj
      change incl _ (rad i) ω = r i ω at hi
      change incl _ (rad j) ω = r j ω at hj
      rw [he,Pi.sub_apply,hi,hj,Real.norm_eq_abs]
      unfold r sign
      split_ifs <;> norm_num
    _ = 1 := by rw [integral_sub (integrable_const _) hmul,mul_mean h]; simp

/-- Distinct coordinate units are sent to points at distance one in L¹.
If the range were separable, approximating within one third would
inject the index set into a countable dense family. -/
theorem nonseparable (Γ : Type*) [Uncountable Γ] :
    ¬IsSeparable (Set.range (operator Γ)) := by
  classical
  intro hs
  obtain ⟨D,_,hc,hd⟩ := hs.exists_countable_dense_subset
  have hm (i : Γ) : incl _ (rad i) ∈ Set.range (operator Γ) :=
    ⟨lp.single 2 i (1:ℝ),by
      change incl _ (intoL2 Γ _) = _
      rw [intoL2_single]⟩
  choose f hf hb using fun i => Metric.mem_closure_iff.mp (hd (hm i)) (1/3) (by norm_num)
  let d : Γ → D := fun i => ⟨f i,hf i⟩
  have hi : Function.Injective d := by
    intro i j he
    by_contra hne
    have hh := dist_triangle (incl _ (rad i)) (f i) (incl _ (rad j))
    rw [dist_one hne,dist_comm (f i)] at hh
    have he' : f i = f j := congrArg Subtype.val he
    linarith [hb i,hb j,congrArg (dist (incl _ (rad j))) he']
  let _ := hc.to_subtype
  exact not_countable hi.countable

end BL.F1.Rademacher
