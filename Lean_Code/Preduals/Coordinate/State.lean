import Lean_Code.Preduals.Coordinate.Tests

/-!
# The state on integer coordinates

Sample the integer at each coordinate independently according to the
geometric law. Only evaluation of finite-coordinate functions is needed.
In particular no product measurability on the full label space is assumed.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section

namespace BL.A3.Grid

private def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

private def law : Measure ℕ := geometricMeasure half
private instance : IsProbabilityMeasure law := by unfold law; infer_instance

private theorem law_singleton (k : ℕ) : law.real {k} = (1/2 : ℝ)^(k+1) := by
  have hn : half ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    change (1/2 : ℝ) = 0 at this
    norm_num at this
  rw [law, geometricMeasure_real_singleton hn, pow_succ]
  change ((1:ℝ) - 1/2)^k * (1/2) = _
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]

private def prob : Measure (Index → ℕ) := Measure.infinitePi (fun _ => law)
private instance : IsProbabilityMeasure prob := by unfold prob; infer_instance

private def sample (s : Index → ℕ) : Point := fun i => .inl (s i)

private theorem measurable_sample (x : Table) :
    Measurable (fun s => val x (sample s)) := by
  obtain ⟨J,m,h⟩ := x.property
  let restrict : (Index → ℕ) → (↥J → ℕ) := fun s i => s i
  let fill : (↥J → ℕ) → (Index → ℕ) := fun q i => if hi : i ∈ J then q ⟨i,hi⟩ else 0
  have hm : Measurable restrict := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  have he : (fun s => val x (sample s)) = (fun q => val x (sample (fill q))) ∘ restrict := by
    funext s
    apply h.dep
    intro i hi
    simp [sample, fill, restrict, hi]
  rw [he]
  exact (measurable_of_countable _).comp hm

private theorem integrable_sample (x : Table) : Integrable (fun s => val x (sample s)) prob :=
  Integrable.of_bound (measurable_sample x).aestronglyMeasurable ‖x‖ (Eventually.of_forall
    (fun s => by rw [Real.norm_eq_abs]; exact val_abs_le _ _))

def state : E :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ∫ s, val x (sample s) ∂prob
       map_add' := by
         intro x y
         simp only [val_add]
         exact integral_add (integrable_sample x) (integrable_sample y)
       map_smul' := by
         intro c x
         simp only [val_smul, integral_const_mul, RingHom.id_apply, smul_eq_mul] } :
       Table →ₗ[ℝ] ℝ)
    1 (by
      intro x
      rw [one_mul]
      change ‖∫ s, val x (sample s) ∂prob‖ ≤ _
      exact (norm_integral_le_of_norm_le_const
        (Eventually.of_forall (fun s => by rw [Real.norm_eq_abs]; exact val_abs_le x (sample s)))).trans
        (by simp))

theorem state_pos : 0 ≤ state := by
  refine dual_pos.mpr (fun x hx => ?_)
  exact integral_nonneg (μ := prob) (f := fun s => val x (sample s))
    (fun s => le_iff.mp hx (sample s))

theorem state_norm : ‖state‖ = 1 := by
  rw [← norm_positive state_pos]
  change (∫ s, (1 : ℝ) ∂prob) = 1
  simp

theorem batch_state (k : ℕ) (J : Finset Index) :
    state (batch k J).val = 1 - (1 - (1/2 : ℝ)^(k+1)) ^ J.card := by
  let U := (J : Set Index).pi (fun _ => ({k} : Set ℕ)ᶜ)
  have hm : MeasurableSet U :=
    MeasurableSet.pi J.finite_toSet.countable (fun _ _ => (measurableSet_singleton k).compl)
  have he : (fun s => val (batch k J).val (sample s)) = Uᶜ.indicator 1 := by
    funext s
    have h : absent k J (sample s) ↔ s ∈ U := by
      simp [absent, sample, U, Set.mem_pi]
    simp only [val_batch, h, Set.indicator_apply, Set.mem_compl_iff, Pi.one_apply]
    split_ifs <;> simp_all only
  change (∫ s, val (batch k J).val (sample s) ∂prob) = _
  rw [he, integral_indicator_one hm.compl, measureReal_compl hm, prob, probReal_univ]
  have hsingle : (law ({k} : Set ℕ)ᶜ).toReal = 1 - (1/2 : ℝ)^(k+1) := by
    rw [← measureReal_def, measureReal_compl (measurableSet_singleton _), probReal_univ,
      law_singleton]
  unfold U
  rw [measureReal_def, Measure.infinitePi_pi (fun _ : Index => law) (s := J) (t := fun _ => ({k} : Set ℕ)ᶜ)
    (fun _ _ => (measurableSet_singleton k).compl),
    ENNReal.toReal_prod]
  simp only [hsingle, Finset.prod_const]

end BL.A3.Grid
