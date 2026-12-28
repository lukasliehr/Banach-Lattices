import Lean_Code.Approximation.Weighted.Defs

/-!
# Finite uniform partitions

Analysis is integration on each cell divided by its mass. Synthesis reconstructs
a step function. The mean is characterized by its pairings with step functions.
-/

open Filter MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace BL.A1

structure Grid {S : Type} [MeasurableSpace S] (ν : Measure S) (I : Type) [Fintype I] where
  read : S → I
  meas : ∀ i, MeasurableSet {x | read x = i}
  mass : ∀ i, ν.real {x | read x = i} = 1 / Fintype.card I

namespace Grid
variable {S I : Type} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    [Fintype I] [Nonempty I] (P : Grid ν I)
local notation "L" => Weighted.H ν

def atom (i : I) : L := indicatorConstLp 2 (P.meas i) (measure_ne_top ν _) 1

def step : (I → ℝ) →ₗ[ℝ] L where
  toFun g := ∑ i, g i • P.atom i
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, smul_smul]

def mean : L →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => (Fintype.card I : ℝ) • (innerₗ L (P.atom i))

omit [Nonempty I] in
theorem mean_apply (x : L) (i : I) :
    P.mean x i = Fintype.card I * ∫ z in {s | P.read s = i}, x z ∂ν := by
  change _ * ⟪P.atom i, x⟫ = _
  rw [atom, L2.inner_indicatorConstLp_one]

omit [Nonempty I] in
theorem step_ae (g : I → ℝ) : ⇑(P.step g) =ᵐ[ν] fun s => g (P.read s) := by
  classical
  have ha (i : I) : ⇑(P.atom i) =ᵐ[ν] {x | P.read x = i}.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  have he (i : I) : ⇑(g i • P.atom i) =ᵐ[ν] fun s =>
      if P.read s = i then g i else 0 := by
    filter_upwards [Lp.coeFn_smul (g i) (P.atom i), ha i] with s h₁ h₂
    simp [h₁, h₂, Set.indicator, mul_ite]
  change ⇑(∑ i, g i • P.atom i) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => g i • P.atom i),
    ae_all_iff.mpr he] with s hsum hall
  rw [hsum, Finset.sum_apply]
  simp [hall]

theorem mean_step (g : I → ℝ) : P.mean (P.step g) = g := by
  ext i
  rw [mean_apply]
  have h : (∫ z in {s | P.read s = i}, (P.step g) z ∂ν) =
      ∫ _ in {s | P.read s = i}, g i ∂ν := by
    apply setIntegral_congr_ae (P.meas i)
    filter_upwards [P.step_ae g] with s hs
    exact fun hi => hs.trans (congrArg g hi)
  rw [h, setIntegral_const, P.mass, smul_eq_mul, ← mul_assoc, mul_one_div,
    div_self (by positivity), one_mul]

theorem pairing (g : I → ℝ) (x : L) :
    ⟪P.step g, x⟫ = (∑ i, g i * P.mean x i) / Fintype.card I := by
  change ⟪∑ i, g i • P.atom i, x⟫ = _
  rw [sum_inner, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]
  change _ = g i * ((Fintype.card I : ℝ) * ⟪P.atom i, x⟫) / Fintype.card I
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp

theorem norm_step_sq (g : I → ℝ) :
    ‖P.step g‖ ^ 2 = (∑ i, g i ^ 2) / Fintype.card I := by
  rw [← real_inner_self_eq_norm_sq, P.pairing, P.mean_step]
  simp only [sq]

theorem contract (x : L) : ‖P.step (P.mean x)‖ ≤ ‖x‖ := by
  let z := P.step (P.mean x)
  have he : ‖z‖ * ‖z‖ = ⟪z, x⟫ := by
    rw [← real_inner_self_eq_norm_mul_norm, P.pairing, P.pairing,
      P.mean_step]
  rcases (norm_nonneg z).eq_or_lt with h|h
  · exact h.ge.trans (norm_nonneg _)
  exact le_of_mul_le_mul_left (he.le.trans (real_inner_le_norm z x)) h


variable {s : Set S} {A : Set I}

omit [Nonempty I] in
theorem mean_cut (hs : MeasurableSet s) (h : ∀ x, x ∈ s ↔ P.read x ∈ A) (x : L) :
    P.mean (Weighted.cut ν hs x) = A.indicator (P.mean x) := by
  classical
  ext i
  rw [P.mean_apply]
  by_cases hi : i ∈ A
  · rw [Set.indicator_of_mem hi, P.mean_apply]
    congr 1
    apply setIntegral_congr_ae (P.meas i)
    filter_upwards [Weighted.cut_ae hs x] with u hu
    intro he
    have hu' := (h u).mpr (show P.read u ∈ A from (show P.read u = i from he).symm ▸ hi)
    exact hu.trans (Set.indicator_of_mem hu' _)
  · rw [Set.indicator_of_notMem hi]
    have hz : (∫ z in {u | P.read u = i}, (Weighted.cut ν hs x) z ∂ν) =
        ∫ _ in {u | P.read u = i}, (0 : ℝ) ∂ν := by
      apply setIntegral_congr_ae (P.meas i)
      filter_upwards [Weighted.cut_ae hs x] with u hu
      intro he
      have hu' : u ∉ s := fun hs' => hi ((show P.read u = i from he) ▸ (h u).mp hs')
      exact hu.trans (Set.indicator_of_notMem hu' _)
    rw [hz, integral_zero, mul_zero]

omit [Nonempty I] in
theorem cut_step (hs : MeasurableSet s) (h : ∀ x, x ∈ s ↔ P.read x ∈ A) (g : I → ℝ) :
    Weighted.cut ν hs (P.step g) = P.step (A.indicator g) := by
  apply Lp.ext
  filter_upwards [Weighted.cut_ae hs (P.step g), P.step_ae g, P.step_ae (A.indicator g)]
    with u hv hg hA
  rw [hv, hA]
  by_cases hu : u ∈ s
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((h u).mp hu), hg]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (h u).mpr hu)]

theorem norm_step_le {g f : I → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ i, g i ^ 2 ≤ a ^ 2 * ∑ i, f i ^ 2) :
    ‖P.step g‖ ≤ a * ‖P.step f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_step_sq, norm_step_sq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

end Grid

open scoped ENNReal

theorem norm_sq_of_ae {S : Type} [MeasurableSpace S] {ν : Measure S}
    (x : Weighted.H ν) {f : S → ℝ} (h : ⇑x =ᵐ[ν] f) :
    ‖x‖^2 = ∫ s, (f s)^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  simp only [ht, Real.inner_apply, sq]

theorem cut_sq_of_ae {S : Type} [MeasurableSpace S] {ν : Measure S}
    {s : Set S} (hs : MeasurableSet s) (x : Weighted.H ν) {f : S → ℝ} (h : ⇑x =ᵐ[ν] f) :
    ‖Weighted.cut ν hs x‖^2 = ∫ z, s.indicator (fun t => (f t)^2) z ∂ν := by
  rw [norm_sq_of_ae _ (Weighted.cut_ae hs x)]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  by_cases h' : t ∈ s <;> simp [h', ht]

end BL.A1
