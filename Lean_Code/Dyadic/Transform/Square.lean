import Lean_Code.Dyadic.Partition.Local
import Lean_Code.Dyadic.Mass.Integrals
import Lean_Code.Dyadic.Space.Tests

/-!
# Dyadic transforms on L²

Truncate the level of each mean by a common cap n. Increasing n by one
adds a single martingale difference multiplied by a tail sum of the
coefficients. Pythagoras and the tail bound give the contraction.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval RealInnerProductSpace ENNReal
noncomputable section

namespace BL.Q6
open Q8

namespace Transform

def mean (n : ℕ) (f : I → ℝ) : I → ℝ := μI[f | gridMeas n]

def raw (d : ℕ → ℝ) (s : Finset ℕ) (f : I → ℝ) (x : I) : ℝ :=
  ∑ i ∈ s, d i * mean i f x

def applyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ → ℝ) (s : Finset ℕ) (x : RealLp p) :
    RealLp p :=
  ∑ i ∈ s, d i • dyadicLp p i x

def TailBound (d : ℕ → ℝ) (s : Finset ℕ) : Prop :=
  ∀ k : ℕ, |∑ i ∈ s with k ≤ i, d i| ≤ 1

variable (d : ℕ → ℝ) (s : Finset ℕ)

lemma raw_measurable (f : I → ℝ) : Measurable (raw d s f) := by
  refine s.measurable_sum (fun i _ => measurable_const.mul ?_)
  exact (stronglyMeasurable_condExp.mono (gridMeas_le i)).measurable

lemma raw_congr {f g : I → ℝ} (he : f =ᵐ[μI] g) : raw d s f =ᵐ[μI] raw d s g := by
  have ha : ∀ᵐ x ∂μI, ∀ i ∈ s, mean i f x = mean i g x :=
    (eventually_all_finset s).mpr (fun i _ => condExp_congr_ae he)
  filter_upwards [ha] with x hx
  exact Finset.sum_congr rfl fun i hi => congrArg (d i * ·) (hx i hi)

lemma raw_add {f g : I → ℝ} (hf : Integrable f μI) (hg : Integrable g μI) :
    raw d s (f+g) =ᵐ[μI] raw d s f + raw d s g := by
  have ha : ∀ᵐ x ∂μI, ∀ i ∈ s, mean i (f+g) x = mean i f x + mean i g x :=
    (eventually_all_finset s).mpr (fun i _ => condExp_add hf hg _)
  filter_upwards [ha] with x hx
  rw [Pi.add_apply, raw, raw, raw, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => by rw [hx i hi, mul_add])

lemma applyLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : RealLp p) :
    ⇑(applyLp p d s x) =ᵐ[μI] raw d s x := by
  have he : ∀ᵐ t ∂μI, ∀ i ∈ s, (d i • dyadicLp p i x : RealLp p) t =
      d i * mean i x t := by
    refine (eventually_all_finset s).mpr (fun i _ => ?_)
    filter_upwards [Lp.coeFn_smul (d i) (dyadicLp p i x), dyadicLp_condExp p i x]
      with t ht ht'
    rw [ht, Pi.smul_apply, smul_eq_mul, ht']
    rfl
  unfold applyLp
  filter_upwards [Lp.coeFn_finsetSum s (fun i => d i • dyadicLp p i x), he] with t ht ht'
  rw [ht, Finset.sum_apply]
  exact Finset.sum_congr rfl ht'

theorem raw_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {f : I → ℝ} (hf : MemLp f p μI) :
    MemLp (raw d s f) p μI := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  exact (Lp.memLp (applyLp p d s (hf.toLp f))).ae_eq
    ((applyLp_ae _ _ _ _).trans (raw_congr d s hf.coeFn_toLp))

private def cap (x : RealLp 2) (n : ℕ) : RealLp 2 :=
  ∑ i ∈ s, d i • dyadicLp 2 (min n i) x

private def diff (x : RealLp 2) (n : ℕ) := dyadicLp 2 (n+1) x - dyadicLp 2 n x

private lemma cap_succ (x : RealLp 2) (n : ℕ) :
    cap d s x (n+1) = cap d s x n + (∑ i ∈ s with n+1 ≤ i, d i) • diff x n := by
  rw [cap, cap, Finset.sum_smul, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [min_eq_left h, min_eq_left (show n ≤ i by omega), diff, smul_sub, add_sub_cancel]
  · rw [min_eq_right (by omega : i ≤ n+1), min_eq_right (by omega : i ≤ n), add_zero]

private lemma cap_perp (x : RealLp 2) (n : ℕ) :
    ⟪cap d s x n, diff x n⟫ = 0 := by
  rw [cap, sum_inner]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [real_inner_smul_left, diff, dyadic_two_orthogonal (min_le_left n i), mul_zero]

private lemma diff_sq (x : RealLp 2) (n : ℕ) :
    ‖dyadicLp 2 (n+1) x‖^2 = ‖dyadicLp 2 n x‖^2 + ‖diff x n‖^2 := by
  have h : dyadicLp 2 (n+1) x = dyadicLp 2 n x + diff x n := (add_sub_cancel _ _).symm
  conv_lhs => rw [h]
  rw [norm_add_sq_real, show ⟪dyadicLp 2 n x, diff x n⟫ = 0 from dyadic_two_orthogonal le_rfl _ _]
  ring

private lemma cap_bound (hd : TailBound d s) (x : RealLp 2) (n : ℕ) :
    ‖cap d s x n‖ ≤ ‖dyadicLp 2 n x‖ := by
  induction n with
  | zero =>
    have hb : |∑ i ∈ s, d i| ≤ 1 := by simpa using hd 0
    simp only [cap, zero_min, ← Finset.sum_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  | succ n ih =>
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [cap_succ, norm_add_sq_real, real_inner_smul_right, cap_perp, mul_zero,
      mul_zero, add_zero, diff_sq, norm_smul, Real.norm_eq_abs]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ih 2)
      (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (hd (n+1))) 2)

theorem square_bound (hd : TailBound d s) (x : RealLp 2) :
    ‖applyLp 2 d s x‖ ≤ ‖x‖ := by
  obtain ⟨n,hs⟩ := s.exists_nat_subset_range
  have he : applyLp 2 d s x = cap d s x n := Finset.sum_congr rfl
    (fun i hi => by rw [min_eq_right (Finset.mem_range.mp (hs hi)).le])
  rw [he]
  exact (cap_bound d s hd x n).trans (dyadicLp_norm 2 n x)

theorem square_integral (hd : TailBound d s) {f : I → ℝ} (hf : MemLp f 2 μI) :
    (∫ x, ‖raw d s f x‖^2 ∂μI) ≤ ∫ x, ‖f x‖^2 ∂μI := by
  let z := hf.toLp f
  have he : ⇑(applyLp 2 d s z) =ᵐ[μI] raw d s f :=
    (applyLp_ae d s 2 z).trans (raw_congr d s hf.coeFn_toLp)
  have he' : (∫ x, ‖raw d s f x‖ ^ 2 ∂μI) = ‖applyLp 2 d s z‖ ^ 2 := by
    rw [← integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hu : (∫ x, ‖f x‖ ^ 2 ∂μI) = ‖z‖ ^ 2 := by
    rw [← integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    exact congrArg (fun r : ℝ => ‖r‖^2) hx.symm
  rw [he', hu]
  exact pow_le_pow_left₀ (norm_nonneg _) (square_bound d s hd z) 2

end Transform
end BL.Q6
