import Lean_Code.Dyadic.Basis.Defs

/-! # Bounds for finite multipliers and convergence on a dense subspace -/

open Finset Filter Topology Classical
noncomputable section

namespace BL.Q6

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Splitting a functional into its positive and negative terms reduces
all finite scalar multipliers to two subset projections. -/
theorem signed_sum (s : Finset ι) (v : ι → X) (c : ι → ℝ)
    (hc : ∀ i ∈ s, |c i| ≤ 1) {C : ℝ} (hb : ∀ t ⊆ s, ‖∑ i ∈ t, v i‖ ≤ C) :
    ‖∑ i ∈ s, c i • v i‖ ≤ 2 * C := by
  classical
  obtain ⟨f,hf,he⟩ := exists_dual_vector'' ℝ (∑ i ∈ s, c i • v i)
  change f (∑ i ∈ s, c i • v i) = ‖∑ i ∈ s, c i • v i‖ at he
  have hn (t : Finset ι) (ht : t ⊆ s) : |∑ i ∈ t, f (v i)| ≤ C := by
    rw [← map_sum,← Real.norm_eq_abs]
    exact (f.le_of_opNorm_le hf _).trans (by rw [one_mul]; exact hb t ht)
  let p := fun i => 0 ≤ f (v i)
  rw [← he,map_sum]
  calc
    _ ≤ ∑ i ∈ s, |f (v i)| := by
      apply sum_le_sum
      intro i hi
      rw [map_smul,smul_eq_mul]
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans
        ((mul_le_mul_of_nonneg_right (hc i hi) (abs_nonneg _)).trans_eq (one_mul _)))
    _ = ∑ i ∈ s.filter p, f (v i) - ∑ i ∈ s.filter (fun i => ¬ p i), f (v i) := by
      rw [← sum_filter_add_sum_filter_not s p,sub_eq_add_neg,← sum_neg_distrib]
      exact congrArg₂ (· + ·)
        (sum_congr rfl fun _ hi => abs_of_nonneg (mem_filter.mp hi).2)
        (sum_congr rfl fun _ hi => abs_of_neg (not_le.mp (mem_filter.mp hi).2))
    _ ≤ 2 * C := by
      have hp := (abs_le.mp (hn (s.filter p) (filter_subset _ _))).2
      have hn' := (abs_le.mp (hn (s.filter (fun i => ¬ p i)) (filter_subset _ _))).1
      linarith

/-- Uniformly bounded finite sums which converge to the identity on a
dense family do so everywhere. -/
theorem hasSum_of_dense (A : ι → X →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ s : Finset ι, ∀ x : X, ‖∑ i ∈ s, A i x‖ ≤ C * ‖x‖)
    {D : Set X} (hd : Dense D)
    (he : ∀ x ∈ D, HasSum (fun i => A i x) x) (x : X) :
    HasSum (fun i => A i x) x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y,hxy,hy⟩ := Metric.dense_iff.mp hd x (ε / 2 / (C + 1)) (by positivity)
  have hy' := Metric.tendsto_nhds.mp (he y hy) (ε/2) (half_pos hε)
  rw [Metric.mem_ball,dist_comm,dist_eq_norm,lt_div_iff₀ (by positivity : 0 < C+1)] at hxy
  filter_upwards [hy'] with s hs
  have heq : ∑ i ∈ s, A i x - x =
      (∑ i ∈ s, A i (x-y)) + ((∑ i ∈ s, A i y) - y) - (x-y) := by
    simp only [map_sub,sum_sub_distrib]
    abel
  change dist (∑ i ∈ s, A i y) y < ε/2 at hs
  change dist (∑ i ∈ s, A i x) x < ε
  rw [dist_eq_norm] at hs ⊢
  rw [heq]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  apply lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _)
  linarith only [hs,hxy,hb s (x-y)]

/-- A biorthogonal system with dense span and bounded projections
is an unconditional Schauder basis. -/
def of_dense (v : ι → X) (a : ι → X →L[ℝ] ℝ)
    (ho : ∀ i j, a i (v j) = (Pi.single j (1 : ℝ) : ι → ℝ) i)
    (hd : Dense (Submodule.span ℝ (Set.range v) : Set X))
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ s : Finset ι, ∀ x : X, ‖∑ i ∈ s, a i x • v i‖ ≤ C * ‖x‖) :
    UnconditionalSchauderBasis ι ℝ X where
  basis := v
  coord := a
  ortho := ho
  expansion := by
    classical
    apply hasSum_of_dense (fun i => (a i).smulRight (v i)) hc hb hd
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      have hzero : ∀ i, i ≠ j → a i (v j) • v i = 0 := by
        intro i hi
        simp [ho, Pi.single_eq_of_ne hi]
      change HasSum (fun i => a i (v j) • v i) (v j)
      simpa only [ho,Pi.single_eq_same,one_smul] using (hasSum_single j hzero)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul] using hx.const_smul c

end BL.Q6
