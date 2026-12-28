import Lean_Code.Dyadic.Mass.Defs

/-!
# Integration of dyadic restrictions and local square estimates
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval RealInnerProductSpace
noncomputable section

namespace BL.Q8

theorem integral_regions (n : ℕ) {f : I → ℝ} (hf : Integrable f volume) :
    (∑ i : Node n, ∫ t in region ⟨n,i⟩, f t) = ∫ t, f t := by
  have he := integral_iUnion_fintype (s := fun i : Node n => region ⟨n,i⟩)
    (fun _ => region_measurable _) (region_disjoint n) (fun _ => hf.integrableOn)
  rw [region_cover, setIntegral_univ] at he
  exact he.symm

theorem integral_children {n : ℕ} (i : Node n) {f : I → ℝ} (hf : Integrable f volume) :
    (∫ t in region ⟨n,i⟩, f t) = (∫ t in region ⟨n+1,leftChild i⟩, f t) +
      (∫ t in region ⟨n+1,rightChild i⟩, f t) := by
  rw [region_children]
  exact setIntegral_union (region_disjoint _ (children_ne i)) (region_measurable _)
    hf.integrableOn hf.integrableOn

theorem cut_norm_eq_integral {A : Set I} (hA : MeasurableSet A) (x : RealLp 1) :
    ‖cut hA x‖ = ∫ t in A, ‖x t‖ := by
  rw [L1.norm_eq_integral_norm, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [cut_ae hA x] with t ht
  by_cases h : t ∈ A <;> simp [ht,h]

theorem cut_toOne_norm {A : Set I} (hA : MeasurableSet A) (x : RealLp 2) :
    ‖cut hA (toOne 2 x)‖ = ∫ t in A, ‖x t‖ := by
  rw [cut_norm_eq_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (toOne_ae 2 x)] with t ht
  rw [ht]

theorem square_integrable (x : RealLp 2) : Integrable (fun t => ‖x t‖ ^ 2) volume := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (Lp.memLp x).integrable_norm_rpow'

theorem integral_norm_sq (x : RealLp 2) : (∫ t, ‖x t‖ ^ 2) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem energy_L2 (x : RealLp 2) (n : ℕ) :
    (∑ i : Node n, ∫ t in region ⟨n,i⟩, ‖x t‖ ^ 2) = ‖x‖ ^ 2 :=
  (integral_regions n (square_integrable x)).trans (integral_norm_sq x)

theorem cauchy_integral (A : Set I) (x : RealLp 2) :
    (∫ t in A, ‖x t‖) ^ 2 ≤ volume.real A * ∫ t in A, ‖x t‖ ^ 2 := by
  have hg : MemLp (fun t => ‖x t‖) (ENNReal.ofReal 2) (volume.restrict A) := by
    simpa using (Lp.memLp x).norm.restrict (s := A)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ)) (Eventually.of_forall (fun _ => zero_le_one))
    (Eventually.of_forall (fun _ => norm_nonneg _)) (memLp_const 1) hg
  simp only [one_mul, one_pow, Real.rpow_two, setIntegral_const, smul_eq_mul, mul_one,
    ← Real.sqrt_eq_rpow] at hc
  have hu : 0 ≤ ∫ t in A, ‖x t‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have h := pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) hc 2
  rwa [mul_pow, Real.sq_sqrt measureReal_nonneg, Real.sq_sqrt hu] at h

theorem mass_small (A : Set I) (hA : MeasurableSet A) (c : Cell) (x : RealLp 2)
    {r : ℝ} (hr : 0 ≤ r) (hm : volume.real (A ∩ region c) ≤ r * mesh c.1) :
    mass c (cut hA (toOne 2 x)) ^ 2 ≤ r * (∫ t in region c, ‖x t‖^2) := by
  rw [mass, div_pow, Real.sq_sqrt (mesh_pos c.1).le, div_le_iff₀ (mesh_pos c.1),
    cut_inter, cut_toOne_norm]
  have hsub : (∫ t in region c ∩ A, ‖x t‖^2) ≤ ∫ t in region c, ‖x t‖^2 := by
    exact setIntegral_mono_set (square_integrable x).integrableOn
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall fun _ h => h.1)
  have hm' : volume.real (region c ∩ A) ≤ r * mesh c.1 := by rw [inter_comm]; exact hm
  refine (cauchy_integral _ _).trans ?_
  rw [mul_right_comm r]
  exact mul_le_mul hm' hsub (integral_nonneg (fun _ => sq_nonneg _))
    (mul_nonneg hr (mesh_pos _).le)

theorem mass_two (c : Cell) (x : RealLp 2) :
    mass c (toOne 2 x) ^ 2 ≤ ∫ t in region c, ‖x t‖^2 := by
  have h := mass_small univ MeasurableSet.univ c x zero_le_one
    (by rw [univ_inter, one_mul, region_mass]; exact le_rfl)
  have he : cut MeasurableSet.univ (toOne 2 x) = toOne 2 x := by
    apply Lp.ext
    simpa using cut_ae MeasurableSet.univ (toOne 2 x)
  rwa [he, one_mul] at h

theorem energy_two (x : RealLp 2) (n : ℕ) : energy (toOne 2 x) n ≤ ‖x‖ ^ 2 := by
  rw [← energy_L2 x n]
  exact Finset.sum_le_sum (fun i _ => mass_two ⟨n,i⟩ x)

end BL.Q8
