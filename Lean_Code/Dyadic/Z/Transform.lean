import Lean_Code.Dyadic.Z.Transform.Averages

/-!
# Early and late pieces of the sparse dyadic transform

On an active window the earlier means are constant on every cell. Their
entire energy is thus a Hilbert square. The later means are a single
localized dyadic transform after reindexing at the window endpoints.
-/

open Filter MeasureTheory Finset Topology
open scoped unitInterval ENNReal
noncomputable section

namespace BL.Q6
open Q8 Q8.Stage Sparse

namespace Sparse

theorem stop_strict : StrictMono stop := fun _ j h => (ordered h).trans_lt (first_lt_stop j)

private def liftCoeff (d : ℕ → ℝ) : ℕ → ℝ := Function.extend stop d (fun _ => 0)

private theorem liftCoeff_stop (d : ℕ → ℝ) (i : ℕ) : liftCoeff d (stop i) = d i :=
  stop_strict.injective.extend_apply d _ i

/-- Pull a cut on the actual dyadic levels back to a cut on the sparse
indices. The lower bound k on the sparse sum supplies a second cut. -/
private theorem tails (k : ℕ) (s : Finset ℕ) (d : ℕ → ℝ)
    (hd : ∀ l, |∑ i ∈ s with l ≤ i, d i| ≤ 1) (l : ℕ) :
    |∑ i ∈ (s.filter fun j => k ≤ j).image stop with l ≤ i, liftCoeff d i| ≤ 1 := by
  have he : ∃ n, l ≤ stop n := ⟨l,stop_strict.id_le _⟩
  let m := Nat.find he
  have hm (i : ℕ) : l ≤ stop i ↔ m ≤ i :=
    ⟨fun h => Nat.find_min' he h, fun h => (Nat.find_spec he).trans (stop_strict.monotone h)⟩
  rw [sum_filter, sum_image stop_strict.injective.injOn, sum_filter]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hd (max k m))
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [liftCoeff_stop, hm, max_le_iff]
  split_ifs <;> simp_all only [and_true, false_and, and_false, not_true_eq_false,
    not_false_eq_true]

theorem late_integral (k : ℕ) (c : Cell) (hc : level c ≤ stop k)
    (s : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ l, |∑ i ∈ s with l ≤ i, d i| ≤ 1)
    (x : IntegrableSpace) (hx : HasPower (power k) x) :
    (∫ t in region c, ‖(∑ i ∈ s with k ≤ i, d i • dyadic (stop i) x : RealLp 1) t‖ ^ power k ∂μI) ≤
      100 * (∫ t in region c, ‖x t‖ ^ power k ∂μI) := by
  let S := (s.filter fun j => k ≤ j).image stop
  have hs : ∀ i ∈ S, c.1 ≤ i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hc.trans (stop_strict.monotone (mem_filter.mp hj).2)
  have he : (∑ i ∈ S, liftCoeff d i • dyadic i x) =
      ∑ i ∈ s with k ≤ i, d i • dyadic (stop i) x := by
    unfold S
    rw [sum_image stop_strict.injective.injOn]
    simp only [liftCoeff_stop]
  rw [← he]
  exact local_bound _ (power_ge k) (power_le k) c _ _ hs (tails k s d hd) x hx

end Sparse

/-- The late estimate needs only a bound on the cell depth, so in
particular it can be used at the root and on the first window. -/
theorem late_bound_of_le (k : ℕ) (c : Cell) (hc : level c ≤ stop k)
    (s : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ l, |∑ i ∈ s with l ≤ i, d i| ≤ 1)
    (x : IntegrableSpace) (hx : HasPower (power k) x) :
    localMass (power k) c (∑ i ∈ s with k ≤ i, d i • dyadic (stop i) x) ≤
      100 * localMass (power k) c x := by
  have hp := power_pos k
  have hu := late_integral k c hc s d hd x hx
  let y := (∑ i ∈ s with k ≤ i, d i • dyadic (stop i) x)
  let a := (∫ t in region c, ‖y t‖^power k ∂μI) / mesh c.1
  let b := (∫ t in region c, ‖x t‖^power k ∂μI) / mesh c.1
  have ha : 0 ≤ a := div_nonneg (integral_nonneg (fun _ => by positivity)) (mesh_pos _).le
  have hb : 0 ≤ b := div_nonneg (integral_nonneg (fun _ => by positivity)) (mesh_pos _).le
  have hab : a ≤ 100 * b := by
    unfold b
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hu (mesh_pos _).le
  change Real.sqrt (mesh c.1) * a ^ (1 / power k) ≤ 100 * (Real.sqrt (mesh c.1) * b ^ (1 / power k))
  rw [mul_left_comm (100 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (Real.rpow_le_rpow ha hab (by positivity : 0 ≤ 1 / power k)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 100) hb]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hb _)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 100)
    (div_le_self zero_le_one (power_one k).le)).trans_eq (Real.rpow_one _)

theorem late_bound (k : ℕ) (c : Cell) (hc : level c ∈ levels k)
    (s : Finset ℕ) (d : ℕ → ℝ) (hd : ∀ l, |∑ i ∈ s with l ≤ i, d i| ≤ 1)
    (x : IntegrableSpace) (hx : HasPower (power k) x) :
    localMass (power k) c (∑ i ∈ s with k ≤ i, d i • dyadic (stop i) x) ≤
      100 * localMass (power k) c x :=
  late_bound_of_le k c (mem_Ico.mp hc).2.le s d hd x hx

theorem early_bound (k n : ℕ) (hn : n ∈ levels k) (s : Finset ℕ) (d : ℕ → ℝ)
    (x : IntegrableSpace) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ i, Real.sqrt (energy x (stop i)) ≤ B / mesh (i+1)) :
    levelEnergy (power k) (∑ i ∈ s with i < k, d i • dyadic (stop i) x) n ≤
      (B * ∑ i ∈ s with i < k, |d i| / mesh (i+1)) ^ 2 := by
  let S := s.filter (fun i => i < k)
  let y := ∑ i ∈ S, d i • liftMean (stop i) x
  have he : toOne 2 y = ∑ i ∈ S, d i • dyadic (stop i) x := by
    simp only [y, map_sum, map_smul, liftMean_toOne]
  have hfix : dyadic n (toOne 2 y) = toOne 2 y := by
    rw [he, map_sum]
    refine sum_congr rfl fun i hi => ?_
    have hle : stop i ≤ n := (ordered (mem_filter.mp hi).2).trans (mem_Ico.mp hn).1
    rw [map_smul, dyadic_tower, min_eq_right hle]
  rw [← he, fixed_level (power k) (power_pos k) n y hfix]
  have hsum : 0 ≤ B * ∑ i ∈ S, |d i| / mesh (i+1) :=
    mul_nonneg hB (sum_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (mesh_pos _).le))
  apply (sq_le_sq₀ (norm_nonneg y) hsum).mpr
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((liftMean_norm_le (stop i) x).trans (hx i))
    (abs_nonneg _)).trans_eq (by ring)

end BL.Q6
