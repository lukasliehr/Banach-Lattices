import Lean_Code.Core.Order

/-!
# A quantitative contradiction for a retraction of continuous functions

The proof tests the whole order interval of each vector, without constructing
a lattice order on the continuous dual. A large value of a functional on that
interval is used by choosing one witness. On disjoint input functions these
witnesses would have linear growth, whereas the sign estimate gives at most
square root growth.
-/

open Filter Topology
namespace BL.Q7

local notation "I" => Set.Icc (0 : ℝ) 1
local notation "CI" => C(I, ℝ)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Images of an order partition under an arbitrary bounded operator have
bounded signed sums. Neither the operator nor its left inverse need be positive. -/
theorem signed_image (T : CI →L[ℝ] X) (f : ℕ → CI)
    (hf : ∀ s : Finset ℕ, ∑ i ∈ s, |f i| ≤ 1) (s : Finset ℕ) (e : ℕ → ℝ)
    (he : ∀ i, |e i| ≤ 1) : ‖∑ i ∈ s, e i • T (f i)‖ ≤ ‖T‖ := by
  have ha : ‖∑ i ∈ s, e i • f i‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr (fun t => ?_)
    rw [ContinuousMap.sum_apply, Real.norm_eq_abs]
    have h := ContinuousMap.le_def.mp (hf s) t
    rw [ContinuousMap.sum_apply, ContinuousMap.one_apply] at h
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans h)
    intro i _
    rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, ContinuousMap.abs_apply]
    exact mul_le_of_le_one_left (abs_nonneg _) (he i)
  simpa only [map_sum, map_smul, mul_one] using T.le_opNorm_of_le ha

/-- Positive successive differences of a decreasing family in the unit order
interval have all finite sums bounded by one. -/
theorem diff_partition (h : ℕ → CI) (ha : Antitone h)
    (hb : ∀ n, 0 ≤ h n ∧ h n ≤ 1) (b : ℕ → ℕ) (hm : Monotone b) (s : Finset ℕ) :
    ∑ i ∈ s, |h (b i) - h (b (i+1))| ≤ 1 := by
  obtain ⟨m, hs⟩ := s.exists_nat_subset_range
  have hpos : ∀ i, 0 ≤ h (b i) - h (b (i+1)) :=
    fun i => sub_nonneg.mpr (ha (hm (Nat.le_succ i)))
  simp_rw [abs_of_nonneg (hpos _)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hpos i)).trans ?_
  rw [Finset.sum_range_sub' (fun i => h (b i)) m]
  exact (sub_le_self _ (hb _).1).trans (hb _).2

variable [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]

/-- A common majorant for the subset sums of a finite prefix. -/
def PrefixBound (v : ℕ → X) (C : ℝ) : Prop :=
  ∀ n : ℕ, ∃ w : X, 0 ≤ w ∧ ‖w‖ ≤ 2 * C ∧
    ∀ s : Finset ℕ, s ⊆ Finset.range n → ∑ i ∈ s, |v i| ≤ Real.sqrt s.card • w

/-- A scalar functional cannot have uniformly large values on witnesses
dominated by the absolute values of a sequence with the prefix bound. -/
theorem small_test {v : ℕ → X} {C : ℝ} (hv : PrefixBound v C) (hC : 0 ≤ C)
    (R : X →L[ℝ] CI) (t : I) (y : ℕ → X) (hy : ∀ i, |y i| ≤ |v i|) :
    ∃ i, R (y i) t ≤ 1/2 := by
  by_contra! h
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * ‖R‖ * C)
  let n := m ^ 2
  obtain ⟨w, hw, hw', hwv⟩ := hv n
  let z := ∑ i ∈ Finset.range n, y i
  have hlow : (m : ℝ)^2 * (1/2) ≤ R z t := by
    dsimp [z]
    rw [map_sum, ContinuousMap.sum_apply]
    simpa [n] using Finset.sum_le_sum (s := Finset.range n) (fun i _ => (h i).le)
  have hz : |z| ≤ Real.sqrt ((Finset.range n).card : ℝ) • w :=
    (BL.abs_sum_le _ y).trans ((Finset.sum_le_sum (fun i _ => hy i)).trans
      (hwv _ (Finset.Subset.refl _)))
  rw [Finset.card_range, show n = m ^ 2 from rfl, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at hz
  have hz' : ‖z‖ ≤ (m : ℝ) * (2 * C) := by
    have hu := norm_le_norm_of_abs_le_abs (hz.trans (le_abs_self _))
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg _))
  have hu : R z t ≤ ‖R‖ * ((m : ℝ) * (2 * C)) := by
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact ((R z).norm_coe_le_norm t).trans ((R.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)))
  have hp : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  nlinarith [mul_lt_mul_of_pos_left hm hp]

/-- The order-interval version of the peak condition at a point. -/
def PeakTest (T : CI →L[ℝ] X) (R : X →L[ℝ] CI) (t : I) (g f : CI) : Prop :=
  f t = 1 ∧ ∀ x : X, |x| ≤ |T g - T f| → R x t ≤ 1/2

theorem stabilize (T : CI →L[ℝ] X) (R : X →L[ℝ] CI)
    (hs : ∀ f : ℕ → CI, (∀ s : Finset ℕ, ∑ i ∈ s, |f i| ≤ 1) →
      PrefixBound (fun i => T (f i)) ‖T‖)
    (t : I) (h : ℕ → CI) (ha : Antitone h)
    (hb : ∀ n, 0 ≤ h n ∧ h n ≤ 1 ∧ h n t = 1) :
    ∃ b : ℕ, ∀ k ≥ b, PeakTest T R t (h b) (h k) := by
  by_contra hf
  have bad : ∀ b : ℕ, ∃ k : ℕ, ∃ x : X, b ≤ k ∧ |x| ≤ |T (h b) - T (h k)| ∧
      1/2 < R x t := by
    intro b
    by_contra! hgood
    exact hf ⟨b, fun k hk => ⟨(hb k).2.2, fun x hx => hgood k x hk hx⟩⟩
  choose k x hx using bad
  let b : ℕ → ℕ := Nat.rec 0 (fun _ i => k i)
  have hmono : Monotone b := monotone_nat_of_le_succ (fun i => (hx (b i)).1)
  have hd := diff_partition h ha (fun i => ⟨(hb i).1, (hb i).2.1⟩) b hmono
  have hbound := hs _ hd
  obtain ⟨i, hi⟩ := small_test hbound T.opNorm_nonneg R t (fun j => x (b j)) (by
    intro j
    rw [map_sub]
    exact (hx (b j)).2.1)
  exact (hx (b i)).2.2.not_ge hi


omit [HasSolidNorm X] in
/-- Cutting at the old peak leaves a large evaluation. -/
theorem peak_witness (T : CI →L[ℝ] X) (R : X →L[ℝ] CI)
    (hRT : ∀ f, R (T f) = f) (t : I) (g f : CI) (hp : PeakTest T R t g f) :
    ∃ z, |z| ≤ |T f| ⊓ |T g| ∧ 1/2 ≤ R z t := by
  have h : |T f| ≤ |T f| ⊓ |T g| + |T g - T f| := by
    rw [inf_add]
    refine le_inf (le_add_of_nonneg_right (abs_nonneg _)) ?_
    have h' := (le_abs_self _).trans (abs_abs_sub_abs_le (T f) (T g))
    rwa [sub_le_iff_le_add', ← abs_neg (T f - T g), neg_sub] at h'
  obtain ⟨z, hz, hz'⟩ := split_abs (le_inf (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _) h
  have he := hp.2 (T f - z) hz'
  rw [map_sub, hRT, ContinuousMap.sub_apply, hp.1] at he
  exact ⟨z, hz, by linarith⟩

/-- Approximation by order-summable positive increments contradicts exhaustion. -/
theorem contradiction_of_increments (R : X →L[ℝ] CI)
    (z y : ℕ → X) (t : ℕ → I)
    (hz : ∀ i, |z i| ≤ y i ∧ 1/2 ≤ R (z i) (t i))
    (hcap : ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ → X) (w : X), (∀ n, 0 ≤ d n) ∧
      (∀ n : ℕ, ∑ i ∈ Finset.range n, d i ≤ w) ∧ ∀ n, ‖y n - d n‖ ≤ ε)
    (hex : ∀ (v : ℕ → X) (w : X), (∀ n : ℕ, ∑ i ∈ Finset.range n, |v i| ≤ w) →
      Tendsto (fun n => ‖R (v n)‖) atTop (𝓝 0)) : False := by
  let ε := (1/4) / (‖R‖ + 1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨d,w,hd,hs,herr⟩ := hcap ε he
  have hexists : ∀ i, ∃ v, |v| ≤ d i ∧ |z i - v| ≤ |y i - d i| := by
    intro i
    apply split_abs (hd i) (abs_nonneg _)
    exact (hz i).1.trans (sub_le_iff_le_add'.mp (le_abs_self _))
  choose v hv using hexists
  have hlim := hex v w fun n => (Finset.sum_le_sum (fun i _ => (hv i).1)).trans (hs n)
  obtain ⟨i, hi⟩ := (hlim.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)).exists
  have hzv := norm_le_norm_of_abs_le_abs (hv i).2
  have hsmall : ‖R (z i - v i)‖ ≤ 1/4 := by
    refine (R.le_opNorm_of_le (hzv.trans (herr i))).trans ?_
    calc
      _ ≤ (‖R‖ + 1) * ε := by gcongr; linarith
      _ = 1/4 := mul_div_cancel₀ _ (by positivity)
  have ev : R (z i) (t i) ≤ ‖R (z i)‖ := by
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _
  have tri := norm_add_le (R (z i - v i)) (R (v i))
  rw [map_sub, sub_add_cancel] at tri
  rw [map_sub] at hsmall
  linarith [(hz i).2]

end BL.Q7
