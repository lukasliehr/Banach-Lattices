import Mathlib

/-!
# Finite signs in a real normed lattice

The recursive average keeps the sign choices finite. A fourth-degree polynomial
bounds the mean modulus below in the scalar case. Testing deterministic signed
sums against positive functionals then gives the order estimate.
-/

namespace BL.Q7

open Finset

noncomputable section

/-- Average of the moduli of all sign choices on the first `n` vectors,
starting at `x`. -/
private def signMean {X : Type*} [AddCommGroup X] [Module ℝ X] [Lattice X]
    (v : ℕ → X) : ℕ → X → X
  | 0, x => |x|
  | n + 1, x => (1 / 2 : ℝ) • (signMean v n (x + v n) + signMean v n (x - v n))

/-- The quartic minorant of the modulus with the denominator cleared. -/
private lemma scalar_minorant (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    3 * t ^ 2 * x ^ 2 - x ^ 4 ≤ 2 * t ^ 3 * |x| := by
  have h : 0 ≤ |x| * (|x| - t) ^ 2 * (|x| + 2 * t) := by positivity
  calc
    3 * t ^ 2 * x ^ 2 - x ^ 4 = 3 * t ^ 2 * |x| ^ 2 - (|x| ^ 2) ^ 2 := by
      rw [sq_abs]
      ring
    _ ≤ 2 * t ^ 3 * |x| := by linarith only [h]

/-- At each step the second moment updates exactly and the fourth moment
has an upper error of twice the fourth power of the new coefficient. -/
private lemma scalar_moments (v : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (x : ℝ) :
    3 * t ^ 2 * (x ^ 2 + ∑ i ∈ range n, v i ^ 2) -
      (x ^ 4 + 6 * x ^ 2 * (∑ i ∈ range n, v i ^ 2) +
        3 * (∑ i ∈ range n, v i ^ 2) ^ 2) ≤ 2 * t ^ 3 * signMean v n x := by
  induction n generalizing x with
  | zero => simpa [signMean] using scalar_minorant t ht x
  | succ n ih =>
    rw [sum_range_succ, signMean, smul_eq_mul]
    linarith only [ih (x + v n), ih (x - v n), show 0 ≤ v n ^ 4 by positivity]

private lemma signMean_nonneg {X : Type*} [AddCommGroup X] [Module ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (v : ℕ → X) (n : ℕ) (x : X) :
    0 ≤ signMean v n x := by
  induction n generalizing x with
  | zero => exact abs_nonneg x
  | succ n ih =>
    rw [signMean]
    exact smul_nonneg (by norm_num) (add_nonneg (ih _) (ih _))

/-- A scalar lower Khintchine bound with constant two. -/
private lemma sqrt_le_signMean (v : ℕ → ℝ) (n : ℕ) :
    Real.sqrt (∑ i ∈ range n, v i ^ 2) ≤ 2 * signMean v n 0 := by
  let S := ∑ i ∈ range n, v i ^ 2
  let r := Real.sqrt S
  change r ≤ _
  have hr : r ^ 2 = S := Real.sq_sqrt (by unfold S; positivity)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg S
  rcases hr₀.eq_or_lt with hz | hpos
  · rw [← hz]
    exact mul_nonneg (by norm_num) (signMean_nonneg _ _ _)
  have h : 3 * (2 * r) ^ 2 * S - 3 * S ^ 2 ≤ 2 * (2 * r) ^ 3 * signMean v n 0 := by
    simpa [S] using scalar_moments v (2 * r) (by positivity) n 0
  rw [← hr] at h
  apply le_of_mul_le_mul_left _ (show 0 < 8 * r ^ 3 by positivity)
  linarith only [h, show 0 ≤ r ^ 4 by positivity]

private lemma signed_scalar_bound (v : ℕ → ℝ) (n : ℕ) (s : Finset ℕ)
    (hs : s ⊆ range n) (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
    ∑ i ∈ s, e i * v i ≤ Real.sqrt s.card * (2 * signMean v n 0) := by
  calc
    ∑ i ∈ s, e i * v i ≤ ∑ i ∈ s, |v i| := by
      refine sum_le_sum ?_
      intro i _
      calc
        e i * v i ≤ |e i * v i| := le_abs_self _
        _ = |e i| * |v i| := abs_mul _ _
        _ ≤ |v i| := mul_le_of_le_one_left (abs_nonneg _) (he i)
    _ ≤ Real.sqrt ((s.card : ℝ) * ∑ i ∈ s, |v i| ^ 2) :=
      Real.le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq
    _ ≤ Real.sqrt s.card * (2 * signMean v n 0) := by
      rw [Real.sqrt_mul (by positivity)]
      simp only [sq_abs]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      refine le_trans (Real.sqrt_le_sqrt ?_) (sqrt_le_signMean v n)
      exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (v i))

section Lattice

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Separate the difference of two vectors from the closed positive cone. -/
private lemma le_of_monotone_dual {x y : X}
    (h : ∀ f : X →L[ℝ] ℝ, Monotone f → f x ≤ f y) : x ≤ y := by
  by_contra hn
  have hnot : y - x ∉ Set.Ici (0 : X) := by simpa using hn
  obtain ⟨f, t, hlt, hset⟩ :=
    geometric_hahn_banach_point_closed (convex_Ici (0 : X)) isClosed_Ici hnot
  have ht : t < 0 := by simpa using hset 0 le_rfl
  have hf : ∀ z : X, 0 ≤ z → 0 ≤ f z := by
    intro z hz
    by_contra! hneg
    have hc : 0 ≤ t / f z := div_nonneg_of_nonpos ht.le hneg.le
    have h' := hset ((t / f z) • z) (smul_nonneg hc hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h'
    exact lt_irrefl _ h'
  have hmono : Monotone f := by
    intro a b hab
    have p := hf (b - a) (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at p
  rw [map_sub] at hlt
  exact (not_lt_of_ge (sub_nonneg.mpr (h f hmono))) (hlt.trans ht)

omit [HasSolidNorm X] [PosSMulMono ℝ X] [IsOrderedAddMonoid X] in
private lemma map_signMean_le (f : X →L[ℝ] ℝ) (hf : Monotone f)
    (v : ℕ → X) (n : ℕ) (x : X) :
    signMean (f ∘ v) n (f x) ≤ f (signMean v n x) := by
  induction n generalizing x with
  | zero =>
    rw [signMean, signMean, abs, sup_le_iff]
    exact ⟨hf (le_abs_self x), by simpa using hf (neg_le_abs x)⟩
  | succ n ih =>
    rw [signMean, signMean, map_smul, map_add]
    apply smul_le_smul_of_nonneg_left _ (by norm_num)
    simpa only [Function.comp_apply, map_add, map_sub] using
      add_le_add (ih (x + v n)) (ih (x - v n))

private lemma update_coeff_bound (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) (a : ℕ)
    (c : ℝ) (hc : |c| ≤ 1) : ∀ i, |Function.update e a c i| ≤ 1 := by
  intro i
  by_cases hi : i = a
  · simpa [hi] using hc
  · simpa [Function.update_of_ne hi] using he i

omit [HasSolidNorm X] [PosSMulMono ℝ X] [IsOrderedAddMonoid X] [Lattice X] in
private lemma update_coeff_sum (v : ℕ → X) (s : Finset ℕ) {a : ℕ}
    (ha : a ∉ s) (e : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ s, Function.update e a c i • v i = ∑ i ∈ s, e i • v i := by
  refine sum_congr rfl ?_
  intro i hi
  rw [Function.update_of_ne (show i ≠ a from ne_of_mem_of_not_mem hi ha)]

omit [HasSolidNorm X] [PosSMulMono ℝ X] in
/-- A sum of moduli is bounded above whenever every deterministic signed sum is. -/
private lemma sum_abs_le_of_signed (v : ℕ → X) (s : Finset ℕ) (y : X)
    (h : ∀ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) → ∑ i ∈ s, e i • v i ≤ y) :
    ∑ i ∈ s, |v i| ≤ y := by
  induction s using Finset.induction_on generalizing y with
  | empty => simpa using h (fun _ => 0) (by simp)
  | @insert a s ha ih =>
    have step (c : ℝ) (hc : |c| ≤ 1) : c • v a + ∑ i ∈ s, |v i| ≤ y := by
      apply le_sub_iff_add_le'.mp
      apply ih
      intro e he
      apply le_sub_iff_add_le'.mpr
      have h' := h _ (update_coeff_bound e he a c hc)
      rw [sum_insert ha, Function.update_self, update_coeff_sum _ _ ha] at h'
      exact h'
    rw [sum_insert ha, abs, sup_add, sup_le_iff]
    exact ⟨by simpa using step 1 (by norm_num), by simpa using step (-1) (by norm_num)⟩

omit [PosSMulMono ℝ X] in
private lemma signMean_norm_bound (v : ℕ → X) (C : ℝ) (n : ℕ) (x : X)
    (h : ∀ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) → ‖x + ∑ i ∈ range n, e i • v i‖ ≤ C) :
    ‖signMean v n x‖ ≤ C := by
  induction n generalizing x with
  | zero => simpa [signMean, norm_abs_eq_norm] using h (fun _ => 0) (by simp)
  | succ n ih =>
    have step (c : ℝ) (hc : |c| ≤ 1) :
        ‖signMean v n (x + c • v n)‖ ≤ C := by
      apply ih
      intro e he
      have h' := h _ (update_coeff_bound e he n c hc)
      rw [sum_range_succ, Function.update_self, update_coeff_sum _ _ (notMem_range_self),
          add_comm _ (c • v n), ← add_assoc] at h'
      exact h'
    have h₁ : ‖signMean v n (x + v n)‖ ≤ C := by simpa using step 1 (by norm_num)
    have h₂ : ‖signMean v n (x - v n)‖ ≤ C := by
      simpa [sub_eq_add_neg] using step (-1) (by norm_num)
    rw [signMean, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    linarith only [h₁, h₂, norm_add_le (signMean v n (x + v n)) (signMean v n (x - v n))]

end Lattice

/-- Every subset of the first `n` vectors obeys a simultaneous square-root bound
by a single positive vector of norm at most twice the signed-sum bound. -/
theorem signs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] (v : ℕ → X) (C : ℝ)
    (hv : ∀ (s : Finset ℕ) (e : ℕ → ℝ), (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • v i‖ ≤ C)
    (n : ℕ) : ∃ w : X, 0 ≤ w ∧ ‖w‖ ≤ 2 * C ∧
      ∀ s : Finset ℕ, s ⊆ Finset.range n → ∑ i ∈ s, |v i| ≤ Real.sqrt s.card • w := by
  refine ⟨(2 : ℝ) • signMean v n 0,
    smul_nonneg (by norm_num) (signMean_nonneg _ _ _), ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply signMean_norm_bound
    intro e he
    simpa using hv (range n) e he
  · intro s hs
    apply sum_abs_le_of_signed
    intro e he
    apply le_of_monotone_dual
    intro f hf
    rw [map_sum, map_smul, map_smul]
    simp only [map_smul, smul_eq_mul]
    have hmean : signMean (f ∘ v) n 0 ≤ f (signMean v n 0) := by
      simpa using map_signMean_le f hf v n 0
    exact (signed_scalar_bound (f ∘ v) n s hs e he).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmean (by norm_num)) (Real.sqrt_nonneg _))

end

end BL.Q7

namespace BL.Q7

open Finset
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [HasSolidNorm X] in
theorem smul_modulus (a : ℝ) (x : X) : |a • x| = |a| • |x| := by
  have he (r : ℝ) (hr : 0 ≤ r) (y : X) : |r • y| ≤ r • |y| :=
    abs_le'.mpr ⟨smul_le_smul_of_nonneg_left (le_abs_self _) hr, by
      rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs _) hr⟩
  have hpos (r : ℝ) (hr : 0 < r) : |r • x| = r • |x| := by
    refine le_antisymm (he _ hr.le _) ?_
    have h := he _ (inv_pos.mpr hr).le (r • x)
    rw [inv_smul_smul₀ hr.ne'] at h
    exact (smul_le_smul_of_nonneg_left h hr.le).trans_eq (smul_inv_smul₀ hr.ne' _)
  rcases lt_trichotomy a 0 with h | h | h
  · rw [abs_of_neg h,← hpos _ (neg_pos.mpr h),neg_smul,abs_neg]
  · simp [h]
  · rw [abs_of_pos h,hpos _ h]

/-- A common positive majorant for weighted sums of the moduli. -/
theorem weightedSigns (v : ℕ → X) (s : Finset ℕ) (C : ℝ)
    (hv : ∀ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • v i‖ ≤ C) :
    ∃ w : X, 0 ≤ w ∧ ‖w‖ ≤ 2 * C ∧ ∀ a : ℕ → ℝ,
      ∑ i ∈ s, |a i| • |v i| ≤ Real.sqrt (∑ i ∈ s, a i^2) • w := by
  obtain ⟨n,hs⟩ := Finset.exists_nat_subset_range s
  let z := fun i : ℕ => if i ∈ s then v i else 0
  have hnorm : ‖signMean z n 0‖ ≤ C := by
    apply signMean_norm_bound
    intro e he
    rw [zero_add,← sum_subset hs (fun i _ hi => by simp [z,hi])]
    exact le_trans (le_of_eq (congrArg norm (sum_congr rfl fun i hi => by
      rw [show z i = v i by simp [z,hi]]))) (hv e he)
  refine ⟨(2:ℝ) • signMean z n 0, smul_nonneg (by norm_num) (signMean_nonneg ..),
    ?_, ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hnorm (by norm_num)
  intro a
  simp_rw [← smul_modulus]
  apply sum_abs_le_of_signed
  intro e he
  apply le_of_monotone_dual
  intro f hf
  rw [map_sum,map_smul,map_smul]
  simp only [map_smul,smul_eq_mul]
  have hmean : signMean (f ∘ z) n 0 ≤ f (signMean z n 0) := by
    simpa using map_signMean_le f hf z n 0
  calc
    _ ≤ ∑ i ∈ s, |a i| * |f (z i)| := by
      refine sum_le_sum fun i hi => ?_
      have heq : z i = v i := if_pos hi
      rw [heq, ← abs_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (he i))
    _ ≤ _ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans ?_
      simp only [sq_abs]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      refine le_trans (Real.sqrt_le_sqrt ?_) ((sqrt_le_signMean (f ∘ z) n).trans
        (mul_le_mul_of_nonneg_left hmean (by norm_num)))
      exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (f (z i)))


/-- Scalar ℓ² bound on the positive functional values of the moduli. -/
theorem square_lower (v : ℕ → X) (s : Finset ℕ) (C : ℝ)
    (hv : ∀ e : ℕ → ℝ, (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • v i‖ ≤ C)
    (φ : StrongDual ℝ X) (hφ : Monotone φ) :
    Real.sqrt (∑ i ∈ s, (φ |v i|)^2) ≤ 2 * ‖φ‖ * C := by
  obtain ⟨w,hw,hn,hu⟩ := weightedSigns v s C hv
  let a := fun i => φ |v i|
  have ha (i) : 0 ≤ a i := (map_zero φ).symm.le.trans (hφ (abs_nonneg _))
  have h := hφ (hu a)
  rw [map_sum,map_smul,smul_eq_mul] at h
  have he : ∑ i ∈ s, φ (|a i| • |v i|) = ∑ i ∈ s, (a i)^2 :=
    sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,abs_of_nonneg (ha i),sq]
  rw [he] at h
  let r := Real.sqrt (∑ i ∈ s, (a i)^2)
  have hr : r ^ 2 = ∑ i ∈ s, (a i)^2 := Real.sq_sqrt (by positivity)
  have hle : r ≤ φ w := by
    rcases (show 0 ≤ r from Real.sqrt_nonneg _).eq_or_lt with hz | hp
    · exact hz.ge.trans ((map_zero φ).symm.le.trans (hφ hw))
    · apply le_of_mul_le_mul_left _ hp
      rw [← sq, hr]
      exact h
  exact hle.trans ((Real.le_norm_self _).trans ((φ.le_opNorm w).trans
    ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring))))

end
end BL.Q7
