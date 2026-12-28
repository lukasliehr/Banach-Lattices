import Mathlib

/-!
# The scalar sign constraint for R7

A sign-compatible affine form vanishes at every admissible point of
the nonlinear zero set. Three explicit vectors in that set suffice
when all three coefficients of the nonlinear form are nonzero.
-/

open Filter Topology
namespace BL.R7

local notation "V" => Fin 3 → ℝ

/-- The coordinatewise duality map at exponent `p`. -/
noncomputable def j (p : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => x i * |x i| ^ (p - 2)

private noncomputable def power (p x : ℝ) : ℝ := x * |x| ^ (p - 2)

private theorem power_neg (p x : ℝ) : power p (-x) = -power p x := by
  simp [power]

private theorem power_zero (p : ℝ) : power p 0 = 0 := by
  simp [power]

private theorem power_mul (p x y : ℝ) : power p (x * y) = power p x * power p y := by
  simp only [power, abs_mul, Real.mul_rpow (abs_nonneg x) (abs_nonneg y)]
  ring

private theorem power_continuous {p : ℝ} (hp : 2 < p) : Continuous (power p) :=
  continuous_id.mul (continuous_id.abs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le)))

private theorem power_strictMono {p : ℝ} (hp : 2 < p) : StrictMono (power p) := by
  have pos : ∀ {x y : ℝ}, 0 ≤ x → x < y → power p x < power p y := by
    intro x y hx hxy
    have hy := hx.trans_lt hxy
    unfold power
    rw [abs_of_nonneg hx, abs_of_pos hy]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxy.le (sub_nonneg.mpr hp.le)) hx).trans_lt
      (mul_lt_mul_of_pos_right hxy (Real.rpow_pos_of_pos hy _))
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · exact pos hx hxy
  rcases le_or_gt y 0 with hy | hy
  · have h := pos (neg_nonneg.mpr hy) (neg_lt_neg hxy)
    rwa [power_neg, power_neg, neg_lt_neg_iff] at h
  · have h := pos le_rfl (neg_pos.mpr hx)
    rw [power_neg, power_zero] at h
    exact (neg_pos.mp h).trans (by simpa only [power_zero] using pos le_rfl hy)

private theorem power_surjective {p : ℝ} (hp : 2 < p) : Function.Surjective (power p) := by
  intro t
  let M := |t| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have hM' := zero_le_one.trans hM
  have hbound : |t| ≤ power p M := by
    refine le_trans (show |t| ≤ M from le_add_of_nonneg_right zero_le_one) ?_
    unfold power
    rw [abs_of_nonneg hM']
    exact le_mul_of_one_le_right hM' (Real.one_le_rpow hM (sub_nonneg.mpr hp.le))
  apply intermediate_value_univ (-M) M (power_continuous hp)
  rw [Set.mem_Icc, power_neg, neg_le]
  exact ⟨(neg_le_abs _).trans hbound, (le_abs_self _).trans hbound⟩

/-- A continuous coefficient of a factor changing sign must vanish
at the crossing if the product is nonnegative nearby. -/
private theorem crossing {g f : ℝ → ℝ} {a : ℝ} (hg : StrictMono g) (hf : Continuous f)
    (h : ∀ᶠ t in 𝓝 a, 0 ≤ f t * (g t - g a)) : f a = 0 := by
  apply le_antisymm
  · by_contra! hpos
    have hh := h.and (hf.continuousAt.eventually (lt_mem_nhds hpos))
    have hlt : ∀ᶠ t in 𝓝[<] a, t < a := self_mem_nhdsWithin
    obtain ⟨t, ht, hprod, hft⟩ := (hlt.and (hh.filter_mono nhdsWithin_le_nhds)).exists
    exact (mul_neg_of_pos_of_neg hft (sub_neg.mpr (hg ht))).not_ge hprod
  · by_contra! hneg
    have hh := h.and (hf.continuousAt.eventually (gt_mem_nhds hneg))
    have hgt : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
    obtain ⟨t, ht, hprod, hft⟩ := (hgt.and (hh.filter_mono nhdsWithin_le_nhds)).exists
    exact (mul_neg_of_neg_of_pos hft (sub_pos.mpr (hg ht))).not_ge hprod

private theorem zero_on_root {p : ℝ} (hp : 2 < p) {a d b : V} (hb : b ≠ 0)
    (hs : ∀ x t : V, 4 * ‖t‖ < ‖x‖ → 0 ≤ (a ⬝ᵥ x + d ⬝ᵥ t) * (b ⬝ᵥ j p x))
    {x t : V} (hx : b ⬝ᵥ j p x = 0) (ht : 4 * ‖t‖ < ‖x‖) :
    a ⬝ᵥ x + d ⬝ᵥ t = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
  change b i ≠ 0 at hi
  let z : ℝ → V := fun s => Function.update x i s
  have hzx : z (x i) = x := Function.update_eq_self _ _
  have hzc : Continuous z := by
    apply continuous_pi
    intro l
    by_cases hli : l = i
    · simp [z, hli]
      exact continuous_id
    · simp [z, Function.update_of_ne hli]
      exact continuous_const
  have hj (s : ℝ) : j p (z s) = j p x + Pi.single i (power p s - power p (x i)) := by
    ext l
    by_cases hli : l = i
    · simp [z, j, power, hli]
    · simp [z, j, Function.update_of_ne hli, Pi.single_eq_of_ne hli]
  let f : ℝ → ℝ := fun s => (a ⬝ᵥ z s + d ⬝ᵥ t) * b i
  have hf : Continuous f := ((continuous_const.dotProduct hzc).add continuous_const).mul
    continuous_const
  have he : ∀ᶠ s in 𝓝 (x i), 4 * ‖t‖ < ‖z s‖ :=
    hzc.norm.continuousAt.eventually (lt_mem_nhds (by simpa only [hzx] using ht))
  have hsign : ∀ᶠ s in 𝓝 (x i), 0 ≤ f s * (power p s - power p (x i)) := by
    filter_upwards [he] with s hst
    have h := hs (z s) t hst
    rw [hj, dotProduct_add, hx, zero_add, dotProduct_single, ← mul_assoc] at h
    exact h
  have hzero := crossing (power_strictMono hp) hf hsign
  simp only [f, hzx] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right hi

private theorem dot_three (a : V) (x y z : ℝ) :
    a ⬝ᵥ ![x, y, z] = a 0 * x + a 1 * y + a 2 * z := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem dot_j_three (p : ℝ) (b : V) (x y z : ℝ) :
    b ⬝ᵥ j p ![x, y, z] =
      b 0 * power p x + b 1 * power p y + b 2 * power p z := by
  simp [dotProduct, Fin.sum_univ_three, j, power]

private theorem double_root {p : ℝ} (hp : 2 < p) :
    ∃ r : ℝ, power p r = 2 ∧ 2 - r ≠ 0 := by
  obtain ⟨r, hr⟩ := power_surjective hp 2
  refine ⟨r, hr, ?_⟩
  intro he
  have hr' := (sub_eq_zero.mp he).symm
  have hpow : 1 < (2 : ℝ) ^ (p - 2) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp)
  rw [hr', power, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hr
  linarith

/-- Produce one nonzero root, and show that a linear form vanishing
on the root set must miss at least one coordinate. -/
private theorem roots {p : ℝ} (hp : 2 < p) {a b : V}
    (h : ∀ x : V, b ⬝ᵥ j p x = 0 → a ⬝ᵥ x = 0) :
    (∃ x : V, x ≠ 0 ∧ b ⬝ᵥ j p x = 0) ∧ ∃ i, a i = 0 := by
  by_cases hz : ∃ i, b i = 0
  · obtain ⟨i, hi⟩ := hz
    let x : V := Pi.single i 1
    have hj : j p x = x := by
      ext l
      by_cases hl : l = i
      · simp [x, j, hl]
      · simp [x, j, Pi.single_eq_of_ne hl]
    have hx : b ⬝ᵥ j p x = 0 := by
      rw [hj, dotProduct_single, hi, zero_mul]
    have hxne : x ≠ 0 := by
      apply Function.ne_iff.mpr
      exact ⟨i, by simp [x]⟩
    refine ⟨⟨x, hxne, hx⟩, i, ?_⟩
    simpa only [x, dotProduct_single, mul_one] using h x hx
  push Not at hz
  choose c hc using fun i => power_surjective hp (b i)⁻¹
  have hc0 : c 0 ≠ 0 := by
    intro he
    have h0 := hc 0
    rw [he, power_zero] at h0
    exact (inv_ne_zero (hz 0)) h0.symm
  have hbc (i : Fin 3) : b i * power p (c i) = 1 := by
    rw [hc, mul_inv_cancel₀ (hz i)]
  obtain ⟨r, hr, hrne⟩ := double_root hp
  have hx : b ⬝ᵥ j p ![c 0, -c 1, 0] = 0 := by
    rw [dot_j_three, power_neg, mul_neg, hbc, hbc, power_zero]
    ring
  have hy : b ⬝ᵥ j p ![0, c 1, -c 2] = 0 := by
    rw [dot_j_three, power_zero, power_neg, mul_neg, hbc, hbc]
    ring
  have hz' : b ⬝ᵥ j p ![c 0, c 1, -(r * c 2)] = 0 := by
    rw [dot_j_three, power_neg, power_mul, hr, mul_neg, mul_left_comm (b 2), hbc, hbc, hbc]
    ring
  refine ⟨⟨![c 0, -c 1, 0], ?_, hx⟩, 0, ?_⟩
  · apply Function.ne_iff.mpr
    exact ⟨0, by simpa using hc0⟩
  have h1 := h _ hx
  have h2 := h _ hy
  have h3 := h _ hz'
  rw [dot_three] at h1 h2 h3
  have he : (2 - r) * (a 0 * c 0) = 0 := by
    linear_combination h3 + (1 - r) * h1 - r * h2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hrne)).resolve_right hc0

/-- At every admissible pair the affine and duality forms have matching
signs. This forces the second linear part to vanish and one coordinate
of the first linear part to vanish. -/
theorem sign_constraint (p : ℝ) (hp : 2 < p) (a d b : Fin 3 → ℝ) (hb : b ≠ 0)
    (hs : ∀ x t : Fin 3 → ℝ, 4 * ‖t‖ < ‖x‖ →
      0 ≤ (a ⬝ᵥ x + d ⬝ᵥ t) * (b ⬝ᵥ j p x)) :
    d = 0 ∧ ∃ i, a i = 0 := by
  have ha : ∀ x : V, b ⬝ᵥ j p x = 0 → a ⬝ᵥ x = 0 := by
    intro x hx
    by_cases hzero : x = 0
    · simp [hzero]
    have ht : 4 * ‖(0 : V)‖ < ‖x‖ := by simpa using norm_pos_iff.mpr hzero
    simpa using zero_on_root hp hb hs hx ht
  obtain ⟨⟨x, hxne, hx⟩, hai⟩ := roots hp ha
  refine ⟨?_, hai⟩
  ext i
  have hpos := norm_pos_iff.mpr hxne
  let r := ‖x‖ / 8
  have hr : 0 < r := by unfold r; positivity
  have ht : 4 * ‖(Pi.single i r : V)‖ < ‖x‖ := by
    rw [Pi.norm_single, Real.norm_of_nonneg hr.le]
    unfold r
    linarith
  have he := zero_on_root hp hb hs hx ht
  rw [ha _ hx, zero_add, dotProduct_single] at he
  exact (mul_eq_zero.mp he).resolve_right hr.ne'

end BL.R7
