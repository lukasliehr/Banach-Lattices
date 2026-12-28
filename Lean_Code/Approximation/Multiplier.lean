import Lean_Code.Approximation.Walsh

/-!
# The local multiplier, its ℓ² bound and its commutator

Only real finite functions occur. The norm inequalities use sums of squares
with counting measure on each side so they also apply to normalized fibers.
-/

open Finset
noncomputable section
namespace BL.A1.Walsh

variable {r : ℕ}

theorem shift (b : Bits r) (f : Bits r → ℝ) (x : Bits r) :
    synth (fun a => f (a + b)) x = χ b x * synth f x := by
  unfold synth
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight b)
  intro a
  change _ = χ b x * (f (a+b) * χ (a+b) x)
  rw [add_left]
  have h : χ b x * χ b x = 1 := by rw [← add_left, self_add, zero_left]
  linear_combination -(f (a+b) * χ a x) * h

theorem coeff_shift (b : Bits r) (f : Bits r → ℝ) :
    coeff (fun x => χ b x * f x) = fun a => coeff f (a+b) := by
  funext a
  unfold coeff synth
  congr 1
  apply sum_congr rfl
  intro x _
  rw [add_right, comm x b]
  ring

theorem synth_sub (f g : Bits r → ℝ) :
    synth (f - g) = synth f - synth g := by
  ext x
  simp [synth, sub_mul, sum_sub_distrib]

theorem multiplier_energy (m f : Bits r → ℝ) (C : ℝ) (hm : ∀ a, |m a| ≤ C) :
    ∑ x, synth (fun a => m a * coeff f a) x ^ 2 ≤ C^2 * ∑ x, f x ^ 2 := by
  have he := parseval (coeff f)
  rw [synth_coeff] at he
  rw [parseval, he, mul_left_comm (C^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow, ← sq_abs (m i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm i) 2) (sq_nonneg _)

variable {n : ℕ}

def weight (c : Codes n) (a : G n) : ℝ :=
  max (1 - (c.length a : ℝ) * (128 / (d n : ℝ))) 0

def transform (c : Codes n) (f : G n → ℝ) : G n → ℝ :=
  synth fun a => weight c a * coeff f a

theorem weight_bound (c : Codes n) (a : G n) : |weight c a| ≤ 1 := by
  unfold weight
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (by positivity)) zero_le_one

theorem contract (c : Codes n) (f : G n → ℝ) :
    ∑ x, transform c f x ^ 2 ≤ ∑ x, f x ^ 2 := by
  simpa only [transform, one_pow, one_mul] using multiplier_energy (weight c) f 1 (weight_bound c)

theorem weight_diff (c : Codes n) (b : Fin (d n)) (a : G n) :
    |weight c (a + c.b b) - weight c a| ≤ 128 / (d n : ℝ) := by
  have h₁ : (c.length (a + c.b b) : ℝ) ≤ c.length a + (1:ℝ) := by
    exact_mod_cast (c.length_add a (c.b b)).trans (Nat.add_le_add_left (c.length_b b) _)
  have h₂ : (c.length a : ℝ) ≤ c.length (a + c.b b) + (1:ℝ) := by
    have h := (c.length_add (a + c.b b) (c.b b)).trans (Nat.add_le_add_left (c.length_b b) _)
    rw [add_assoc, self_add, add_zero] at h
    exact_mod_cast h
  have hp : (0:ℝ) ≤ 128 / d n := by positivity
  unfold weight
  exact (abs_sup_sub_sup_le_abs _ _ _).trans (abs_le.mpr (by
    constructor <;> linarith [mul_le_mul_of_nonneg_right h₁ hp, mul_le_mul_of_nonneg_right h₂ hp]))


theorem transform_zero (c : Codes n) : transform c 0 = 0 := by
  ext x
  simp [transform, coeff, synth]

theorem transform_const (c : Codes n) (y : ℝ) :
    transform c (fun _ => y) = fun _ => y := by
  have he : (fun a => weight c a * coeff (fun _ => y) a) =
      coeff (r := d n / 2) (fun _ => y) := by
    funext a
    by_cases h : a = 0
    · simp [h, weight, c.length_zero]
    · have hzero : (∑ x, χ x a) = 0 := by
        simpa only [comm a] using sum_zero h
      simp only [coeff, synth, ← mul_sum, hzero, mul_zero, zero_div]
  rw [transform, he, synth_coeff]

theorem transform_add (c : Codes n) (f g : G n → ℝ) :
    transform c (f+g) = transform c f + transform c g := by
  funext x
  simp [transform, coeff, synth, add_mul, sum_add_distrib, add_div, mul_add]

theorem transform_smul (c : Codes n) (t : ℝ) (f : G n → ℝ) :
    transform c (t • f) = t • transform c f := by
  have ha (a : G n) : coeff (t • f) a = t * coeff f a := by
    simp only [coeff, synth, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_div_assoc]
  funext x
  rw [Pi.smul_apply, smul_eq_mul, transform, transform, synth, synth, mul_sum]
  exact sum_congr rfl fun a _ => by rw [ha]; ring

/-- Commuting the local operator with multiplication by one of the
distinguishing characters. -/
theorem commutator (c : Codes n) (j : Fin (d n)) (f : G n → ℝ) :
    ∑ x, (χ (c.b j) x * transform c f x -
      transform c (fun y => χ (c.b j) y * f y) x)^2 ≤
        (128 / (d n : ℝ))^2 * ∑ x, f x ^ 2 := by
  let b := c.b j
  let m := fun a => weight c a - weight c (a+b)
  have he (x : G n) : χ b x * transform c f x -
      transform c (fun y => χ b y * f y) x =
      χ b x * synth (fun a => m a * coeff f a) x := by
    rw [transform, transform, coeff_shift, ← shift, ← shift]
    rw [← Pi.sub_apply]
    rw [← synth_sub]
    congr 2
    funext a
    simp only [Pi.sub_apply, m, add_assoc, self_add, add_zero, sub_mul]
  change ∑ x, (χ b x * transform c f x - transform c (fun y => χ b y * f y) x)^2 ≤ _
  simp_rw [he, mul_pow, show ∀ x, χ b x ^ 2 = 1 from fun x => by
    rw [sq, ← add_left, self_add, zero_left], one_mul]
  exact multiplier_energy _ _ _ (fun a => by unfold m; rw [abs_sub_comm]; exact weight_diff c j a)

end BL.A1.Walsh
