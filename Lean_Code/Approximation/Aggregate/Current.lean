import Lean_Code.Approximation.Aggregate.Tails

/-! # The finite array of errors at the current level -/

open MeasureTheory Finset Classical
open scoped ENNReal
noncomputable section

namespace BL.A1.Aggregate

private theorem sum_power {ι : Type} (f : ι → ℝ) (s : Finset ι)
    (q : ℝ) (hq : 1 ≤ q) :
    ∑ i ∈ s, (f i ^ 2) ^ q ≤ (∑ i ∈ s, f i ^ 2) ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (add_le_add (le_refl _) ih).trans
      (Real.add_rpow_le_rpow_add (sq_nonneg _) (by positivity) hq)

/-- The ℓp length of one row is no larger than its Euclidean length. -/
private theorem row_power {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (p : ℝ) (hp : 2 < p) (b : ℝ) (hb : 0 ≤ b) (h : ∑ i, f i ^ 2 ≤ b ^ 2) :
    ∑ i, (f i) ^ p ≤ b ^ p := by
  have he (z : ℝ) (hz : 0 ≤ z) : (z ^ 2) ^ (p/2) = z ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul hz]
    congr 1
    ring
  calc
    _ = ∑ i, (f i ^ 2) ^ (p/2) := sum_congr rfl fun i _ => (he _ (hf i)).symm
    _ ≤ (∑ i, f i ^ 2) ^ (p/2) := sum_power _ _ _ (by linarith)
    _ ≤ (b ^ 2) ^ (p/2) := Real.rpow_le_rpow (by positivity) h (by linarith)
    _ = _ := he _ hb

variable (D : Weighted μ RectIndex) (n : ℕ)

private def currentValue (e : Label n → H n → ℝ) (j : Rect n) : ℝ :=
  Real.sqrt (d (n+1)) * e j.1 j.2

private def currentSet (n : ℕ) := (univ : Finset (Rect n)).image (atLevel n)

/-- An array with the weighted errors on level n and zero elsewhere. -/
def current (e : Label n → H n → ℝ) : Seq D :=
  truncate D (currentSet n) (Function.extend (atLevel n) (currentValue n e) (fun _ => 0))

theorem current_none (e : Label n → H n → ℝ) : current D n e none = 0 := by
  simp [current, truncate_apply, currentSet, atLevel]

theorem current_other (e : Label n → H n → ℝ) {m : ℕ} (hm : m ≠ n) (j : Rect m) :
    current D n e (some ⟨m,j⟩) = 0 := by
  have hnot : some (⟨m,j⟩ : RectIndex) ∉ currentSet n := by
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact hm (Sigma.mk.inj (Option.some.inj he)).1.symm
  rw [current, truncate_apply, if_neg hnot]

theorem current_here (e : Label n → H n → ℝ) (j : Rect n) :
    current D n e (some ⟨n,j⟩) = Real.sqrt (d (n+1)) * e j.1 j.2 := by
  change current D n e (atLevel n j) = _
  rw [current, truncate_apply, if_pos (show atLevel n j ∈ currentSet n from
    mem_image_of_mem _ (mem_univ j)), (atLevel_injective n).extend_apply]
  rfl

theorem current_power (e : Label n → H n → ℝ) (he : ∀ t u, 0 ≤ e t u) :
    ‖current D n e‖ ^ D.p =
      ∑ t : Label n, ∑ u : H n, (Real.sqrt (d (n+1)) * e t u) ^ D.p := by
  let a := Function.extend (atLevel n) (currentValue n e) (fun _ => 0)
  have h := lp.norm_sum_single (E := fun _ : Option RectIndex => ℝ)
    D.exponent_pos a (currentSet n)
  rw [D.exponent_real] at h
  change ‖current D n e‖ ^ D.p = ∑ i ∈ currentSet n, ‖a i‖ ^ D.p at h
  rw [currentSet, sum_image (atLevel_injective n).injOn] at h
  change ‖current D n e‖ ^ D.p = ∑ j : Rect n, ‖a (atLevel n j)‖ ^ D.p at h
  rw [h, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  have hpos : 0 ≤ Real.sqrt (d (n+1)) * e t u := mul_nonneg (Real.sqrt_nonneg _) (he _ _)
  rw [show a (atLevel n (t,u)) = _ from (atLevel_injective n).extend_apply _ _ _]
  exact congrArg (fun z : ℝ => z ^ D.p) (Real.norm_of_nonneg hpos)


private lemma cost_power (x : ℝ) (hx : 0 ≤ x) :
    (cost D n * x) ^ D.p = 2 * d (n+1) *
      ((Real.sqrt (d (n+1))) ^ D.p * (64 / (d (n+1) : ℝ) * x) ^ D.p) := by
  let a := (d (n+1) : ℝ)
  have he : cost D n * x =
      (2*a) ^ D.p⁻¹ * (Real.sqrt a * (64 / a * x)) := by
    unfold cost a
    rw [one_div]
    ring
  have ha : 0 < a := d_real_pos _
  rw [he, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_inv_rpow (by positivity) D.p_pos.ne',
    Real.mul_rpow (by positivity) (by positivity)]

theorem current_bound (e : Label n → H n → ℝ) (he : ∀ t u, 0 ≤ e t u)
    (x : D.X) (hs : ∀ t, ∑ u, e t u ^ 2 ≤ (64 / (d (n+1) : ℝ)) ^ 2 * ‖D.ι x‖ ^ 2) :
    ‖current D n e‖ ≤ cost D n * ‖D.ι x‖ := by
  have hscale := cost_nonneg D n
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) D.p_pos).mp
  rw [current_power _ _ _ he, cost_power _ _ _ (norm_nonneg _)]
  let b := 64 / (d (n+1) : ℝ) * ‖D.ι x‖
  let M := Real.sqrt (d (n+1))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hb : 0 ≤ b := by unfold b; positivity
  calc
    _ ≤ ∑ _t : Label n, M ^ D.p * b ^ D.p := by
      refine sum_le_sum ?_
      intro t _
      have hrow := row_power (e t) (he t) D.p D.hp b hb
        (by unfold b; rw [mul_pow]; exact hs t)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ M ^ D.p))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun u _ => Real.mul_rpow hM (he t u))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, Nat.mul_comm, Nat.cast_mul, Nat.cast_ofNat]

end BL.A1.Aggregate
end
