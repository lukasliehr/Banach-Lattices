import Lean_Code.Approximation.Fourier

/-! # The commutator on the current partition -/

open Filter MeasureTheory Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace BL.A1.Fourier

local notation "L" => Weighted.H μ

variable (C : ∀ n, Codes n) (n : ℕ) (t : Label n)

def signMask := {x : G (n+1) | σ C n t x = -1}

private theorem half_mask (g : G (n+1) → ℝ) :
    (signMask C n t).indicator g =
      (1/2 : ℝ) • g + ((if t.2 then 1 else -1) / (2 : ℝ)) •
        (fun x => Walsh.χ ((C (n+1)).b t.1) x * g x) := by
  ext x
  simp only [signMask, Set.indicator, Set.mem_ofPred, σ, Walsh.χ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  split_ifs <;> norm_num at * <;> ring

theorem row_error (g : G (n+1) → ℝ) :
    ∑ y, ((signMask C n t).indicator (Walsh.transform (C (n+1)) g) y -
      Walsh.transform (C (n+1)) ((signMask C n t).indicator g) y)^2 ≤
        (64 / (d (n+1) : ℝ))^2 * ∑ y, g y ^ 2 := by
  rw [half_mask C n t g, half_mask C n t (Walsh.transform _ _), Walsh.transform_add,
    Walsh.transform_smul, Walsh.transform_smul]
  refine le_trans ?_ (show (1/4:ℝ) * (∑ y,
    (Walsh.χ ((C (n+1)).b t.1) y * Walsh.transform (C (n+1)) g y -
      Walsh.transform (C (n+1)) (fun x => Walsh.χ ((C (n+1)).b t.1) x * g x) y)^2) ≤ _ from ?_)
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun y _ => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring
  · apply (mul_le_mul_of_nonneg_left (Walsh.commutator (C (n+1)) t.1 g)
      (by norm_num : (0:ℝ) ≤ 1/4)).trans
    exact le_of_eq (by ring)

def mask := {p : Prefix (n+1) | last p ∈ signMask C n t}

theorem table_error (f : Prefix (n+1) → ℝ) :
    ∑ p, (((mask C n t).indicator (table C n f) -
      table C n ((mask C n t).indicator f)) p)^2 ≤
      (64 / (d (n+1) : ℝ))^2 * ∑ p, f p ^ 2 := by
  have he (v : Prefix (n+1) → ℝ) (p : Prefix n) :
      row ((mask C n t).indicator v) p = (signMask C n t).indicator (row v p) := by
    funext y
    simp [row, mask, Set.indicator]
  rw [sum_append, sum_append n (fun p => f p ^ 2), mul_sum]
  refine sum_le_sum fun p _ => ?_
  have h := row_error C n t (row f p)
  rw [← he] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro y _
  simp [mask, Set.indicator, table_append]

abbrev M := Weighted.cut μ (measurableSet_sign C n t (-1))

def err (x : L) := M C n t (operator C n x) - operator C n (M C n t x)

theorem err_le (x : L) : ‖err C n t x‖ ≤ (64 / (d (n+1) : ℝ)) * ‖x‖ := by
  let P := grid (n+1)
  have he : ∀ ω, ω ∈ {w : Ω | σ C n t (w (n+1)) = -1} ↔
      P.read ω ∈ mask C n t := fun _ => Iff.rfl
  let f := P.mean x
  change ‖M C n t (P.step (table C n f)) -
    P.step (table C n (P.mean (M C n t x)))‖ ≤ _
  unfold M
  rw [P.cut_step _ he, P.mean_cut _ he, ← map_sub]
  exact (P.norm_step_le (by positivity) (table_error C n t f)).trans
    (mul_le_mul_of_nonneg_left (P.contract x) (by positivity))

abbrev F (u : H n) := Weighted.cut μ (measurableSet_E C n (t,u))
abbrev R (u : H n) := Weighted.cut μ (measurableSet_B C n (t,u))

theorem label_decompose (x : L) : ∑ u, F C n t u x = x := by
  apply Lp.ext
  have he (u : H n) : ⇑(F C n t u x) =ᵐ[μ] (E C n (t,u)).indicator (⇑x) :=
    Weighted.cut_ae _ _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun u => F C n t u x),
    ae_all_iff.mpr he] with ω hsum hall
  rw [hsum, Finset.sum_apply]
  simp [hall, Set.indicator, E]
  rw [Finset.sum_eq_single ((C n).π t (ω n))]
  · simp
  · intro j _ hj
    exact if_neg hj.symm
  · simp

theorem cut_pair {s : Set Ω} (hs : MeasurableSet s) (x : L) :
    ‖Weighted.cut μ hs x‖ ^ 2 = ⟪Weighted.cut μ hs x, x⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Weighted.cut_ae hs x] with ω h
  by_cases hω : ω ∈ s <;> simp [h, hω]

theorem label_norm (x : L) : ∑ u, ‖F C n t u x‖ ^ 2 = ‖x‖^2 := by
  unfold F
  simp_rw [cut_pair]
  rw [← sum_inner, label_decompose C n t x, real_inner_self_eq_norm_sq]

theorem factor_mask (u : H n) (x : L) : R C n t u x = F C n t u (M C n t x) := by
  apply Lp.ext
  filter_upwards [Weighted.cut_ae (measurableSet_B C n (t,u)) x,
    Weighted.cut_ae (measurableSet_E C n (t,u)) (M C n t x),
    Weighted.cut_ae (measurableSet_sign C n t (-1)) x] with ω h₁ h₂ h₃
  rw [h₁, h₂]
  by_cases hω : ω ∈ E C n (t,u)
  · rw [Set.indicator_of_mem hω]
    exact (by simpa [B, Set.indicator, hω] using h₃.symm)
  · simp [B, Set.indicator, hω]

theorem current (x : L) :
    ∃ e : H n → ℝ, (∀ u, 0 ≤ e u) ∧
      (∑ u, e u ^ 2) ≤ (64 / (d (n+1) : ℝ))^2 * ‖x‖^2 ∧
      ∀ u, ‖R C n t u (operator C n x)‖ ≤ ‖R C n t u x‖ + e u := by
  refine ⟨fun u => ‖F C n t u (err C n t x)‖, fun _ => norm_nonneg _, ?_, ?_⟩
  · rw [label_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (err_le C n t x) _
  intro u
  have he : R C n t u (operator C n x) =
      operator C n (R C n t u x) + F C n t u (err C n t x) := by
    rw [factor_mask, factor_mask, err, map_sub]
    have hc : F C n t u (operator C n (M C n t x)) =
        operator C n (F C n t u (M C n t x)) :=
      row_cut C {p : Prefix n | (C n).π t (last p) = u}
        (measurableSet_E C n (t,u)) (fun _ => Iff.rfl) _
    rw [hc, add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_left (contract C n _) _)

end BL.A1.Fourier
