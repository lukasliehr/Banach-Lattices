import Lean_Code.AM.Statements
import Lean_Code.AM.Tails
import Lean_Code.AM.Blocks.Trace

/-! # The norm-product lower bound for all AM-space factorizations -/

open Filter Topology
noncomputable section
namespace BL.Q1
open BL.Q5 (Branch)

variable {N : ℕ} (P : Patterns N)

def target (N : ℕ) (s : Fin 3) : ℝ := if s = 1 then β N * (1 / Real.sqrt 2) else 0

theorem on_frame {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    (T : X P →L[ℝ] Y) (n : ℕ) (s : Fin 3) :
    median (T ((β N * u s 0) • unit P n none)) (T ((β N * u s 1) • unit P n none)) =
      T (target N s • unit P n none) := by
  fin_cases s <;> simp [target, u]

theorem scalar_lower (hN : 0 < N) (t : Plane) (C : ℝ)
    (ht : ∀ s, |target N s - β N * (t ⬝ᵥ u s)| ≤ 4 * (C / N)) :
    Real.sqrt N / (4 * Real.sqrt 2 * (1 + Real.sqrt 2)) ≤ C := by
  have h₀ := (abs_le.mp (ht 0)).1
  have h₁ := (abs_le.mp (ht 1)).2
  have h₂ := (abs_le.mp (ht 2)).1
  simp [target, u, dotProduct, Fin.sum_univ_two] at h₀ h₁ h₂
  have hr : 0 < Real.sqrt 2 := by positivity
  have H : β N ≤ 4 * (C / N) * (Real.sqrt 2 + 2) := by
    have hc := (mul_le_mul_of_nonneg_right h₁ hr.le)
    simp only [add_mul, mul_add, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at hc
    linarith
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : β N * (N : ℝ) = Real.sqrt N := by
    rw [β, inv_mul_eq_div, div_eq_iff (by positivity), ← sq, Real.sq_sqrt hN'.le]
  have h := mul_le_mul_of_nonneg_right H hN'.le
  rw [hs, mul_right_comm, mul_assoc (4:ℝ), div_mul_cancel₀ _ hN'.ne'] at h
  rw [div_le_iff₀ (by positivity)]
  linear_combination h - 4 * C * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem read_bound (ξ : Branch) (z : X P) (C : ℝ)
    (h : ∀ n ∈ P.B ξ, |target N (P.s ξ n) - z.val n none| ≤ 4 * (C / N)) :
    ∃ t : Plane, ∀ s, |target N s - β N * (t ⬝ᵥ u s)| ≤ 4 * (C / N) := by
  obtain ⟨t,ht⟩ := trace P z ξ
  refine ⟨t, fun s => le_of_forall_pos_le_add ?_⟩
  intro ε hε
  obtain ⟨n, ⟨hn,hs⟩, hbad⟩ := ((P.recur ξ s).sdiff (ht ε hε)).nonempty
  have hc : ‖z.val n - A (P.s ξ n) (P.k ξ n) t‖ < ε :=
    lt_of_not_ge (fun hu => hbad ⟨hn,hu⟩)
  have he := (norm_le_pi_norm _ none).trans hc.le
  rw [Pi.sub_apply, A_none, Real.norm_eq_abs] at he
  rw [← hs]
  exact (abs_sub_le _ (z.val n none) _).trans (add_le_add (h n hn) he)



variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

theorem lower_explicit (hN : 0 < N) (hP : Assigned P)
    (hY : IsAMSpace Y) (T : X P →L[ℝ] Y) (R : Y →L[ℝ] X P)
    (hid : ∀ x, R (T x) = x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : ∀ x, ‖T x‖ ≤ a * ‖x‖) (hR : ∀ y, ‖R y‖ ≤ b * ‖y‖) :
    Real.sqrt N / (4 * Real.sqrt 2 * (1 + Real.sqrt 2)) ≤ a * b := by
  let f (n : ℕ) : Y →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj none).comp ((eval P n).comp R)
  have he (n : ℕ) (y : Y) : f n y = (R y).val n none := rfl
  have hf (n : ℕ) (y : Y) : |f n y| ≤ b * ‖y‖ :=
    (entry_le_norm P (R y) n none).trans (hR y)
  have hC : 0 < a * b := by
    let x := unit P 0 none
    have hu := (hR (T x)).trans (mul_le_mul_of_nonneg_left (hT x) hb)
    rw [hid, show ‖x‖ = 1 from norm_unit _ _ _, mul_one, mul_comm b] at hu
    exact zero_lt_one.trans_le hu
  choose p _ hm hvar using fun n => variation (E := X P) hY T (f n) a b ha hb hT (hf n)
  obtain ⟨ξ, hξ⟩ := localError P hP p _ hC hvar
  let x (i : Fin 2) := pattern P ξ (Pi.single i 1)
  let z := R (median (T (x 0)) (T (x 1)))
  have hz (n : ℕ) (hn : n ∈ P.B ξ) :
      |target N (P.s ξ n) - z.val n none| ≤ 4 * (a * b / N) := by
    let w (i : Fin 2) := (β N * u (P.s ξ n) i) • unit P n none
    let y := median (T (x 0)) (T (x 1)) - median (T (w 0)) (T (w 1))
    have hu : |y| ≤ |T (x 0 - w 0)| + |T (x 1 - w 1)| := by
      rw [map_sub T, map_sub T]
      exact odd _ _ _ _
    have hy : f n y = z.val n none - target N (P.s ξ n) := by
      have ha' : median (T (w 0)) (T (w 1)) = T (target N (P.s ξ n) • unit P n none) :=
        on_frame P T n _
      unfold y
      rw [map_sub, ha', he, he, hid]
      change _ - (target N (P.s ξ n)) * (unit P n none).val n none = _
      rw [unit_apply, if_pos rfl, Pi.single_eq_same, mul_one]
    rw [abs_sub_comm, ← hy]
    exact (hm n _ _ _ hu).trans ((add_le_add (hξ n hn 0) (hξ n hn 1)).trans_eq (by ring))
  obtain ⟨t, ht⟩ := read_bound P ξ z (a*b) hz
  exact scalar_lower hN t _ ht

theorem lower.{w} (hN : 0 < N) (hP : Assigned P) : CostLower.{w} (X P) N := by
  intro Z _ _ _ _ _ _ _ hZ T R hid
  exact lower_explicit P hN hP hZ T R hid T.opNorm_nonneg R.opNorm_nonneg T.le_opNorm R.le_opNorm

end BL.Q1

