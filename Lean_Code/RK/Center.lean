import Lean_Code.RK.Lanes

/-! # The common diagonal values are lower bounds at every vertex -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section

namespace BL.RK

open Y

def deviation (M : Mat Src Tgt) (c : Src → ℝ) (t : Vertex Src) (a : Path) (n : ℕ) :=
  ∑ i : K n, w a n i * |M.diag (child t n i) - c t.1|

def Centers (M : Mat Src Tgt) (c : Src → ℝ) :=
  ∀ t a, Tendsto (deviation M c t a) atTop (𝓝 0)

namespace Mat

variable (M : Mat Src Tgt)

theorem diag_lower {x : Y Src} (hx : 0 ≤ x) (t : Vertex Src) :
    M.diag t * x t ≤ M.op x (pi t) := by
  have he : x t • atom t ≤ x := by
    rw [Y.le_def]
    intro p
    rw [Y.smul_apply,atom_apply]
    split
    · next h => subst p; simp
    · rw [mul_zero]; exact Y.nonneg.mp hx p
  have ht := Y.le_def.mp (M.mono he) (pi t)
  rw [map_smul,Y.smul_apply,mul_comm] at ht
  exact ht

end Mat

private theorem clipped_lower (a d x y l : ℝ) (hl : 0 < l) (h : d * l ≤ y) :
    l * min (a-x) 1 ≤ |min |y - l*x| l| + l * |d-a| := by
  refine le_trans ?_ (add_le_add (le_abs_self _) le_rfl)
  rcases le_total |y-l*x| l with h₁ | h₁
  · rw [min_eq_left h₁]
    have he := mul_le_mul_of_nonneg_left (neg_le_abs (d-a)) hl.le
    have hu := mul_le_mul_of_nonneg_left (min_le_left (a-x) 1) hl.le
    linarith [le_abs_self (y-l*x)]
  · rw [min_eq_right h₁]
    exact (mul_le_of_le_one_right hl.le (min_le_right _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg hl.le (abs_nonneg _)))

theorem good_bound {M : Mat Src Tgt} {c : Src → ℝ} (hc : Centers M c)
    (t : Vertex Src) {x : Y Tgt} (hx : Good x)
    (hd : ∀ᶠ n in atTop, ∀ i, M.diag (child t n i) * scale n ≤ x (child (pi t) n i)) :
    c t.1 ≤ x (pi t) := by
  have ht := (raw_row_null hx (pi t)).add ((hc t rootPath).const_mul (1/4:ℝ))
  rw [mul_zero,add_zero] at ht
  have hu : 1/4 * min (c t.1 - x (pi t)) 1 ≤ (0:ℝ) := by
    apply ge_of_tendsto ht
    filter_upwards [hd] with n hn
    have he : (∑ _ : K n, scale n * min (c t.1 - x (pi t)) 1) =
        1/4 * min (c t.1 - x (pi t)) 1 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,scale_row]
    rw [← he]
    simp only [rowSum,deviation,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Y.inf_apply,Y.abs_apply,Y.abs_apply,base_child,abs_of_pos (scale_pos _),delta_child,
      w_root,← mul_assoc,one_div]
    exact clipped_lower _ _ _ _ _ (scale_pos _) (hn i)
  by_contra! h
  have hh : 0 < min (c t.1 - x (pi t)) 1 := lt_min (sub_pos.mpr h) zero_lt_one
  linarith

namespace System

variable {S : System} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}
variable {c : Src → ℝ}

theorem lower_centers (h : S.E.Acts S.F T M) (hc : Centers M c) (t : Vertex Src) :
    c t.1 ≤ M.diag t := by
  apply ge_of_tendsto (Family.shell_normal M.op M.normal t (pi t))
  refine Eventually.of_forall fun N => ?_
  have hg : Good (M.op (shell t N)) := by
    let x : S.E.X := ⟨shell t N,S.E.U_space (shell_U _ _)⟩
    change Good (M.op x.val)
    rw [h.agree x (shell_U _ _)]
    exact S.F.good (T _).property
  apply good_bound hc t hg
  filter_upwards [eventually_ge_atTop N] with n hn
  intro i
  have hh := M.diag_lower (shell_pos t N) (child t n i)
  rwa [shell_child,if_pos hn,pi_child] at hh

end System
end BL.RK
