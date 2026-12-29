import Lean_Code.RK.Off

/-! # The diagonal matrix and the coefficient on two selected rows -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y

namespace Mat

variable (M : Mat Src Tgt)

def diagOp : Y Src →L[ℝ] Y Tgt := M.op - M.off.op

theorem diag_normal : Normal M.diagOp := Y.Normal.sub M.normal M.off.normal

theorem diag_single (p : Vertex Src) : M.diagOp (atom p) = M.diag p • atom (pi p) :=
  M.diag_atom p

theorem diag_at {x : Y Src} (p : Vertex Src)
    (h : ∀ t, pi t = pi p → t ≠ p → x t = 0) :
    M.diagOp x (pi p) = M.diag p * x p := by
  apply HasSum.unique (Y.Normal.series M.diag_normal x (pi p))
  have he (t : Vertex Src) :
      x t * M.diagOp (atom t) (pi p) = if t = p then M.diag p * x p else 0 := by
    rw [M.diag_single,Y.smul_apply,atom_apply]
    by_cases ht : t = p
    · simp [ht,mul_comm]
    by_cases hh : pi t = pi p
    · simp [ht,h t hh ht]
    · simp [ht,Ne.symm hh]
  simp only [he]
  exact hasSum_ite_eq _ _

theorem diag_zero {x : Y Src} (q : Vertex Tgt) (h : ∀ t, pi t = q → x t = 0) :
    M.diagOp x q = 0 := by
  apply HasSum.unique (Y.Normal.series M.diag_normal x q)
  have he (t : Vertex Src) : x t * M.diagOp (atom t) q = 0 := by
    rw [M.diag_single,Y.smul_apply,atom_apply]
    by_cases hh : pi t = q
    · simp [h t hh]
    · simp [Ne.symm hh]
  simpa only [he] using (hasSum_zero (β := Vertex Src) (α := ℝ))

theorem diag_child {t : Vertex Src} {x : Y Src} (h : OnRows t x)
    (n : ℕ) (i : K n) : M.diagOp x (child (pi t) n i) = M.diag (child t n i) * x (child t n i) := by
  apply M.diag_at (child t n i)
  intro p hp hne
  apply h
  rintro ⟨m,_,j,rfl⟩
  rw [pi_child,pi_child] at hp
  have hh := child_inj hp
  obtain rfl := hh.2.1
  obtain rfl := eq_of_heq hh.2.2
  exact hne rfl

theorem diag_rows {t : Vertex Src} {x : Y Src} (h : OnRows t x) :
    OnRows (pi t) (M.diagOp x) := by
  intro q hq
  apply M.diag_zero
  intro p hp
  apply h
  rintro ⟨n,_,i,rfl⟩
  exact hq (hp ▸ (show pi (child t n i) ∈ rows (pi t) Set.univ from
    child_rows.mpr ⟨rfl,mem_univ _⟩))

end Mat

def mismatch (y v : Y Tgt) (r : ℝ) : Y Tgt := |y - r • v| ⊓ v

theorem mismatch_bound (x y v : Y Tgt) (r : ℝ) (t : Vertex Tgt) (n : ℕ) :
    rowSum (mismatch y v r) t n ≤
      rowSum (mismatch (delta x) v r) t n + ‖y - x‖ + 1/4 * |x t| := by
  have h₁ (p : Vertex Tgt) :
      |mismatch y v r p| ≤ |mismatch (delta x) v r p| + |(y-x) p| + |shift x p| := by
    simp only [mismatch,Y.inf_apply,Y.abs_apply,Y.sub_apply,Y.smul_apply,delta_eq]
    have h₁ := abs_abs_sub_abs_le (y p - r * v p) (x p - shift x p - r * v p)
    have h₂ : |y p - r * v p - (x p - shift x p - r * v p)| ≤
        |y p - x p| + |shift x p| := by
      rw [show y p - r * v p - (x p - shift x p - r * v p) = (y p - x p) + shift x p by ring]
      exact abs_add_le _ _
    have h₃ := abs_le.mp (h₁.trans h₂)
    have hp := abs_nonneg (y p - x p)
    have hq := abs_nonneg (shift x p)
    have ha := abs_nonneg (y p - r * v p)
    have hb := abs_nonneg (x p - shift x p - r * v p)
    simp only [min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (v p),
      neg_le_abs (v p), abs_nonneg (v p),abs_abs (x p - shift x p - r * v p)]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl ((y-x).row_le t n))
    (shift_row x t n).le)
  simp only [rowSum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => h₁ _

namespace System

variable {S : System} {T : S.E.X →L[ℝ] S.F.X} {M : Mat Src Tgt}

theorem approx (h : S.E.Acts S.F T M) (i : Rank) (l : Batch Src)
    (hm : ∀ r ∈ l, r ∈ (S.req i).src) :
    Tendsto (fun n => M.diagOp (l.part (S.lab i) n) - M.op (l.actual (S.lab i) n)) atTop (𝓝 0) := by
  induction l with
  | nil => simp only [Batch.actual,Batch.part_nil,map_zero,sub_zero]; exact tendsto_const_nhds
  | cons r l ih =>
    have hh := ih (fun s hs => hm s (List.mem_cons_of_mem _ hs))
    have ht := offSlot h i r (hm _ (List.mem_cons_self ..))
    have hu := (M.op.continuous.tendsto 0).comp ((r.strip (S.lab i)).lift_error)
    simp only [Function.comp_def,map_zero,map_sub] at hu
    have hm' := (ht.add hu).neg.add hh
    simp only [add_zero,neg_zero] at hm'
    refine hm'.congr (fun n => ?_)
    simp only [Batch.part_cons,Batch.actual,map_add,Mat.diagOp,_root_.sub_apply,Slot.part]
    abel

theorem matched (h : S.E.Acts S.F T M) (r : Request) (s t : Vertex Tgt) {ε : ℝ} (he : 0 < ε) :
    ∃ (b : Bits) (N : ℕ) (α : ℝ),
      (∀ᶠ n in atTop, rowSum (mismatch (M.diagOp (r.src.part b N)) (r.dst.v b) α) s n < ε) ∧
       ∀ᶠ n in atTop, rowSum (mismatch (M.diagOp (r.src.part b N)) (r.dst.v b) α) t n < ε := by
  obtain ⟨i,hi,hi'⟩ := exactOccurrence h r
  let x (n) := (T (S.input i n)).val
  let y (n) := M.diagOp (r.src.part (S.lab i) n)
  have he₁ : Tendsto (fun n => ‖y n - x n‖) atTop (𝓝 0) := by
    have hh := approx h i r.src (by rw [hi]; exact fun _ => id)
    simpa only [x,y,hi',norm_zero] using hh.norm
  have he₂ (u : Vertex Tgt) : Tendsto (fun n => 1/4 * |x n u|) atTop (𝓝 0) := by
    have hh := M.normal (l := atTop) (r.src.actual (S.lab i)) 0 (r.src.actual (S.lab i) 0)
      (r.src.actual_le _) (r.src.actual_pw _) u
    simpa only [x,hi',map_zero,Y.zero_apply,abs_zero,mul_zero] using hh.abs.const_mul (1/4:ℝ)
  have hev (u : Vertex Tgt) : ∀ᶠ N in atTop, ‖y N - x N‖ + 1/4 * |x N u| < ε := by
    have hh := he₁.add (he₂ u)
    rw [add_zero] at hh
    exact hh.eventually (gt_mem_nhds he)
  obtain ⟨N,hs,ht⟩ := ((hev s).and (hev t)).exists
  let α := read (S.F.v i) (x N)
  have hraw : mismatch (delta (x N)) (S.F.v i) α ∈ raw Tgt := by
    have hh := S.F.read_error i (T (S.input i N)).property
    rw [Apart,abs_of_nonneg (S.F.nonneg i)] at hh
    exact hh
  have hsmall (u : Vertex Tgt) (hm : ‖y N - x N‖ + 1/4 * |x N u| < ε) :
      ∀ᶠ n in atTop, rowSum (mismatch (y N) (S.F.v i) α) u n < ε := by
    have hh := (raw_row_null hraw u).eventually (gt_mem_nhds (sub_pos.mpr hm))
    filter_upwards [hh] with n hn
    exact (mismatch_bound (x N) (y N) (S.F.v i) α u n).trans_lt (by linarith)
  have heq : S.F.v i = r.dst.v (S.lab i) := by change (S.req i).dst.v _ = _; rw [hi]
  refine ⟨S.lab i,N,α,?_⟩
  rw [← heq]
  exact ⟨hsmall s hs,hsmall t ht⟩

end System
end BL.RK
