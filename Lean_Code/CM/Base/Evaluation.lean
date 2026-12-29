import Lean_Code.CM.Base.Space

/-! Evaluation bounds, the scalar corner and selection of one entry per level. -/
open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base

theorem scalar_of_closure {x : Y} (hx : x ∈ closure (range inc)) : Scalar x := by
  intro g q t
  apply abs_nonpos_iff.mp
  by_contra! h
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hx _ h
  rw [dist_eq_norm] at hu
  have hh := ax_le (x-inc u) g q t
  rw [ax_sub,inc_ax,sub_zero] at hh
  exact hu.not_ge hh

theorem k_eval (x : Y) (n l : ℕ) : weight n * |sc x n l| ≤ K inc (weight n) x := by
  apply le_k _ (weight_pos n)
  intro u
  have h := sc_le (x-inc u) n l
  rw [sc_sub] at h
  have hs : |sc x n l| ≤ |sc (inc u) n l| + ‖x - inc u‖ := by
    have hh := abs_sub_le (sc x n l) (sc (inc u) n l) 0
    rw [sub_zero,sub_zero] at hh
    linarith
  apply (mul_le_mul_of_nonneg_left hs (weight_pos n).le).trans
  rw [mul_add]
  exact add_le_add (inc_scaled u n l) le_rfl

theorem k_aux (x : Y) (g q u) {t : ℝ} (ht : 0 < t) :
    t * |ax x g q u| ≤ K inc t x := by
  apply le_k _ ht
  intro z
  have h := ax_le (x-inc z) g q u
  rw [ax_sub,inc_ax,sub_zero] at h
  exact (mul_le_mul_of_nonneg_left h ht.le).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem range_of_bound (x : Y) (C : ℝ) (h : ∀ t : ℝ, 0 < t → K inc t x ≤ C) :
    x ∈ range inc := by
  have hc := (k_nonneg inc zero_lt_one x).trans (h _ zero_lt_one)
  apply in_range _ hc (fun n l => (k_eval x n l).trans (h _ (weight_pos n)))
  intro g q u
  by_contra he
  have ha := abs_pos.mpr he
  have ht := div_pos (show 0 < C+1 by linarith) ha
  have hh := (k_aux x g q u ht).trans (h _ ht)
  rw [div_mul_cancel₀ _ ha.ne'] at hh
  linarith

def ones : Y :=
  El.make space (pair (fun _ _ => 1) (fun h q _ => wt (rowOf h) q))
    (by
      rintro ⟨h,q⟩
      simp only [pair,mul_one]
      exact Trace.const _ _)
    ⟨1,zero_le_one,by
      rintro (⟨n,l⟩|⟨g,q,t⟩)
      · simp [pair]
      · rw [pair,abs_of_pos (wt_pos _ _)]
        exact wt_le _ _⟩

theorem proper : ∃ y : Y, y ∉ closure (range inc) := by
  refine ⟨ones,fun h => ?_⟩
  have hh : wt (rowOf first) none = 0 := scalar_of_closure h first none (origin base)
  exact (wt_pos _ _).ne' hh

def readAux (h : Sel) (x : Y) (q : Orbit) (u : Pt) :=
  (wt (rowOf h) q)⁻¹ * ax x h q u

theorem read_bound (h : Sel) (x : Y) (i : RowIdx) :
    |Row.pair (fun n => sc x n (h n)) (readAux h x) i| ≤ ((rowOf h:ℝ)+1) * ‖x‖ := by
  rcases i with n|⟨q,u⟩
  · exact (sc_le x _ _).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
  · rw [Row.pair,readAux,abs_mul,abs_of_pos (inv_pos.mpr (wt_pos _ _))]
    exact mul_le_mul (wt_inv_le _ _) (ax_le _ _ _ _) (abs_nonneg _) (by positivity)

def read (h : Sel) : Y →L[ℝ] Row 0 :=
  El.op (rowSpec 0) ((rowOf h:ℝ)+1) (by positivity)
    (fun x => Row.pair (fun n => sc x n (h n)) (readAux h x))
    (by rintro x y (n|⟨q,u⟩) <;> simp [Row.pair,readAux,mul_add])
    (by rintro c x (n|⟨q,u⟩) <;> simp [Row.pair,readAux,sc,ax,mul_left_comm _ c])
    (by
      intro x q
      exact ((trace x h q).scale (wt (rowOf h) q)⁻¹).congr
        (fun i => by simp [Row.pair,inv_mul_cancel_left₀ (wt_pos (rowOf h) q).ne'])
        (fun u => rfl))
    (read_bound h)

@[simp] theorem read_sc (h : Sel) (x : Y) (i : ℕ) :
    Row.fst (read h x) i = sc x i (h i) := rfl
@[simp] theorem read_ax (h : Sel) (x : Y) (q u) :
    Row.aux (read h x) q u = (wt (rowOf h) q)⁻¹ * ax x h q u := rfl

theorem read_first : ‖read first‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  apply El.bound _ (by positivity)
  intro i
  have h := read_bound first x i
  rw [first_row,Nat.cast_zero,zero_add] at h
  exact h

end BL.CM.Base
