import Lean_Code.CM.Base.Envelope

/-! Operators realizing arbitrary K-dominated pairs. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base
namespace Coeff
variable (d : Coeff)

def j : Forward := ⟨fun n => max n (d.i n), fun _ => le_max_left ..⟩
def late (n l : ℕ) := if n ≤ d.i n then d.c n l else 0

theorem late_le (n l : ℕ) : |d.late n l| ≤ 8 := by
  unfold late
  split
  · exact d.small _ _
  · norm_num

def array (x : Row 0) (n l : ℕ) := d.c n l * Row.fst x (d.i n)

def later (x : Row 0) (h : Sel) (n : ℕ) := d.late n (h n) * Row.fst x (d.j.val n)
theorem earlier_limit (x : Row 0) (h : Sel) :
    Tendsto (fun n => d.array x n (h n) - d.later x h n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => 8 * (weight n / weight (n+1)) * ‖x‖) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (ratio_weight.const_mul 8).mul_const ‖x‖
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  rw [Real.dist_eq, sub_zero]
  by_cases hlate : n ≤ d.i n
  · simpa only [array,later,late,if_pos hlate,j,max_eq_right hlate,sub_self,abs_zero] using hε
  rcases n with _|n
  · omega
  have hi : d.i (n+1) ≤ n := by omega
  have hc : |d.c (n+1) (h (n+1))| ≤ 8 * (weight n / weight (n+1)) := by
    rw [← mul_div_assoc,le_div_iff₀' (weight_pos (n+1))]
    exact (d.weighted _ _).trans (mul_le_mul_of_nonneg_left (weight_mono hi) (by norm_num))
  simp only [array,later,late,if_neg hlate,zero_mul,sub_zero,abs_mul]
  exact (mul_le_mul hc (Row.fst_le _ _) (abs_nonneg _)
    ((abs_nonneg _).trans hc)).trans_lt (hN n (by omega))

def mult (h : Sel) (q : Orbit) : Pt → ℝ :=
  Extend.extend (point q) (fun n => d.late n (h n))

def scalars (x : Row 0) (h : Sel) (q : Orbit) (u : Pt) :=
  wt (rowOf h) q * (d.mult h q u * Row.aux x (imageIdx d.j q) (pullPt d.j u))

theorem scalars_trace (x : Row 0) (h : Sel) (q : Orbit) :
    Trace (point q) (fun n => wt (rowOf h) q * d.array x n (h n)) (d.scalars x h q) := by
  have hr := Row.trace_one x (imageIdx d.j q)
  rw [point_imageIdx] at hr
  have hm : Trace (point q) (fun n => d.late n (h n)) (d.mult h q) :=
    Extend.trace _ ⟨8,by norm_num,fun _ => d.late_le _ _⟩
  have he := (Trace.null (point q) (d.earlier_limit x h)).add (hm.mul hr.pull)
  refine (he.scale (wt (rowOf h) q)).congr ?_ ?_
  · intro n
    simp [later]
  · intro u
    simp [scalars]

theorem scalars_bound (x : Row 0) (h : Sel) (q u) : |d.scalars x h q u| ≤ 8 * ‖x‖ := by
  rw [scalars,abs_mul,abs_of_nonneg (wt_nn _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (wt_le _ _)).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Extend.bound _ (by norm_num : (0:ℝ) ≤ 8) (fun n => d.late_le n (h n)) _)
    (Row.aux_le _ _ _) (abs_nonneg _) (by norm_num)

def send : Row 0 →L[ℝ] Y :=
  El.op space 8 (by norm_num) (fun x => pair (d.array x) (d.scalars x))
    (by rintro x y (⟨n,l⟩|⟨h,q,u⟩) <;> simp [pair,array,scalars,mul_add])
    (by rintro c x (⟨n,l⟩|⟨h,q,u⟩) <;> simp [pair,array,scalars,mul_left_comm _ c])
    (fun x p => d.scalars_trace x p.1 p.2)
    (by
      rintro x (⟨n,l⟩|⟨h,q,u⟩)
      · rw [pair,array,abs_mul]
        exact mul_le_mul (d.small _ _) (Row.fst_le _ _) (abs_nonneg _) (by norm_num)
      · exact d.scalars_bound _ _ _ _)

def V : Y →L[ℝ] Y := d.send.comp (read d.g)

theorem V_sc (x : Y) (n l : ℕ) : sc (d.V x) n l = d.c n l * sc x (d.i n) (d.g (d.i n)) := rfl

theorem V_scalar {x : Y} (hx : Scalar x) : Scalar (d.V x) := by
  intro h q u
  change d.scalars (read d.g x) h q u = 0
  simp [scalars,hx _ _ _]

def smallArray (x : X) (p : Ω) :=
  weight p.1 * (d.c p.1 p.2 * (El.val x (d.i p.1,d.g (d.i p.1)) / weight (d.i p.1)))

theorem smallBound (x : X) (p : Ω) : |d.smallArray x p| ≤ 8 * ‖x‖ := by
  rcases p with ⟨n,l⟩
  simp only [smallArray,abs_mul,abs_div,abs_of_pos (weight_pos _)]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (d.weighted n l)
    (div_nonneg (abs_nonneg _) (weight_pos _).le)).trans ?_
  rw [mul_assoc,mul_div_cancel₀ _ (weight_pos _).ne']
  exact mul_le_mul_of_nonneg_left (El.le _ _) (by norm_num)

def U : X →L[ℝ] X :=
  El.op _ 8 (by norm_num) d.smallArray
    (by intro x y p; simp [smallArray,add_div,mul_add])
    (by intro c x p; simp [smallArray,mul_div_assoc,mul_left_comm _ c])
    (fun _ => trivial) d.smallBound

theorem comm (x : X) : d.V (inc x) = inc (d.U x) := by
  apply ext
  · intro n l
    rw [V_sc,inc_sc,inc_sc]
    change _ = weight n * _ / weight n
    rw [mul_div_cancel_left₀ _ (weight_pos _).ne']
  · exact fun g q t => d.V_scalar (x := inc x) (fun _ _ _ => rfl) g q t

end Coeff

theorem calderon (x y : Y) (h : ∀ t : ℝ, 0 < t → K inc t y ≤ K inc t x) :
    ∃ U V, Sends inc x y U V := by
  by_cases hx : x ∈ closure (range inc)
  · have hy := scalar_of_closure (closure_of_dom inc hx h)
    have hs := scalar_of_closure hx
    obtain ⟨d,hd⟩ := coefficients hs h
    exact ⟨d.U,d.V,d.comm,ext hd (fun g q t => (d.V_scalar hs g q t).trans (hy g q t).symm)⟩
  · exact sends_of_notMem inc hx y

end BL.CM.Base
