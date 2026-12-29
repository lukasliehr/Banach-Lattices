import Lean_Code.RK.Project
import Lean_Code.RK.Arrays

/-! # Increments supported on one vertex's immediate children -/

open Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace BL.RK

open Y
variable {C : Type} {t s : Vertex C} {a b : Path} {x y : Y C}

def OnRows (t : Vertex C) (x : Y C) : Prop := ∀ p ∉ rows t Set.univ, x p = 0

theorem OnRows.tail (h : OnRows t x) (N : ℕ) : OnRows t (Y.tail t N x) := by
  intro p hp
  have hn : p ∉ rows t (Set.Iio N) := by
    rintro ⟨n,_,i,rfl⟩
    exact hp (child_rows.mpr ⟨rfl,mem_univ _⟩)
  rw [Y.tail,Y.sub_apply,Y.cut,mask_of_notMem hn,h p hp,sub_zero]

theorem OnRows.root (h : OnRows t x) (c : C) : x (c,[]) = 0 := h _ (root_off_rows c t Set.univ)

theorem OnRows.off (h : OnRows t x) (hs : s ≠ t) (n) (i : K n) : x (child s n i) = 0 :=
  h _ (by simp [hs])

theorem OnRows.off_row (h : OnRows t x) (hs : s ≠ t) (n) : rowSum x s n = 0 := by
  simp [rowSum,h.off hs]

theorem OnRows.norm (h : OnRows t x) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ n, rowSum x t n ≤ c) :
    ‖x‖ ≤ c := by
  apply Y.norm_le
  apply bound_of_row hc
  · intro j; simpa [h.root] using hc
  intro s n
  by_cases hs : s = t
  · exact hs ▸ hb n
  · rw [h.off_row hs]; exact hc

theorem OnRows.tail_norm (h : OnRows t x) (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ n ≥ N, rowSum x t n ≤ c) : ‖Y.tail t N x‖ ≤ c := by
  refine (h.tail N).norm hc (fun n => ?_)
  by_cases hn : N ≤ n
  · simpa only [rowSum,tail_child,if_pos hn] using hb n hn
  · simpa [rowSum,tail_child,hn] using hc

theorem OnRows.raw (h : OnRows t x) (ht : Tendsto (rowSum x t) atTop (𝓝 0)) :
    x ∈ Y.raw C := by
  rw [← SetLike.mem_coe,← Y.raw_closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨cut t N x,cut_raw t N x,?_⟩
  rw [dist_eq_norm]
  exact (h.tail_norm N (half_pos he).le (fun n hn => (hN n hn).le)).trans_lt (half_lt_self he)

theorem OnRows.smaller (h : OnRows t x) (hy : |y| ≤ |x|) : OnRows t y := by
  intro p hp
  have he := Y.le_def.mp hy p
  simpa [h p hp] using he

structure Strip (t : Vertex C) (a : Path) (x : Y C) : Prop where
  pos : 0 ≤ x
  on : OnRows t x
  le : ∀ n i, x (child t n i) ≤ w a n i

namespace Strip

theorem abs_le (h : Strip t a x) (n) (i : K n) : |x (child t n i)| ≤ w a n i := by
  rw [abs_of_nonneg (Y.nonneg.mp h.pos _)]
  exact h.le _ _

theorem norm (h : Strip t a x) : ‖x‖ ≤ 1 :=
  h.on.norm zero_le_one fun n => (sum_le_sum (fun i _ => h.abs_le n i)).trans (mass_le a n)

theorem tail (h : Strip t a x) (N : ℕ) : Strip t a (Y.tail t N x) :=
  ⟨Y.tail_pos _ _ h.pos,h.on.tail _,fun n i =>
    (Y.le_def.mp (Y.tail_le t N h.pos) _).trans (h.le n i)⟩

theorem tight (h : Strip t a x) : Tight x := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (w_null a ε he)
  refine ⟨insert t (rows t (Set.Iio N)),(finite_rows t (Set.finite_Iio _)).insert _,
    fun p hp => ⟨?_,fun n => ?_⟩⟩
  · by_cases hm : p ∈ rows t Set.univ
    · obtain ⟨n,_,i,rfl⟩ := hm
      have hn : N ≤ n := le_of_not_gt fun h' => hp (.inr (child_rows.mpr ⟨rfl,h'⟩))
      exact (h.abs_le _ _).trans_lt (hN n hn i)
    · simpa [h.on p hm] using he
  · rw [h.on.off_row (show p ≠ t from fun e => hp (.inl e))]
    exact he

theorem apart_of_bound (h : Strip t a x) (hab : a ≠ b)
    (hy : ∀ n i, |y (child t n i)| ≤ w b n i) : Apart x y := by
  have hm : 0 ≤ |x| ⊓ |y| := le_inf (abs_nonneg _) (abs_nonneg _)
  have ho : OnRows t (|x| ⊓ |y|) := h.on.smaller (by rw [abs_of_nonneg hm]; exact inf_le_left)
  apply ho.raw
  apply squeeze_zero (fun n => rowSum_nn ..) _ (overlap hab)
  intro n
  apply Finset.sum_le_sum
  intro i _
  rw [abs_of_nonneg (Y.nonneg.mp hm _),Y.inf_apply,Y.abs_apply,Y.abs_apply]
  exact min_le_min (h.abs_le _ _) (hy _ _)

theorem singular (h : Strip t a x) (ha : a ≠ rootPath) : Apart x (base C) := by
  apply h.apart_of_bound ha
  intro n i
  rw [base_child,abs_of_pos (scale_pos _),w_root,scale]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

theorem apart (h : Strip t a x) (hy : Strip s b y) (hab : a ≠ b) : Apart x y := by
  apply h.apart_of_bound hab
  intro n i
  by_cases hs : t = s
  · subst s; exact hy.abs_le _ _
  · rw [hy.on.off hs,abs_zero]
    exact w_nonneg _ _ _

theorem tail_small (h : Strip t a x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p, |Y.tail t N x p| ≤ ε := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (w_null a ε he)
  filter_upwards [eventually_ge_atTop k] with N hN
  intro p
  by_cases hp : p ∈ rows t Set.univ
  · obtain ⟨n,_,i,rfl⟩ := hp
    rw [tail_child]
    split
    · next hn => exact (h.abs_le _ _).trans (hk n (hN.trans hn) i).le
    · simpa using he.le
  · simpa [(h.on.tail N) p hp] using he.le

theorem lift_error (h : Strip t a x) :
    Tendsto (fun n => lift (Y.tail t n x) - Y.tail t n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.tail_small he] with N hN
  rw [dist_zero_right,← lift_shift]
  have hs : ‖shift (Y.tail t N x)‖ ≤ 1/4 * ε := by
    apply Y.norm_le
    exact bound_of_row (by positivity) (fun _ => by simp; positivity) (fun p n => by
      rw [shift_row]; exact mul_le_mul_of_nonneg_left (hN p) (by norm_num))
  exact (lift_norm _).trans_lt (by linarith)

theorem initial (t : Vertex C) : Strip t rootPath (shift (atom t)) := by
  refine ⟨shift_pos (atom_nonneg _),shift_atom_support t,fun n i => ?_⟩
  simp only [shift_child,atom_apply,if_true,mul_one,w_root,scale]
  exact mul_le_of_le_one_left (by positivity) (by norm_num)

end Strip
end BL.RK
