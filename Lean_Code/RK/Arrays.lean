import Lean_Code.RK.Arrays.Paths

/-! # The row averages and the asymptotic separation of different paths -/
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace BL.RK

def w (a : Path) (n : ℕ) (i : K n) : ℝ :=
  if i ∈ support a n then ((support a n).card : ℝ)⁻¹ else 0

theorem w_nonneg (a : Path) (n) (i : K n) : 0 ≤ w a n i := by
  unfold w
  split <;> positivity

theorem w_root (n) (i : K n) : w rootPath n i = (P (n+1) : ℝ)⁻¹ := by
  simp [w, rootPath,support,K]

theorem weighted (a : Path) (n : ℕ) (f : K n → ℝ) :
    (∑ i, w a n i * f i) = (∑ i ∈ support a n, f i) / (support a n).card := by
  simp [w,ite_mul,← mul_sum,div_eq_inv_mul]

theorem mass_cases (a : Path) (n : ℕ) : (∑ i,w a n i) = 0 ∨ (∑ i,w a n i) = 1 := by
  have hh := weighted a n (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hh
  by_cases h : (support a n).card = 0
  · left; simp [hh,h]
  · right; exact hh.trans (div_self (by exact_mod_cast h))

theorem mass_le (a : Path) (n : ℕ) : ∑ i,w a n i ≤ 1 := by
  rcases mass_cases a n with h|h <;> simp [h]

theorem spawn_zero (a : Path) (S : Set ℕ) (c : Scores) (b : Bits) (n : ℕ)
    (hn : n ∉ S) (i : K n) : w (spawn a S c b) n i = 0 := by
  simp [w,spawn,support,shrink,hn]

theorem score (a) (S) (c : Scores) (b) (n) (hs : n ∈ S) (hn : level a ≤ n) :
    ∑ i, w a n i * c n i ≤ ∑ i, w (spawn a S c b) n i * c n i := by
  rw [weighted,weighted]
  unfold spawn
  by_cases h : support a n = ∅
  · have hh := support_sub (S,c,b) a n
    rw [h] at hh
    simp [h, subset_empty.mp hh]
  · rw [support,shrink,dif_pos ⟨hs,hn,support_parent h hn⟩]
    exact Selector.average ..

theorem P_lim (d : ℕ) : Tendsto (fun n : ℕ => (P (n+1-d) : ℝ)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
    (P_strict.tendsto_atTop.comp (show Tendsto (fun n : ℕ => n+1-d) atTop atTop from ?_)))
  exact tendsto_atTop.2 fun k => (eventually_ge_atTop (k+d)).mono fun n hn => by omega

theorem w_le (a : Path) (n) (i : K n) : w a n i ≤ (P (n+1-level a) : ℝ)⁻¹ := by
  unfold w
  split
  · next hi => rw [support_size _ _ (nonempty_iff_ne_empty.mp ⟨_,hi⟩)]
  · positivity

theorem w_null (a : Path) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ i, w a n i < ε :=
  ((P_lim (level a)).eventually (gt_mem_nhds he)).mono fun n hn i => (w_le a n i).trans_lt hn

theorem overlap_bound (a b : Path) (n : ℕ) :
    (∑ i, min (w a n i) (w b n i)) ≤
      ((support a n ∩ support b n).card : ℝ) * (P (n+1-level a) : ℝ)⁻¹ := by
  let s := support a n ∩ support b n
  let c := (P (n+1-level a) : ℝ)⁻¹
  have hh : (∑ i : K n, if i ∈ s then c else 0) = (s.card : ℝ)*c := by
    simp
  rw [← hh]
  refine sum_le_sum fun i _ => ?_
  split
  · exact (min_le_left ..).trans (w_le a n i)
  · next hi =>
    by_cases h : i ∈ support a n
    · have h' : i ∉ support b n := fun h' => hi (mem_inter.mpr ⟨h,h'⟩)
      exact (min_le_right ..).trans_eq (by simp [w,h'])
    · exact (min_le_left ..).trans_eq (by simp [w,h])


theorem overlap_aux {a b : Path} (h : a ≠ b) (hle : level a ≤ level b) :
    Tendsto (fun n => ∑ i, min (w a n i) (w b n i)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun i _ =>
    le_min (w_nonneg ..) (w_nonneg ..)) ?_ (P_lim (level b))
  rcases hle.eq_or_lt with he|hl
  · filter_upwards [same_level he h] with n hn
    refine (overlap_bound a b n).trans ?_
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hn)
  · filter_upwards [eventually_ge_atTop (level b)] with n hn
    refine (overlap_bound a b n).trans ?_
    have hpos : 0 < (P (n+1-level a) : ℝ) := by exact_mod_cast P_positive _
    have hpos' : 0 < (P (n+1-level b) : ℝ) := by exact_mod_cast P_positive _
    rw [← div_eq_mul_inv, ← one_div,div_le_div_iff₀ hpos hpos',one_mul]
    have hc : (support a n ∩ support b n).card ≤ P (n+1-level b) := by
      refine (card_le_card inter_subset_right).trans ?_
      by_cases hh : support b n = ∅
      · simp [hh]
      exact (support_size b n hh).le
    exact_mod_cast calc
      _ ≤ P (n+1-level b) * P (n+1-level b) := Nat.mul_le_mul_right _ hc
      _ = P (n+1-level b)^2 := (sq _).symm
      _ ≤ P (n+1-level b)^4 := Nat.pow_le_pow_right (P_positive _) (by decide)
      _ = P (n+1-level b+1) := (P_next _).symm
      _ ≤ _ := P_strict.monotone (by omega)

theorem overlap {a b : Path} (h : a ≠ b) :
    Tendsto (fun n => ∑ i, min (w a n i) (w b n i)) atTop (𝓝 0) := by
  rcases le_total (level a) (level b) with h'|h'
  · exact overlap_aux h h'
  · simpa only [min_comm] using overlap_aux h.symm h'

end BL.RK
