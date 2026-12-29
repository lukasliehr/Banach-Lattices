import Lean_Code.AB.Basic

/-!
# Affine coding of a dense subset of the unit interval

Each coordinate is a nonnegative integer. The affine map for a coordinate
sends the unit interval to the corresponding closed dyadic interval,
reversing orientation to ensure all infinite codes give interior points.
-/

open Filter Topology Set

noncomputable section

namespace BL.AB

abbrev Code := ℕ → ℕ
def d (n : ℕ) := (1/2 : ℝ)^n

lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

lemma d_le_one (n : ℕ) : d n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma d_succ (n : ℕ) : d (n+1) = d n / 2 := by
  unfold d
  rw [pow_succ]
  ring

lemma d_anti : Antitone d :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma d_zero : Tendsto d atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma exists_d_lt {ε : ℝ} (h : 0 < ε) : ∃ n, d n < ε :=
  (d_zero.eventually (gt_mem_nhds h)).exists

lemma dyadic_interval {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ∃ n : ℕ, d (n+1) < x ∧ x ≤ d n := by
  classical
  have hex := exists_d_lt hx
  have h := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from by
    intro he
    rw [he] at h
    exact h1.not_gt (by simpa [d] using h))
  rw [hn] at h
  exact ⟨n, h, le_of_not_gt (Nat.find_min hex (show n < Nat.find hex by omega))⟩

lemma index_unique {x : ℝ} {m n : ℕ}
    (hm : d (m+1) < x ∧ x < d m) (hn : d (n+1) < x ∧ x < d n) :
    m = n := by
  rcases lt_trichotomy m n with h|h|h
  · exact False.elim ((d_anti h).not_gt (hm.1.trans hn.2))
  · exact h
  · exact False.elim ((d_anti h).not_gt (hn.1.trans hm.2))

def shift (v : Code) : Code := fun i => v (i+1)

def contract (n : ℕ) (x : ℝ) := d n * (1 - x / 2)

def expand (n : ℕ) (x : ℝ) := 2 * (1 - x / d n)

lemma expand_contract (n : ℕ) (x : ℝ) : expand n (contract n x) = x := by
  unfold expand contract
  field_simp [(d_pos n).ne']
  ring

lemma contract_expand (n : ℕ) (x : ℝ) : contract n (expand n x) = x := by
  unfold expand contract
  field_simp [(d_pos n).ne']
  ring

lemma contract_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    contract n x ∈ Icc (d (n+1)) (d n) := by
  rw [d_succ]
  unfold contract
  constructor <;> nlinarith [d_pos n, hx.1, hx.2]

lemma contract_diff (n : ℕ) (x y : ℝ) :
    |contract n x - contract n y| ≤ |x-y| / 2 := by
  have he : contract n x - contract n y = d n * (y - x) / 2 := by unfold contract; ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
    abs_of_pos (d_pos n), abs_sub_comm y x]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (d_le_one n)) (by norm_num)

private def boxes (v : Code) : ℕ → Set ℝ
  | 0 => Icc 0 1
  | l+1 => contract (v 0) '' boxes (shift v) l

private lemma boxes_anti (l : ℕ) (v : Code) : boxes v (l+1) ⊆ boxes v l := by
  induction l generalizing v with
  | zero =>
    rintro _ ⟨x, hx, rfl⟩
    have h := contract_bound (v 0) (show x ∈ Icc (0 : ℝ) 1 from hx)
    exact ⟨(d_pos _).le.trans h.1, h.2.trans (d_le_one _)⟩
  | succ l ih => exact image_mono (ih (shift v))

private lemma boxes_compact (l : ℕ) (v : Code) : IsCompact (boxes v l) := by
  induction l generalizing v with
  | zero => exact isCompact_Icc
  | succ l ih =>
    exact (ih (shift v)).image (show Continuous (contract (v 0)) from by unfold contract; fun_prop)

private lemma boxes_nonempty (l : ℕ) (v : Code) : (boxes v l).Nonempty := by
  induction l generalizing v with
  | zero => exact ⟨0, le_rfl, zero_le_one⟩
  | succ l ih => exact (ih (shift v)).image _

private lemma boxes_diam (l : ℕ) (v : Code) {x y : ℝ}
    (hx : x ∈ boxes v l) (hy : y ∈ boxes v l) : |x-y| ≤ d l := by
  induction l generalizing x y v with
  | zero =>
    change x ∈ Icc (0 : ℝ) 1 at hx
    change y ∈ Icc (0 : ℝ) 1 at hy
    simp only [d, pow_zero, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  | succ l ih =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [d_succ]
    exact (contract_diff _ _ _).trans (div_le_div_of_nonneg_right (ih _ ha hb) (by norm_num))

private lemma boxes_point (v : Code) : ∃ x : ℝ, ∀ l, x ∈ boxes v l := by
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (boxes v)
      (fun l => boxes_anti l v) (fun l => boxes_nonempty l v) (boxes_compact 0 v)
      (fun l => (boxes_compact l v).isClosed)
  exact ⟨x, mem_iInter.mp hx⟩

def addr (v : Code) : ℝ := (boxes_point v).choose

private lemma addr_mem (v : Code) (l : ℕ) : addr v ∈ boxes v l :=
  (boxes_point v).choose_spec l

lemma addr_rec (v : Code) : addr v = contract (v 0) (addr (shift v)) := by
  by_contra he
  obtain ⟨l, hl⟩ := exists_d_lt (abs_pos.mpr (sub_ne_zero.mpr he))
  have hm : contract (v 0) (addr (shift v)) ∈ boxes v (l+1) :=
    mem_image_of_mem _ (addr_mem _ _)
  exact hl.not_ge (boxes_diam _ v (addr_mem v l) (boxes_anti l v hm))

lemma addr_pos (v : Code) : 0 < addr v := by
  rw [addr_rec]
  exact (d_pos _).trans_le (contract_bound (v 0) (addr_mem (shift v) 0)).1

lemma addr_lt (v : Code) : addr v < 1 := by
  rw [addr_rec]
  unfold contract
  exact (mul_lt_of_lt_one_right (d_pos _) (sub_lt_self _ (half_pos (addr_pos _)))).trans_le
    (d_le_one _)

lemma addr_interval (v : Code) : d (v 0+1) < addr v ∧ addr v < d (v 0) := by
  rw [addr_rec v, d_succ]
  unfold contract
  constructor <;> nlinarith [d_pos (v 0), addr_lt (shift v), addr_pos (shift v)]

theorem addr_prefix (l : ℕ) {v w : Code} (h : ∀ i < l, v i = w i) :
    |addr v - addr w| ≤ d l := by
  induction l generalizing v w with
  | zero => exact boxes_diam 0 v (addr_mem v 0) (show addr w ∈ Icc (0 : ℝ) 1 from addr_mem w 0)
  | succ l ih =>
    rw [addr_rec v, addr_rec w, h 0 (Nat.zero_lt_succ _), d_succ]
    exact (contract_diff _ _ _).trans (div_le_div_of_nonneg_right
      (ih (v := shift v) (w := shift w) (fun i hi => h (i+1) (Nat.succ_lt_succ hi))) (by norm_num))

theorem addr_open (l : ℕ) (v : Code) :
    ∃ U : Set ℝ, IsOpen U ∧ addr v ∈ U ∧ ∀ w : Code, addr w ∈ U → ∀ i < l, w i = v i := by
  induction l generalizing v with
  | zero => exact ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ l ih =>
    obtain ⟨U, hU, hv, h⟩ := ih (shift v)
    refine ⟨Ioo (d (v 0+1)) (d (v 0)) ∩ expand (v 0) ⁻¹' U,
      isOpen_Ioo.inter (hU.preimage (by unfold expand; fun_prop)), ⟨addr_interval v, ?_⟩, ?_⟩
    · change expand (v 0) (addr v) ∈ U
      rwa [addr_rec v, expand_contract]
    · intro w hw i hi
      have h0 := index_unique (addr_interval w) hw.1
      cases i with
      | zero => exact h0
      | succ i =>
        have hw' : expand (v 0) (addr w) ∈ U := hw.2
        rw [addr_rec w, h0, expand_contract] at hw'
        exact h (shift w) hw' i (Nat.lt_of_succ_lt_succ hi)

theorem addr_dense (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    ∃ v, |x - addr v| ≤ d l := by
  induction l generalizing x with
  | zero =>
    exact ⟨fun _ => 0, boxes_diam 0 (fun _ => 0) hx (addr_mem _ 0)⟩
  | succ l ih =>
    rcases hx.1.eq_or_lt with h0|h0
    · let v : Code := fun _ => l+1
      refine ⟨v, ?_⟩
      rw [← h0, zero_sub, abs_neg, abs_of_pos (addr_pos v)]
      exact (addr_interval v).2.le
    obtain ⟨n, hlo, hhi⟩ := dyadic_interval h0 hx.2
    rw [d_succ] at hlo
    have hex : expand n x ∈ Icc (0 : ℝ) 1 := by
      have hi := div_le_one_of_le₀ hhi (d_pos n).le
      have lo : (1/2 : ℝ) < x / d n := (lt_div_iff₀ (d_pos n)).mpr (by linarith)
      unfold expand
      constructor <;> linarith
    obtain ⟨w, hw⟩ := ih _ hex
    let v : Code := fun i => Nat.casesOn i n w
    have he : addr v = contract n (addr w) := addr_rec v
    refine ⟨v, ?_⟩
    rw [he, d_succ]
    simpa only [contract_expand] using (contract_diff n (expand n x) (addr w)).trans
      (div_le_div_of_nonneg_right hw (by norm_num : (0 : ℝ) ≤ 2))

end BL.AB
