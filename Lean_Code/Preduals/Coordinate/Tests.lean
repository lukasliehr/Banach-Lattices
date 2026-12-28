import Lean_Code.Preduals.Coordinate.Dual

/-! # The single-coordinate tests and unions of integer events -/

open Filter Topology Set
open scoped BigOperators Classical
noncomputable section

namespace BL.A3.Grid

def mkTest {J : Finset Index} {m : ℕ} (f : Point → ℝ) (h : Stage J m f)
    (hb : ∀ s, f s ∈ Icc (0 : ℝ) 1) : Test :=
  ⟨pack f h 1 (fun s => by rw [abs_of_nonneg (hb s).1]; exact (hb s).2),
    le_iff.mpr (fun s => (hb s).1), le_iff.mpr (fun s => (hb s).2)⟩

private theorem at_coord (i : Index) (m : ℕ) (g : Letter → ℝ)
    (hr : ∀ b c, initial m b = initial m c → g (.inr b) = g (.inr c))
    (ha : ∀ k ≥ m, g (.inl k) = 𝔼 w : Word m, g (.inr (extend w))) :
    Stage {i} m (fun s => g (s i)) := by
  have hd : Depends {i} (fun s => g (s i)) := fun s t h =>
    congrArg g (h i (Finset.mem_singleton_self i))
  refine ⟨hd, ?_, ?_⟩
  · intro s j b c hbc
    by_cases h : i = j
    · subst j; simpa using hr b c hbc
    · simp [Function.update_of_ne h]
  · intro j
    by_cases h : j = i
    · subst j
      intro s k hk
      simpa [mean] using ha k hk
    · exact stable_outside hd (by simpa using h)

def number (i : Index) (k : ℕ) : Test :=
  mkTest (fun s => if s i = .inl k then 1 else 0)
    (at_coord i (k+1) (fun l => if l = .inl k then 1 else 0)
      (by intros; simp) (by intro l hl; simp [show l ≠ k by omega]))
    (by intro s; split <;> simp)

theorem val_number (i : Index) (k : ℕ) (s : Point) :
    val (number i k).val s = if s i = .inl k then 1 else 0 := rfl

def wordValue {m : ℕ} (w : Word m) : Letter → ℝ
  | .inl k => if m ≤ k then (1/2 : ℝ)^m else 0
  | .inr b => if initial m b = w then 1 else 0

def bitTest (i : Index) {m : ℕ} (w : Word m) : Test :=
  mkTest (fun s => wordValue w (s i))
    (at_coord i m (wordValue w)
      (by intro b c h; simp [wordValue,h]) (by
        intro k hk
        rw [Finset.expect_eq_sum_div_card]
        simp [wordValue, hk, Word, one_div, inv_pow]))
    (by
      intro s
      cases s i with
      | inl k =>
        simp only [wordValue]
        split
        · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
        · simp
      | inr b => simp only [wordValue]; split <;> simp)

theorem val_bitTest (i : Index) {m : ℕ} (w : Word m) (s : Point) :
    val (bitTest i w).val s = wordValue w (s i) := rfl

def absent (k : ℕ) (J : Finset Index) (s : Point) := ∀ i ∈ J, s i ≠ .inl k

def unionValue (k : ℕ) (J : Finset Index) (s : Point) : ℝ :=
  if absent k J s then 0 else 1

private theorem union_update (k : ℕ) (J : Finset Index) (s : Point) (i : Index)
    {a b : Letter} (ha : a ≠ .inl k) (hb : b ≠ .inl k) :
    unionValue k J (Function.update s i a) = unionValue k J (Function.update s i b) := by
  have he : absent k J (Function.update s i a) ↔ absent k J (Function.update s i b) := by
    refine forall_congr' (fun j => forall_congr' (fun _ => ?_))
    by_cases h : j = i
    · subst j; simp [ha,hb]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  simp only [unionValue, he]

def batch (k : ℕ) (J : Finset Index) : Test :=
  mkTest (J := J) (m := k+1) (unionValue k J) (by
    constructor
    · intro s t h
      have he : absent k J s ↔ absent k J t := forall_congr' (fun i =>
        forall_congr' (fun hi => by rw [h i hi]))
      simp only [unionValue, he]
    · intro s i b c _
      exact union_update _ _ _ _ (by simp) (by simp)
    · intro i s l hl
      unfold mean
      refine Eq.trans (Finset.expect_const
        (Finset.univ_nonempty (α := Word (k+1))) _).symm (Finset.expect_congr rfl ?_)
      exact fun _ _ => union_update _ _ _ _ (by simp [show l ≠ k by omega]) (by simp))
    (by intro s; unfold unionValue; split <;> simp)

theorem val_batch (k : ℕ) (J : Finset Index) (s : Point) :
    val (batch k J).val s = if absent k J s then 0 else 1 := rfl

theorem batch_le (k : ℕ) (J : Finset Index) :
    (batch k J).val ≤ ∑ i ∈ J, (number i k).val := by
  apply le_iff.mpr
  intro s
  rw [val_batch, val_sum]
  have hpos (i) (_ : i ∈ J) : 0 ≤ val (number i k).val s := le_iff.mp (number i k).property.1 s
  split_ifs with h
  · exact Finset.sum_nonneg hpos
  · unfold absent at h
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    exact (show 1 = val (number i k).val s by rw [val_number, if_pos he]).trans_le
      (Finset.single_le_sum hpos hi)

theorem bit_partition (i : Index) (m : ℕ) :
    one ≤ (∑ k ∈ Finset.range m, (number i k).val) + ∑ w : Word m, (bitTest i w).val := by
  apply le_iff.mpr
  intro s
  rw [val_one, val_add, val_sum, val_sum]
  simp only [val_number, val_bitTest]
  cases s i with
  | inr b => simp [wordValue]
  | inl k =>
    by_cases h : k < m
    · simp [wordValue, h, not_le.mpr h]
    · have hpos : (0 : ℝ) < 2 ^ m := by positivity
      simp [wordValue, le_of_not_gt h, h, Word, one_div, inv_pow, hpos.ne']

end BL.A3.Grid
