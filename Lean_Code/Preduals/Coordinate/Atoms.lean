import Lean_Code.Preduals.Coordinate.Tests

/-!
# Detecting atomic labels

The positive restriction to an ideal gives an intrinsic purity test. For a
word test, the only nondeterministic entries at a fixed refinement are
finitely many integer slots. The remaining large integers are averages.
-/

open Filter Topology Set
open scoped Classical
noncomputable section

namespace BL.A3.Grid

variable {x : E}

private theorem pure (hx : Atom x) (h : Test)
    (hu : ∀ z : Table, 0 ≤ z → z ≤ one → ∀ r : ℝ, 0 ≤ r → z ≤ r • h.val → x z ≤ x h.val) :
    x h.val = 0 ∨ x h.val = ‖x‖ := by
  let P (z : Table) := ∃ r : ℝ, 0 ≤ r ∧ z ≤ r • h.val
  have hzero : P 0 := ⟨0, le_rfl, by simp⟩
  have hadd (a b) (ha : P a) (hb : P b) : P (a+b) := by
    obtain ⟨r, hr, hra⟩ := ha
    obtain ⟨s, hs, hsb⟩ := hb
    exact ⟨r+s, add_nonneg hr hs, (add_le_add hra hsb).trans_eq (add_smul r s h.val).symm⟩
  have hsm (a b) (_ : 0 ≤ a) (hab : a ≤ b) (hb : P b) : P a := by
    obtain ⟨r, hr, he⟩ := hb
    exact ⟨r, hr, hab.trans he⟩
  obtain ⟨d, hd, he⟩ := restrict_sup x P hzero hadd hsm
  have hdx : d ≤ x := by
    apply dual_le.mpr
    intro y hy
    apply (he y hy).2
    rintro _ ⟨z, ⟨_, hzy, _⟩, rfl⟩
    exact positive_mono hx.1 hzy
  have hdtest : d h.val = x h.val := by
    refine le_antisymm (dual_le.mp hdx _ h.property.1) ?_
    exact (he _ h.property.1).1 ⟨h.val, ⟨h.property.1, le_rfl, 1, zero_le_one, by simp⟩, rfl⟩
  have hd1 : d one = x h.val := by
    refine le_antisymm ((he one one_nonneg).2 ?_)
      (hdtest.symm.trans_le (positive_mono hd h.property.2))
    rintro _ ⟨z, ⟨hz, hz1, r, hr, hzr⟩, rfl⟩
    exact hu z hz hz1 r hr hzr
  obtain ⟨t, _, rfl⟩ := hx.2.2 d hd hdx
  rw [smul_apply, smul_eq_mul] at hdtest hd1
  by_cases hz : x h.val = 0
  · exact Or.inl hz
  · have ht : t = 1 := mul_right_cancel₀ hz (hdtest.trans (one_mul _).symm)
    exact Or.inr (by rw [ht, one_mul, norm_positive hx.1] at hd1; exact hd1.symm)

theorem number_pure (hx : Atom x) (i : Index) (k : ℕ) :
    x (number i k).val = 0 ∨ x (number i k).val = ‖x‖ := by
  refine pure hx (number i k) (fun z _ hz r _ hr => positive_mono hx.1 (le_iff.mpr ?_))
  intro s
  rw [val_number]
  split_ifs with h
  · exact le_iff.mp hz s
  · have he := le_iff.mp hr s
    simpa [val_number, h] using he

theorem number_unique (hx : Atom x) {i : Index} {k l : ℕ}
    (hk : x (number i k).val ≠ 0) (hl : x (number i l).val ≠ 0) : k = l := by
  by_contra h
  have he : (number i k).val + (number i l).val ≤ one := by
    apply le_iff.mpr
    intro s
    simp only [val_add, val_number, val_one]
    by_cases h' : s i = .inl k
    · simp [h',h]
    · simp [h']; split <;> norm_num
  have hu := positive_mono hx.1 he
  rw [map_add, (number_pure hx i k).resolve_left hk, (number_pure hx i l).resolve_left hl,
    norm_positive hx.1] at hu
  linarith [norm_pos_iff.mpr hx.2.1]

private theorem bit_pure (hx : Atom x) (i : Index) (hn : ∀ k, x (number i k).val = 0)
    {m : ℕ} (w : Word m) :
    x (bitTest i w).val = 0 ∨ x (bitTest i w).val = ‖x‖ := by
  let h := (bitTest i w).val
  apply pure hx
  intro z _ hz r _ hr
  have hb (s : Point) (b : Bits) (he : s i = .inr b) : val z s ≤ val h s := by
    rw [show val h s = _ from val_bitTest i w s, he, wordValue]
    split_ifs with h'
    · exact le_iff.mp hz s
    · have hzs := le_iff.mp hr s
      simpa [val_bitTest, he, wordValue, h'] using hzs
  obtain ⟨J,n,hz',hh,_⟩ := common z h h
  let e := ∑ k ∈ Finset.range n, (number i k).val
  have he : x e = 0 := by simp [e, map_sum, hn]
  have he0 : 0 ≤ e := Finset.sum_nonneg (fun k _ => (number i k).property.1)
  have hle : z ≤ h+e := by
    apply le_iff.mpr
    intro s
    rw [val_add]
    have hpos : 0 ≤ val e s := le_iff.mp he0 s
    rcases hs : s i with k | b
    · by_cases hk : n ≤ k
      · have hz'' := hz'.stable i s k hk
        have hh' := hh.stable i s k hk
        rw [← hs, Function.update_eq_self] at hz'' hh'
        rw [hz'', hh']
        exact (Finset.expect_le_expect (s := Finset.univ)
          (f := fun a : Word n => val z (Function.update s i (.inr (extend a))))
          (g := fun a : Word n => val h (Function.update s i (.inr (extend a))))
          (fun a _ => hb _ (extend a) (Function.update_self _ _ _))).trans
            (le_add_of_nonneg_right hpos)
      · have hk' : (number i k).val ≤ e :=
          Finset.single_le_sum (f := fun k => (number i k).val)
            (fun _ _ => (number _ _).property.1) (Finset.mem_range.mpr (not_le.mp hk))
        have hu := le_iff.mp hk' s
        rw [val_number, if_pos hs] at hu
        exact ((show val z s ≤ 1 from le_iff.mp hz s).trans hu).trans
          (le_add_of_nonneg_left (le_iff.mp (bitTest i w).property.1 s))
    · exact (hb s b hs).trans (le_add_of_nonneg_right hpos)
  have hu := positive_mono hx.1 hle
  rwa [map_add, he, add_zero] at hu

theorem full_word (hx : Atom x) (i : Index) (hn : ∀ k, x (number i k).val = 0)
    (m : ℕ) : ∃ w : Word m, x (bitTest i w).val = ‖x‖ := by
  by_contra! h
  have hzero (w : Word m) := (bit_pure hx i hn w).resolve_right (h w)
  have hu := positive_mono hx.1 (bit_partition i m)
  simp only [map_add, map_sum, hn, hzero, Finset.sum_const_zero, add_zero, norm_positive hx.1] at hu
  exact (norm_pos_iff.mpr hx.2.1).not_ge hu

def symbol (x : E) (i : Index) : Option ℕ :=
  if h : ∃ k, x (number i k).val ≠ 0 then some h.choose else none

theorem symbol_some (hx : Atom x) (i : Index) (k : ℕ) :
    symbol x i = some k ↔ x (number i k).val ≠ 0 := by
  unfold symbol
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, number_unique hx h.choose_spec⟩
  · exact iff_of_false (by simp) (fun h' => h ⟨k,h'⟩)

theorem symbol_none (i : Index) : symbol x i = none ↔ ∀ k, x (number i k).val = 0 := by
  unfold symbol
  split_ifs with h
  · exact iff_of_false (by simp) (fun he => h.choose_spec (he _))
  · simpa using (not_exists.mp h)

theorem batch_missing (hx : Atom x) (k : ℕ) (J : Finset Index)
    (hm : ∀ i ∈ J, symbol x i ≠ some k) : x (batch k J).val = 0 := by
  have h := positive_mono hx.1 (batch_le k J)
  have hz (i) (hi : i ∈ J) : x (number i k).val = 0 :=
    by_contra (fun he => hm i hi ((symbol_some hx i k).mpr he))
  rw [map_sum, Finset.sum_eq_zero hz] at h
  exact le_antisymm h (dual_pos.mp hx.1 _ (batch k J).property.1)

theorem bit_at_integer (hx : Atom x) {i : Index} {k : ℕ} (hk : symbol x i = some k)
    {m : ℕ} (w : Word m) :
    x (bitTest i w).val ≤ (1/2 : ℝ)^m * ‖x‖ := by
  have he := (number_pure hx i k).resolve_left ((symbol_some hx i k).mp hk)
  have hl : (bitTest i w).val ≤ ((1/2 : ℝ)^m) • one + (one - (number i k).val) := by
    refine le_iff.mpr (fun s => ?_)
    rw [val_add, val_smul, val_sub, val_one, val_number, mul_one]
    split_ifs with hs
    · rw [val_bitTest, hs, wordValue]
      split <;> simp
    · have h : val (bitTest i w).val s ≤ 1 := le_iff.mp (bitTest i w).property.2 s
      linarith [show (0 : ℝ) ≤ (1/2 : ℝ)^m by positivity]
  have h := positive_mono hx.1 hl
  rwa [map_add, map_smul, map_sub, he, norm_positive hx.1, sub_self, add_zero, smul_eq_mul] at h

theorem symbol_sep (hx : Atom x) (i : Index) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : Test, x h.val = ‖x‖ ∧
      ∀ y : E, Atom y → symbol y i ≠ symbol x i → y h.val ≤ ε * ‖y‖ := by
  cases hs : symbol x i with
  | some k =>
    refine ⟨number i k, (number_pure hx i k).resolve_left ((symbol_some hx i k).mp hs), ?_⟩
    intro y hy he
    have hz : y (number i k).val = 0 := by
      by_contra hn
      exact he ((symbol_some hy i k).mpr hn)
    rw [hz]
    positivity
  | none =>
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const hε |>.exists
    obtain ⟨w, hw⟩ := full_word hx i ((symbol_none i).mp hs) m
    refine ⟨bitTest i w, hw, ?_⟩
    intro y hy he
    cases hs' : symbol y i with
    | none => exact (he hs').elim
    | some k =>
      exact (bit_at_integer hy hs' w).trans (mul_le_mul_of_nonneg_right hm.le (norm_nonneg _))

end BL.A3.Grid
