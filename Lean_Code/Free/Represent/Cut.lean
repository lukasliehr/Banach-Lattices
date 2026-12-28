import Lean_Code.Core.Order

/-!
# Cutting a positive functional to a principal ideal

The cut is the supremum of evaluations of positive ideal elements below the
argument. Interval decomposition proves additivity. Neither completeness nor
an order unit of the whole space is used.
-/

open Filter Topology Set
open scoped Pointwise

namespace BL.F8.Rep

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

def BoundedBy (u x : X) : Prop := ∃ r : ℝ, 0 ≤ r ∧ |x| ≤ r • u

def Local (u : X) (f : Form X) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ y, BoundedBy u y ∧ f |x - y| < ε

omit [PosSMulMono ℝ X] in
lemma BoundedBy.self (u : X) (hu : 0 ≤ u) : BoundedBy u u :=
  ⟨1, zero_le_one, by rw [one_smul, abs_of_nonneg hu]⟩

omit [PosSMulMono ℝ X] in
lemma BoundedBy.zero (u : X) : BoundedBy u 0 :=
  ⟨0, le_rfl, by simp⟩

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
lemma BoundedBy.neg {u x : X} (hx : BoundedBy u x) : BoundedBy u (-x) := by
  simpa only [BoundedBy, abs_neg] using hx

omit [PosSMulMono ℝ X] in
lemma BoundedBy.add {u x y : X} (hx : BoundedBy u x) (hy : BoundedBy u y) :
    BoundedBy u (x+y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  exact ⟨a+b, add_nonneg ha hb, (abs_add_le x y).trans
    ((add_le_add hxa hyb).trans_eq (add_smul a b u).symm)⟩

omit [PosSMulMono ℝ X] in
lemma BoundedBy.sub {u x y : X} (hx : BoundedBy u x) (hy : BoundedBy u y) :
    BoundedBy u (x-y) := by simpa [sub_eq_add_neg] using hx.add hy.neg

omit [PosSMulMono ℝ X] in
lemma BoundedBy.smaller {u x y : X} (hx : BoundedBy u x) (hy : 0 ≤ y) (hyx : y ≤ x) :
    BoundedBy u y := by
  obtain ⟨r, hr, h⟩ := hx
  exact ⟨r, hr, by rw [abs_of_nonneg hy]; exact hyx.trans ((le_abs_self _).trans h)⟩

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
lemma mono_abs {f : Form X} (hf : Monotone f) (x : X) : |f x| ≤ f |x| := by
  rw [abs_le']
  exact ⟨hf (le_abs_self _), by rw [← map_neg]; exact hf (neg_le_abs _)⟩

omit [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
lemma mono_pos {f : Form X} (hf : Monotone f) {x : X} (hx : 0 ≤ x) : 0 ≤ f x := by
  simpa only [map_zero] using hf hx

variable [HasSolidNorm X]

omit [PosSMulMono ℝ X] in
lemma form_bound (f : Form X) (x : X) : f |x| ≤ ‖f‖ * ‖x‖ := by
  simpa only [norm_abs_eq_norm] using (Real.le_norm_self _).trans (f.le_opNorm |x|)

omit [PosSMulMono ℝ X] in
theorem cone_lift (g : X → ℝ) (f : Form X)
    (hb : ∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ f x)
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y) :
    ∃ h : Form X, Monotone h ∧ ∀ x, 0 ≤ x → h x = g x := by
  have hz : g 0 = 0 := by
    have := ha 0 0 le_rfl le_rfl
    simp at this
    exact this
  let H : X →+ ℝ := {
    toFun := fun x => g x⁺ - g x⁻
    map_zero' := by simp
    map_add' := by
      intro x y
      have e : (x+y)⁺ + (x⁻ + y⁻) = (x+y)⁻ + (x⁺ + y⁺) := by
        have h : (x+y)⁺ - (x+y)⁻ = (x⁺ + y⁺) - (x⁻ + y⁻) := by
          rw [add_sub_add_comm, posPart_sub_negPart, posPart_sub_negPart, posPart_sub_negPart]
        exact sub_eq_sub_iff_add_eq_add.mp h |>.trans (add_comm _ _)
      have hh := congrArg g e
      rw [ha _ _ (posPart_nonneg _) (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
        ha _ _ (negPart_nonneg _) (add_nonneg (posPart_nonneg _) (posPart_nonneg _)),
        ha _ _ (negPart_nonneg _) (negPart_nonneg _),
        ha _ _ (posPart_nonneg _) (posPart_nonneg _)] at hh
      linarith }
  have he (x : X) (hx : 0 ≤ x) : H x = g x := by
    change g x⁺ - g x⁻ = _
    rw [posPart_of_nonneg hx, negPart_of_nonneg hx, hz, sub_zero]
  have hm : Monotone H := by
    intro x y h
    rw [← sub_nonneg, ← map_sub, he _ (sub_nonneg.mpr h)]
    exact (hb _ (sub_nonneg.mpr h)).1
  have hc : Continuous H := by
    apply AddMonoidHomClass.continuous_of_bound H ‖f‖
    intro x
    rw [Real.norm_eq_abs]
    have h : |H x| ≤ H |x| :=
      abs_le'.mpr ⟨hm (le_abs_self _), by rw [← map_neg]; exact hm (neg_le_abs _)⟩
    rw [he _ (abs_nonneg _)] at h
    exact h.trans (((hb _ (abs_nonneg _)).2).trans (form_bound f x))
  exact ⟨H.toRealLinearMap hc, hm, he⟩

/-- Cut f to the part detected by u. The remainder vanishes at u. -/
theorem cut (f : Form X) (hf : Monotone f) (u : X) (hu : 0 ≤ u) :
    ∃ g : Form X, Monotone g ∧ Local u g ∧ Monotone (f-g) ∧ g u = f u ∧
      ∀ v, 0 ≤ v → u ⊓ v = 0 → g v = 0 := by
  let A (x : X) := {r : ℝ | ∃ y : X, y ∈ Icc 0 x ∧ BoundedBy u y ∧ r = f y}
  let p := fun x => sSup (A x)
  have hn {x : X} (hx : 0 ≤ x) : (A x).Nonempty :=
    ⟨f 0, 0, ⟨le_rfl, hx⟩, BoundedBy.zero u, rfl⟩
  have hub (x : X) : f x ∈ upperBounds (A x) := by
    rintro _ ⟨y, hy, _, rfl⟩
    exact hf hy.2
  have hle {x y : X} (hy : y ∈ Icc 0 x) (h : BoundedBy u y) : f y ≤ p x :=
    le_csSup ⟨_, hub x⟩ (show f y ∈ A x from ⟨y, hy, h, rfl⟩)
  have hb (x : X) (hx : 0 ≤ x) : 0 ≤ p x ∧ p x ≤ f x :=
    ⟨by simpa using hle (x := x) (y := 0) ⟨le_rfl, hx⟩ (BoundedBy.zero u),
      csSup_le (hn hx) (fun _ h => hub x h)⟩
  have hpa (x y : X) (hx : 0 ≤ x) (hy : 0 ≤ y) : p (x+y) = p x + p y := by
    apply le_antisymm
    · apply csSup_le (hn (add_nonneg hx hy))
      rintro _ ⟨z, hz, hzu, rfl⟩
      rw [← BL.interval_sum_pos hx hy] at hz
      obtain ⟨a, ha, b, hb', rfl⟩ := hz
      rw [map_add]
      exact add_le_add (hle ha (hzu.smaller ha.1 (le_add_of_nonneg_right hb'.1)))
        (hle hb' (hzu.smaller hb'.1 (le_add_of_nonneg_left ha.1)))
    · rw [← le_sub_iff_add_le]
      apply csSup_le (hn hx)
      rintro _ ⟨a, ha, h'a, rfl⟩
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      apply csSup_le (hn hy)
      rintro _ ⟨b, hb', h'b, rfl⟩
      rw [le_sub_iff_add_le', ← map_add]
      exact hle ⟨add_nonneg ha.1 hb'.1, add_le_add ha.2 hb'.2⟩ (h'a.add h'b)
  obtain ⟨g, hg, he⟩ := cone_lift p f hb hpa
  have hgood (x) (hx : 0 ≤ x) (h : BoundedBy u x) : g x = f x :=
    (he x hx).trans (le_antisymm (hb x hx).2 (hle ⟨hx, le_rfl⟩ h))
  refine ⟨g, hg, ?_, ?_, hgood u hu (BoundedBy.self u hu), ?_⟩
  · intro x ε hε
    obtain ⟨_, ⟨z, hz, hzu, rfl⟩, hclose⟩ :=
      exists_lt_of_lt_csSup (hn (abs_nonneg x))
        (show p |x| - ε < sSup (A |x|) from sub_lt_self _ hε)
    obtain ⟨y, hy, hrem⟩ := BL.split_abs hz.1 (sub_nonneg.mpr hz.2)
      (show |x| ≤ z + (|x|-z) by rw [add_sub_cancel])
    obtain ⟨r, hr, hrz⟩ := hzu
    refine ⟨y, ⟨r, hr, hy.trans ((le_abs_self _).trans hrz)⟩, (hg hrem).trans_lt ?_⟩
    rw [map_sub, he _ (abs_nonneg _), hgood _ hz.1 ⟨r, hr, hrz⟩]
    linarith
  · intro x y hxy
    rw [← sub_nonneg, ← map_sub, sub_apply, sub_nonneg, he _ (sub_nonneg.mpr hxy)]
    exact (hb _ (sub_nonneg.mpr hxy)).2
  · intro v hv huv
    rw [he _ hv]
    refine le_antisymm (csSup_le (hn hv) ?_) (hb v hv).1
    rintro _ ⟨z, hz, ⟨r, hr, hru⟩, rfl⟩
    let a := (r + 1)⁻¹
    have ha : 0 < a := by unfold a; positivity
    have har : a * (r + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hau : a • z ≤ u := by
      calc
        _ ≤ a • ((r + 1) • u) := smul_le_smul_of_nonneg_left
          ((le_abs_self _).trans (hru.trans (smul_le_smul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) hu))) ha.le
        _ = _ := by rw [smul_smul, har, one_smul]
    have hav : a • z ≤ v :=
      (smul_le_of_le_one_left hz.1 (by unfold a; exact inv_le_one_of_one_le₀ (by linarith))).trans hz.2
    have hza := hf ((le_inf hau hav).trans_eq huv)
    rw [map_smul, smul_eq_mul, map_zero] at hza
    exact nonpos_of_mul_nonpos_right hza ha

end BL.F8.Rep
