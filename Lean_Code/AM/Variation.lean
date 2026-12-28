import Lean_Code.Free.Represent.Cut
import Lean_Code.Free.Upgrade.Majorant

/-!
# Variation estimates in AM-spaces

The dual modulus is developed via order intervals, without changing any
instances on the continuous dual. The median of two vectors and zero
implements the odd operation in Q1 up to a constant scalar factor.
-/

open Set
open scoped Pointwise
noncomputable section

namespace BL

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

theorem dual_modulus (f : Y →L[ℝ] ℝ) :
    ∃ g : Y →L[ℝ] ℝ, Monotone g ∧
      (∀ y, 0 ≤ y → g y = sSup (f '' Icc (-y) y)) ∧
      (∀ y, |f y| ≤ g |y|) ∧ ‖g‖ = ‖f‖ := by
  let A (y : Y) := f '' Icc (-y) y
  let q (y : Y) := sSup (A y)
  obtain ⟨l,hl⟩ := F1.Upgrade.majorant f
  have hn (y : Y) (hy : 0 ≤ y) : f 0 ∈ A y := ⟨0, ⟨neg_nonpos.mpr hy, hy⟩, rfl⟩
  have bnd (y : Y) (z : ℝ) (hz : z ∈ A y) :
      z ≤ l y ∧ z ≤ ‖f‖ * ‖y‖ := by
    rcases hz with ⟨t, ⟨ht,hu⟩, rfl⟩
    have hm : |t| ≤ y := abs_le'.mpr ⟨hu, neg_le.mp ht⟩
    exact ⟨(le_abs_self _).trans (hl _ _ hm), (Real.le_norm_self _).trans
      (f.le_opNorm_of_le (norm_le_norm_of_abs_le_abs (hm.trans (le_abs_self _))))⟩
  have hb (y : Y) : BddAbove (A y) := ⟨l y, fun z hz => (bnd y z hz).1⟩
  have hq (y : Y) (hy : 0 ≤ y) : 0 ≤ q y ∧ q y ≤ l y :=
    ⟨by simpa only [map_zero] using le_csSup (hb y) (hn y hy),
      csSup_le ⟨_,hn y hy⟩ (fun z hz => (bnd y z hz).1)⟩
  have ha (x y : Y) (hx : 0 ≤ x) (hy : 0 ≤ y) : q (x+y) = q x + q y := by
    have he : A (x+y) = A x + A y := by
      unfold A
      rw [← interval_sum hx hy, Set.image_add]
    unfold q
    rw [he, csSup_add ⟨_,hn x hx⟩ (hb x) ⟨_,hn y hy⟩ (hb y)]
  obtain ⟨g,hg,hge⟩ := F8.Rep.cone_lift q l hq ha
  have hd (x : Y) : |f x| ≤ g |x| := by
    rw [hge _ (abs_nonneg _), abs_le']
    constructor
    · exact le_csSup (hb _) ⟨x, ⟨neg_le.mp (neg_le_abs _), le_abs_self _⟩, rfl⟩
    · rw [← map_neg]
      exact le_csSup (hb _) ⟨-x, ⟨neg_le_neg (le_abs_self _), neg_le_abs _⟩, rfl⟩
  refine ⟨g,hg,hge,hd,le_antisymm ?_ ?_⟩
  · apply g.opNorm_le_bound (norm_nonneg _)
    intro x
    rw [Real.norm_eq_abs]
    refine (F8.Rep.mono_abs hg x).trans ?_
    rw [hge _ (abs_nonneg _), ← norm_abs_eq_norm x]
    exact csSup_le ⟨_, hn _ (abs_nonneg _)⟩ (fun z hz => (bnd _ z hz).2)
  · apply f.opNorm_le_bound (norm_nonneg _)
    intro x
    rw [Real.norm_eq_abs]
    exact (hd x).trans (F8.Rep.form_bound g x)



namespace Q1
open Finset

section Order
variable {Z : Type*} [AddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z]

theorem sum_abs_pair (x y : Z) : |x| + |y| = |x + y| ⊔ |x - y| := by
  simp only [abs, sub_eq_add_neg, neg_add, neg_neg, sup_add, add_sup]
  ac_rfl

/-- An odd operation agreeing with the identity on the diagonal and
vanishing on either axis. -/
def median (x y : Z) := (x ⊓ y) ⊔ (x ⊓ 0) ⊔ (y ⊓ 0)

omit [IsOrderedAddMonoid Z] in
@[simp] theorem median_diag (x : Z) : median x x = x := by simp [median]
omit [IsOrderedAddMonoid Z] in
@[simp] theorem median_zero (x : Z) : median x 0 = 0 := by simp [median]
omit [IsOrderedAddMonoid Z] in
@[simp] theorem zero_median (x : Z) : median 0 x = 0 := by simp [median, inf_comm]

theorem median_le {x y a b r : Z} (hr : 0 ≤ r) (hx : x ≤ a + r) (hy : y ≤ b + r) :
    median x y ≤ median a b + r := by
  have hz : (0 : Z) ≤ 0 + r := by simpa
  unfold median
  rw [sup_add, sup_add, inf_add, inf_add, inf_add]
  exact sup_le_sup (sup_le_sup (inf_le_inf hx hy) (inf_le_inf hx hz)) (inf_le_inf hy hz)

theorem odd (x y a b : Z) :
    |median x y - median a b| ≤ |x-a| + |y-b| := by
  have h₁ : |x-a| ≤ |x-a| + |y-b| := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : |y-b| ≤ |x-a| + |y-b| := le_add_of_nonneg_left (abs_nonneg _)
  rw [abs_le', neg_sub, sub_le_iff_le_add', sub_le_iff_le_add']
  have hp := add_nonneg (abs_nonneg (x-a)) (abs_nonneg (y-b))
  refine ⟨median_le hp (sub_le_iff_le_add'.mp ((le_abs_self _).trans h₁))
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans h₂)), median_le hp ?_ ?_⟩
  · rw [← sub_le_iff_le_add', ← neg_sub]
    exact (neg_le_abs _).trans h₁
  · rw [← sub_le_iff_le_add', ← neg_sub]
    exact (neg_le_abs _).trans h₂

end Order

omit [PosSMulMono ℝ Y] in
theorem finite_sign_bound (hY : IsAMSpace Y) {ι : Type*} (s : Finset ι) (x : ι → Y)
    (z : Y) {C : ℝ} (h : ∀ a : ι → ℝ, (∀ i, |a i| ≤ 1) → ‖z + ∑ i ∈ s, a i • x i‖ ≤ C) :
    ‖|z| + ∑ i ∈ s, |x i|‖ ≤ C := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simpa [norm_abs_eq_norm] using h (fun _ => 0) (by simp)
  | @insert i s hi ih =>
    have step (c : ℝ) (hc : |c| ≤ 1) : ‖|z+c • x i| + ∑ j ∈ s, |x j|‖ ≤ C := by
      apply ih
      intro a ha
      have hh := h (Function.update a i c) (by
        intro j
        by_cases hj : j = i
        · simpa [hj] using hc
        · simpa [hj] using ha j)
      have he : ∑ j ∈ s, Function.update a i c j • x j = ∑ j ∈ s, a j • x j :=
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rwa [sum_insert hi, Function.update_self, he, ← add_assoc] at hh
    have hp : 0 ≤ ∑ j ∈ s, |x j| := sum_nonneg fun _ _ => abs_nonneg _
    rw [sum_insert hi, ← add_assoc, sum_abs_pair, sup_add, hY _ _
      (add_nonneg (abs_nonneg _) hp) (add_nonneg (abs_nonneg _) hp)]
    exact max_le (by simpa using step 1 (by simp)) (by
      simpa [sub_eq_add_neg] using step (-1) (by simp))


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every coordinate functional gives a seminorm with a single uniform
finite-variation bound for arbitrary signed families. -/
theorem variation (hY : IsAMSpace Y) (T : E →L[ℝ] Y) (f : Y →L[ℝ] ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : ∀ x, ‖T x‖ ≤ a * ‖x‖) (hf : ∀ y, |f y| ≤ b * ‖y‖) :
    ∃ p : Seminorm ℝ E,
      (∀ x y, |y| ≤ |T x| → |f y| ≤ p x) ∧
      (∀ x y z, |z| ≤ |T x| + |T y| → |f z| ≤ p x + p y) ∧
      (∀ {ι : Type} (s : Finset ι) (x : ι → E),
        (∀ e : ι → ℝ, (∀ i, |e i| ≤ 1) → ‖∑ i ∈ s, e i • x i‖ ≤ 1) →
          ∑ i ∈ s, p (x i) ≤ a * b) := by
  obtain ⟨g,hg,_,hd,hn⟩ := dual_modulus f
  let p : Seminorm ℝ E := Seminorm.ofSMulLE (𝕜 := ℝ) (fun x => g |T x|)
    (by simp)
    (fun x y => by rw [map_add T, ← map_add g]; exact hg (abs_add_le ..))
    (fun c z => by
      rw [map_smul]
      exact (hg (F1.Upgrade.abs_smul_le _ _)).trans_eq (by
        rw [map_smul, smul_eq_mul, Real.norm_eq_abs]))
  refine ⟨p, fun x y h => (hd y).trans (hg h), ?_, ?_⟩
  · intro x y z h
    exact (hd z).trans ((hg h).trans_eq (map_add g _ _))
  intro ι s x hs
  have ht : ‖∑ i ∈ s, |T (x i)|‖ ≤ a := by
    have hu := finite_sign_bound hY s (fun i => T (x i)) 0 (C := a) (by
      intro e he
      simp only [zero_add]
      simpa only [map_sum, map_smul] using (hT _).trans
        (mul_le_of_le_one_right ha (hs e he)))
    simpa only [abs_zero, zero_add] using hu
  have hnorm : ‖f‖ ≤ b :=
    f.opNorm_le_bound hb (fun y => by rw [Real.norm_eq_abs]; exact hf y)
  change ∑ i ∈ s, g |T (x i)| ≤ _
  rw [← map_sum, mul_comm a]
  exact (Real.le_norm_self _).trans ((g.le_opNorm _).trans
    (mul_le_mul (hn.trans_le hnorm) ht (norm_nonneg _) hb))

end Q1
end BL
