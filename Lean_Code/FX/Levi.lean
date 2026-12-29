import Lean_Code.FX.Rows

/-! # Suprema of directed families for comparison norms -/

open Set
noncomputable section
namespace BL.FX.Rows.Space

private theorem finite_lub_bound {I A : Type} [Preorder A] [IsDirectedOrder A] [Nonempty A]
    (x : I → A → X) (y : I → X) (hx : ∀ i, Monotone (x i))
    (hy : ∀ i, IsLUB (range (x i)) (y i)) (s : Finset I)
    (b : X) (hb : ∀ a, ∑ i ∈ s, x i a ≤ b) : ∑ i ∈ s, y i ≤ b := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using hb (Classical.arbitrary A)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj] at hb ⊢
    rw [add_comm, ← le_sub_iff_add_le]
    apply ih
    intro a
    rw [le_sub_iff_add_le,add_comm, ← le_sub_iff_add_le]
    apply (hy j).2
    rintro _ ⟨a',rfl⟩
    obtain ⟨c,hc,hc'⟩ := exists_ge_ge a a'
    rw [le_sub_iff_add_le]
    exact (add_le_add (hx j hc') (Finset.sum_le_sum (fun i _ => hx i hc))).trans (hb c)

variable {I : Type} [Fintype I] [Nonempty I] (R : Rows I)

theorem ball : Ball R.Space := by
  intro s hs hn
  let : Nonempty s := hs.1.to_subtype
  let : IsDirectedOrder s := hs.2.1.isDirectedOrder
  let x (v : R.G.V) (a : s) := a.val.co v
  have up (v : R.G.V) : X.unit ∈ upperBounds (range (x v)) := by
    rintro _ ⟨a,rfl⟩
    have h := X.norm_le.mp ((a.val.norm_co v).trans (hn _ a.property))
    rw [one_smul] at h
    exact (le_abs_self _).trans h
  choose y hy using (fun v => X.dc _ (range_nonempty (x v)) ⟨_,up v⟩)
  have hp (v) : 0 ≤ y v := by
    let a := Classical.arbitrary s
    exact (le_iff.mp (hs.2.2 _ a.property) v).trans ((hy v).1 (mem_range_self a))
  have hk (v) : ‖y v‖ ≤ 1 := by
    rw [X.norm_le,abs_of_nonneg (hp _),one_smul]
    exact (hy v).2 (up v)
  let z : R.Space := ofVal (R := R) (Bnd.ofBound y 1 hk)
  refine ⟨z,⟨?_,?_⟩,le_iff.mpr hp,norm_le zero_le_one hk ?_⟩
  · intro a ha
    exact le_iff.mpr fun v => (hy v).1 (mem_range_self (⟨a,ha⟩ : s))
  · intro b hb
    refine le_iff.mpr fun v => (hy v).2 ?_
    rintro _ ⟨a,rfl⟩
    exact le_iff.mp (hb a.property) v
  intro e
  have hrow (a : R.Space) (ha : 0 ≤ a) : a.row e =
      ∑ i, X.pull (R.act e i) (a.co (R.G.atV e i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_of_nonneg (show 0 ≤ a.co (R.G.atV e i) from le_iff.mp ha _)]
  rw [X.norm_le,abs_of_nonneg (row_nonneg ..),one_smul,hrow z (le_iff.mpr hp)]
  let F (i : I) (a : s) := X.pull (R.act e i) (x (R.G.atV e i) a)
  refine finite_lub_bound F _ ?_ ?_ _ _ ?_
  · intro i a b hab
    exact X.pull_mono _ (le_iff.mp (show a.val ≤ b.val from hab) _)
  · intro i
    exact X.pull_lub _ (hy _)
  · intro a
    have h := X.norm_le.mp ((a.val.row_le e).trans (hn _ a.property))
    rw [abs_of_nonneg (row_nonneg ..),one_smul,hrow a.val (hs.2.2 _ a.property)] at h
    exact h

def oneVec : R.Space := ofVal (R := R) (Bnd.ofBound (fun _ => X.unit) 1
  (fun _ => X.norm_unit.le))

omit [Fintype I] [Nonempty I] in
theorem oneVec_nonneg : 0 ≤ oneVec R := le_iff.mpr fun _ => X.unit_nonneg

theorem oneVec_bound (x : R.Space) : |x| ≤ ‖x‖ • oneVec R :=
  le_iff.mpr fun v => X.norm_le.mp (x.norm_co v)

omit [Fintype I] [Nonempty I] in
theorem order_unit (x : R.Y) : |x| ≤ ‖x‖ • (oneVec R).val :=
  Bnd.le_iff.mpr fun v => X.norm_le.mp (x.norm_get v)

omit [Fintype I] [Nonempty I] in
theorem unit_norm : ‖(oneVec R).val‖ ≤ 1 :=
  Bnd.norm_le zero_le_one fun _ => X.norm_unit.le

def weak : R.Space := (Fintype.card I : ℝ)⁻¹ • oneVec R

theorem norm_weak : ‖weak R‖ ≤ 1 := by
  have h : (0 : ℝ) < Fintype.card I := zero_lt_one.trans_le width
  rw [weak,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
  exact ((oneVec R).norm_upper).trans (mul_le_of_le_one_right h.le (unit_norm R))

theorem weak_unit : BL.Q3.WeakUnit (weak R) := by
  have h : (0 : ℝ) < Fintype.card I := zero_lt_one.trans_le width
  refine ⟨smul_nonneg (inv_nonneg.mpr h.le) (oneVec_nonneg R),?_⟩
  intro x hx
  have hh : BL.DisjointVec (oneVec R) x := by
    simpa [weak,h.ne'] using hx.symm.smul_left (Fintype.card I : ℝ)
  exact ((hh.smul_left ‖x‖).mono_left
    ((oneVec_bound R x).trans (le_abs_self _))).eq_zero

end BL.FX.Rows.Space
