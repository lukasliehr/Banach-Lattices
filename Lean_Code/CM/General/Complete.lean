import Lean_Code.CM.General.Functional

/-! # The sum norm for jointly surjective linear maps

The only separation assumption in this file is that K(1,·) has zero
kernel. Every absolutely summable sequence in the sum splits into two
absolutely summable sequences, one in each Banach endpoint.
-/

open Filter Topology Set
noncomputable section
namespace BL.CM.General

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

section Construction
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (i : A →ₗ[ℝ] E) (j : B →ₗ[ℝ] E) (hs : SpansSum i j)
    (hsep : ∀ x : E, KGeneral i j 1 x = 0 → x = 0)

def sumNorm : AddGroupNorm E where
  toFun := KGeneral i j 1
  map_zero' := zero hs zero_lt_one
  add_le' := add hs zero_lt_one
  neg' x := by simpa using hom hs zero_lt_one x (-1)
  eq_zero_of_map_eq_zero' := hsep

@[instance_reducible] def sumSpace :
    letI : NormedAddCommGroup E := (sumNorm i j hs hsep).toNormedAddCommGroup
    NormedSpace ℝ E :=
  letI : NormedAddCommGroup E := (sumNorm i j hs hsep).toNormedAddCommGroup
  { norm_smul_le := fun c x => scale hs zero_lt_one x c }

end Construction

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : A →ₗ[ℝ] E} {j : B →ₗ[ℝ] E}

theorem left_contracts (hn : ∀ z, ‖z‖ = KGeneral i j 1 z) (u : A) :
    ‖i u‖ ≤ 1 * ‖u‖ := by
  rw [hn]
  simpa using (upper (i := i) (j := j) (a := u) (b := 0)
    (x := i u) zero_lt_one (by simp))

theorem right_contracts (hn : ∀ z, ‖z‖ = KGeneral i j 1 z) (v : B) :
    ‖j v‖ ≤ 1 * ‖v‖ := by
  rw [hn]
  simpa using (upper (i := i) (j := j) (a := 0) (b := v)
    (x := j v) zero_lt_one (by simp))

theorem complete [CompleteSpace A] [CompleteSpace B] (hs : SpansSum i j)
    (hn : ∀ z, ‖z‖ = KGeneral i j 1 z) : CompleteSpace E := by
  let L := i.mkContinuous 1 (left_contracts hn)
  let R := j.mkContinuous 1 (right_contracts hn)
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hsum : Summable (fun n => ‖u n‖ + r^n) :=
    hu.add (summable_geometric_of_lt_one hr.le (by norm_num [r]))
  have H (n : ℕ) : ∃ a b, i a + j b = u n ∧ ‖a‖ + 1 * ‖b‖ < ‖u n‖ + r^n :=
    approx hs (x := u n) (t := 1) (by rw [← hn]; exact lt_add_of_pos_right _ (pow_pos hr n))
  choose a b he hb using H
  simp only [one_mul] at hb
  have ha : Summable a := Summable.of_norm_bounded hsum
    (fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans (hb n).le)
  have hc : Summable b := Summable.of_norm_bounded hsum
    (fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (hb n).le)
  have hh : Summable u := by
    have hh := (L.summable ha).add (R.summable hc)
    exact (show (fun n => L (a n) + R (b n)) = u from funext he) ▸ hh
  exact ⟨_,hh.hasSum.tendsto_sum_nat⟩

theorem bundle {T : E →ₗ[ℝ] E} (hn : ∀ z, ‖z‖ = KGeneral i j 1 z)
    (hs : SpansSum i j) {x y : E} {U : A →L[ℝ] A} {V : B →L[ℝ] B}
    (h : SendsGeneral i j x y U V T) :
    ∃ T' : E →L[ℝ] E, SendsGeneral i j x y U V T' ∧ ‖T'‖ ≤ max ‖U‖ ‖V‖ := by
  have hb (z : E) : ‖T z‖ ≤ max ‖U‖ ‖V‖ * ‖z‖ := by
    rw [hn,hn]
    exact transform hs zero_lt_one T U V h.1 h.2.1 (le_max_of_le_left (norm_nonneg U))
      (le_max_left ..) (le_max_right ..) z
  let T' := T.mkContinuous _ hb
  exact ⟨T',h,T'.opNorm_le_bound (le_max_of_le_left (norm_nonneg U)) hb⟩

end Banach
end BL.CM.General
