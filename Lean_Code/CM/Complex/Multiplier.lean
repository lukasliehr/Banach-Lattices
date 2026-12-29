import Lean_Code.CM.Complex.Couple
import Lean_Code.CM.Base.Evaluation
import Lean_Code.CM.Dense

/-!
# Multipliers on the scalar coordinates

Each fixed bounded real multiplier admits compatible extensions.
On the enlarged endpoints we first project to the original couple,
multiply there, and take the constant lift.
-/

open Filter Topology Set
noncomputable section

namespace BL.CM.Phase

open Cx

abbrev X := Base.X × Enlargement.D Base.Aux
abbrev Y := Enlargement.Y Base.space
abbrev inc := Enlargement.inc Base.inc
abbrev project := Enlargement.proj Base.space

lemma base_zero (x : Base.X) (j : Base.Aux) : El.val (Base.inc x) (.inr j) = 0 := rfl
lemma norm_inc : ‖inc‖ ≤ 1 := Enlargement.norm_inc Base.inc Base.contractive base_zero

def coord (z : Cx Y) (i : Base.Ω) : ℂ :=
  ⟨El.val (project (re Y z)) (.inl i), El.val (project (im Y z)) (.inl i)⟩

def Scalar (z : Cx Y) :=
  Base.Scalar (project (re Y z)) ∧ Base.Scalar (project (im Y z))

lemma scalar_closure {z : Cx Y} (hz : z ∈ closure (range (extend inc))) : Scalar z := by
  have hr : MapsTo (project ∘ re Y) (range (extend inc)) (range Base.inc) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(re X x).1, (Enlargement.proj_inc Base.inc _).symm⟩
  have hi : MapsTo (project ∘ im Y) (range (extend inc)) (range Base.inc) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(im X x).1, (Enlargement.proj_inc Base.inc _).symm⟩
  exact ⟨Base.scalar_of_closure (hr.closure (project.continuous.comp (re Y).continuous) hz),
    Base.scalar_of_closure (hi.closure (project.continuous.comp (im Y).continuous) hz)⟩

lemma scalar_sub {z w : Cx Y} (hz : Scalar z) (hw : Scalar w) : Scalar (z-w) := by
  unfold Scalar
  change Base.Scalar (project (re Y z) - project (re Y w)) ∧ Base.Scalar (project (im Y z) - project (im Y w))
  exact ⟨fun h q u => by rw [Base.ax_sub, hz.1 h q u, hw.1 h q u, sub_self],
    fun h q u => by rw [Base.ax_sub, hz.2 h q u, hw.2 h q u, sub_self]⟩

lemma from_aux {z : Cx Y} (hz : Scalar z) (h : ∀ i, coord z i = 0) :
    z ∈ range (extend inc) := by
  apply complex_range
  · apply Enlargement.mem_range
    have he : project (re Y z) = 0 := by
      apply Base.ext
      · exact fun n l => congrArg Complex.re (h (n,l))
      · exact hz.1
    exact ⟨0, Base.inc.map_zero.trans he.symm⟩
  · apply Enlargement.mem_range
    have he : project (im Y z) = 0 := by
      apply Base.ext
      · exact fun n l => congrArg Complex.im (h (n,l))
      · exact hz.2
    exact ⟨0, Base.inc.map_zero.trans he.symm⟩

variable (m : Base.Ω → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C)

private def extCoeff (h : Base.Sel) (q : Orbit) (u : Pt) :=
  Extend.extend (point q) (fun n => m (n,h n)) u

private def values (y : Base.Y) : Base.Ω ⊕ Base.Aux → ℝ :=
  Base.pair (fun n l => m (n,l) * Base.sc y n l)
    (fun h q u => extCoeff m h q u * Base.ax y h q u)

include hm hC

private lemma ok (y : Base.Y) : Base.space.ok (values m y) := by
  rintro ⟨h,q⟩
  have ht := Extend.trace (point q) (f := fun n => m (n,h n)) ⟨C,hC,fun n => hm _⟩
  apply (ht.mul (Base.trace y h q)).congr
  · intro n
    exact mul_left_comm _ _ _
  · intro u; rfl

private lemma bound (y : Base.Y) (i) : |values m y i| ≤ C * ‖y‖ := by
  rcases i with ⟨n,l⟩|⟨h,q,u⟩
  · rw [values, Base.pair, abs_mul]
    exact mul_le_mul (hm _) (Base.sc_le y _ _) (abs_nonneg _) hC
  · rw [values, Base.pair, abs_mul]
    exact mul_le_mul (Extend.bound (point q) hC (fun n => hm (n,h n)) u)
      (Base.ax_le y _ _ _) (abs_nonneg _) hC

private def baseOp (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) : Base.Y →L[ℝ] Base.Y :=
  El.op Base.space C hC (values m)
    (by rintro x y (⟨n,l⟩|⟨h,q,u⟩) <;> simp [values, Base.pair, mul_add])
    (by rintro c y (⟨n,l⟩|⟨h,q,u⟩) <;>
      simp [values, Base.pair, Base.sc, Base.ax, mul_left_comm _ c])
    (ok m C hC hm) (bound m C hC hm)

private def smallOp (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) : Base.X →L[ℝ] Base.X :=
  El.op (freeSpec _) C hC (fun x i => m i * El.val x i)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_left_comm _ _ _) (fun _ => trivial)
    (fun x i => by rw [abs_mul]; exact mul_le_mul (hm i) (El.le x i) (abs_nonneg _) hC)

private lemma baseComm (x : Base.X) : baseOp m C hC hm (Base.inc x) =
    Base.inc (smallOp m C hC hm x) := by
  apply Base.ext
  · intro n l
    change m (n,l) * (El.val x (n,l) / Base.weight n) =
      m (n,l) * El.val x (n,l) / Base.weight n
    rw [mul_div_assoc]
  · intro h q u
    change extCoeff m h q u * 0 = 0
    rw [mul_zero]

/-- At each scalar coordinate the action is multiplication by m.
All auxiliary trace coordinates remain zero on scalar inputs. -/
theorem multiplier :
    ∃ (U : X →L[ℝ] X) (V : Y →L[ℝ] Y),
      (∀ x, V (inc x) = inc (U x)) ∧
      (∀ y i, El.val (project (V y)) (.inl i) = m i * El.val (project y) (.inl i)) ∧
      ∀ y, Base.Scalar (project y) → Base.Scalar (project (V y)) := by
  let U := (ContinuousLinearMap.inl ℝ Base.X (Enlargement.D Base.Aux)).comp
    ((smallOp m C hC hm).comp (ContinuousLinearMap.fst ℝ Base.X (Enlargement.D Base.Aux)))
  let V := (Enlargement.lift Base.space).comp ((baseOp m C hC hm).comp project)
  have he (y) : project (V y) = baseOp m C hC hm (project y) := Enlargement.proj_lift _
  refine ⟨U,V,?_,?_,?_⟩
  · intro x
    change Enlargement.lift Base.space (baseOp m C hC hm (Enlargement.proj _ (Enlargement.inc Base.inc x))) =
      Enlargement.inc Base.inc (smallOp m C hC hm x.1, 0)
    rw [Enlargement.proj_inc, baseComm, Enlargement.inc_zero]
  · rintro y ⟨n,l⟩
    rw [he]; rfl
  · intro y hy
    rw [he]
    intro h q u
    change extCoeff m h q u * Base.ax (project y) h q u = 0
    rw [hy, mul_zero]

end BL.CM.Phase
