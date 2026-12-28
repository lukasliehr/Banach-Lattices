import Lean_Code.Dyadic.Reflexive
import Lean_Code.Dyadic.Trees.Choice

/-! # Band projections and their signs in an arbitrary lattice order -/

open Filter Topology
open scoped BL
noncomputable section

namespace BL.Q3

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y]

def WeakUnit (e : Y) : Prop := 0 ≤ e ∧ ∀ x, DisjointVec x e → x = 0

def StrictPositive (φ : StrongDual ℝ Y) : Prop := Monotone φ ∧ ∀ x, 0 < x → 0 < φ x

def IsCentral (A : Y →L[ℝ] Y) : Prop :=
  ∀ P : Y →L[ℝ] Y, IsBandProjection P → ∀ x, P (A x) = A (P x)

def AtomlessOn (R : Y →L[ℝ] Y) : Prop :=
  ∀ x, R x = x → ¬ IsLatticeAtom x

/-- Sign on the two summands of a projection and its complement. -/
def sign (P : Y →L[ℝ] Y) := P - bandCompl P

omit [Lattice Y] [IsOrderedAddMonoid Y] in
theorem sign_apply (P : Y →L[ℝ] Y) (x : Y) : sign P x = P x - (x - P x) := rfl

variable {P Q : Y →L[ℝ] Y}

theorem sign_abs (hP : IsBandProjection P) (x : Y) : |sign P x| = |x| := hP.sign_abs x

theorem sign_norm [HasSolidNorm Y] (hP : IsBandProjection P) (x : Y) :
    ‖sign P x‖ = ‖x‖ := hP.sign_norm x

omit [IsOrderedAddMonoid Y] in
theorem sign_involutive (hP : IsBandProjection P) (x : Y) : sign P (sign P x) = x := by
  simp only [sign_apply, map_sub, hP.idem]
  abel

theorem sign_commute (hP : IsBandProjection P) (hQ : IsBandProjection Q) (x : Y) :
    sign P (Q x) = Q (sign P x) := by
  simp only [sign_apply, map_sub, hP.commute hQ]

theorem signs_commute (hP : IsBandProjection P) (hQ : IsBandProjection Q) (x : Y) :
    sign P (sign Q x) = sign Q (sign P x) := by
  rw [sign_apply Q, map_sub, map_sub, sign_commute hP hQ, sign_apply Q]

theorem sign_mul (hP : IsBandProjection P) (hQ : IsBandProjection Q) :
    ∃ R : Y →L[ℝ] Y, IsBandProjection R ∧ ∀ x, sign R x = sign P (sign Q x) := by
  let R := P.comp Q + (bandCompl P).comp (bandCompl Q)
  have hor (x : Y) : (P.comp Q) (((bandCompl P).comp (bandCompl Q)) x) = 0 := by
    change P (Q (bandCompl P (bandCompl Q x))) = 0
    rw [hQ.commute hP.compl, bandCompl_apply P, map_sub, hP.idem,
      sub_self]
  refine ⟨R, (hP.comp hQ).add (hP.compl.comp hQ.compl) hor, ?_⟩
  intro x
  simp only [sign_apply, R, add_apply, ContinuousLinearMap.comp_apply, bandCompl_apply, map_sub]
  abel

theorem sign_to_abs [PosSMulMono ℝ Y] [HasSolidNorm Y] (hc : IsDedekindComplete Y) (y : Y) :
    sign (principalProj hc y⁺) y = |y| := by
  rw [sign_apply, principalProj_posPart, ← posPart_add_negPart y]
  have he := posPart_sub_negPart y
  conv_lhs => rhs; lhs; rw [← he]
  abel

theorem sign_of_abs_eq [PosSMulMono ℝ Y] [HasSolidNorm Y] (hc : IsDedekindComplete Y)
    {x y : Y} (h : |x| = |y|) :
    ∃ R : Y →L[ℝ] Y, IsBandProjection R ∧ sign R x = y := by
  obtain ⟨R, hR, he⟩ := sign_mul (principalProj_is hc y⁺) (principalProj_is hc x⁺)
  refine ⟨R, hR, ?_⟩
  rw [he, sign_to_abs, h]
  exact (congrArg (sign (principalProj hc y⁺)) (sign_to_abs hc y).symm).trans
    (sign_involutive (principalProj_is hc y⁺) y)

end BL.Q3
