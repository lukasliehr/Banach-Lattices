import Lean_Code.Free.Universal.Generated

/-! # The norm-preserving homomorphism extending a given operator -/

open scoped ENNReal

noncomputable section

namespace BL.F1
universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict the coordinate map of a test to a closed lattice hull. -/
def coordinate (g : E →ₗᵢ[ℝ] Ambient.{u,v} E) (i : Test.{u,v} E) :
    ↥(closedHull g) →L[ℝ] i.Space :=
  (lp.evalCLM ℝ (fun j : Test.{u,v} E => j.Space) ∞ i).comp (closedHull g).subtypeL

@[simp] theorem coordinate_apply (g : E →ₗᵢ[ℝ] Ambient.{u,v} E) (i : Test.{u,v} E)
    (z : closedHull g) : coordinate g i z = z.val i := rfl

theorem norm_coordinate_le (g : E →ₗᵢ[ℝ] Ambient.{u,v} E) (i : Test.{u,v} E) :
    ‖coordinate g i‖ ≤ 1 := by
  apply (coordinate g i).opNorm_le_bound zero_le_one
  intro z
  rw [one_mul]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero z.val i

variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]

/-- Positive scalar multiples preserve modulus, also for a partial order. -/
theorem smul_modulus {r : ℝ} (hr : 0 ≤ r) (y : Y) : r • |y| = |r • y| := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp
  have he := (OrderIso.smulRight h).map_sup y (-y)
  rw [OrderIso.smulRight_apply, OrderIso.smulRight_apply, OrderIso.smulRight_apply,
    smul_neg] at he
  exact he

variable [CompleteSpace Y] [HasSolidNorm Y]

/-- The normalized operator is an admissible test even for a zero operator. -/
def normalize (T : E →L[ℝ] Y) : Test.{u,v} E where
  Space := Y
  op := ‖T‖⁻¹ • T
  bound := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_le_one

section Hull
variable (g : E →ₗᵢ[ℝ] Ambient.{u,v} E)

/-- Multiply the coordinate projection by the operator norm. -/
def liftOnHull (T : E →L[ℝ] Y) : ↥(closedHull g) →L[ℝ] Y :=
  ‖T‖ • coordinate g (normalize T)

theorem liftOnHull_abs (T : E →L[ℝ] Y) (z : closedHull g) :
    liftOnHull g T |z| = |liftOnHull g T z| :=
  smul_modulus (norm_nonneg T) (coordinate g (normalize T) z)

theorem norm_liftOnHull_le (T : E →L[ℝ] Y) : ‖liftOnHull g T‖ ≤ ‖T‖ := by
  apply (liftOnHull g T).opNorm_le_bound (norm_nonneg T)
  intro z
  change ‖‖T‖ • coordinate g (normalize T) z‖ ≤ ‖T‖ * ‖z‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg T)]
  exact mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm ENNReal.top_ne_zero z.val (normalize T)) (norm_nonneg T)

theorem liftOnHull_eval (T : E →L[ℝ] Y) (x : E)
    (h : g x (normalize T) = (normalize T).op x) : liftOnHull g T (intoHull g x) = T x := by
  have he : ‖T‖ • g x (normalize T) = ‖T‖ • (normalize T).op x := congrArg (‖T‖ • ·) h
  refine he.trans ?_
  change ‖T‖ • ‖T‖⁻¹ • T x = T x
  by_cases ht : T = 0
  · simp [ht]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr ht) _

end Hull

/-- The lattice homomorphism extending `T`. -/
def extend (T : E →L[ℝ] Y) : Free.{u,v} E →L[ℝ] Y :=
  liftOnHull (sampleIsometry E) T

@[simp] theorem extend_delta (T : E →L[ℝ] Y) (x : E) :
    extend T (delta E x) = T x :=
  liftOnHull_eval (sampleIsometry E) T x rfl

@[simp] theorem extend_abs (T : E →L[ℝ] Y) (z : Free.{u,v} E) :
    extend T |z| = |extend T z| :=
  liftOnHull_abs (sampleIsometry E) T z

@[simp] theorem norm_extend (T : E →L[ℝ] Y) : ‖extend T‖ = ‖T‖ := by
  apply le_antisymm (norm_liftOnHull_le (sampleIsometry E) T)
  apply T.opNorm_le_bound (norm_nonneg (extend T))
  intro x
  simpa only [extend_delta, LinearIsometry.norm_map] using (extend T).le_opNorm (delta E x)

/-- Every lattice homomorphism agreeing with `T` on the generators is
this extension. No norm bound is imposed on the competing homomorphism. -/
theorem extend_unique (T : E →L[ℝ] Y) (V : Free.{u,v} E →L[ℝ] Y)
    (habs : ∀ z, V |z| = |V z|) (hgen : ∀ x, V (delta E x) = T x) :
    V = extend T :=
  hom_ext habs (extend_abs T) fun x => (hgen x).trans (extend_delta T x).symm

end BL.F1
