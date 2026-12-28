import Lean_Code.Dyadic.Reflexive.Defs

/-!
# Lifting a bounded interval to the predual

The upper part of a functional is the supremum of its values on the
order interval. This bounds a bidual functional by the norm of the
pullback through the auxiliary space. Hahn–Banach then supplies the lift.
-/

open Set
open scoped BL
noncomputable section

namespace BL.Q8

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem dominated_extension (A : X →ₗ[ℝ] H) (ξ : Dual X) (C : ℝ)
    (hb : ∀ f, ‖ξ f‖ ≤ C * ‖A f‖) : ∃ η : Dual H, ∀ f, η (A f) = ξ f := by
  obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he (y : A.range) : A (R y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hR y)
  have hc (y : A.range) : ‖ξ (R y)‖ ≤ C * ‖y‖ := by
    have hu : ‖ξ (R y)‖ ≤ C * ‖A (R y)‖ := hb _
    rw [he] at hu
    exact hu
  let F : StrongDual ℝ ↥A.range := (ξ.toLinearMap.comp R).mkContinuous C hc
  obtain ⟨η, hη, _⟩ := exists_extension_norm_eq A.range F
  refine ⟨η, ?_⟩
  intro f
  let y := A.rangeRestrict f
  have hk : A (R y - f) = 0 := by
    rw [map_sub, he]
    exact sub_self _
  have hu : ‖ξ (R y - f)‖ ≤ C * ‖A (R y - f)‖ := hb _
  rw [hk, norm_zero, mul_zero] at hu
  have heq : ξ (R y) = ξ f := sub_eq_zero.mp (by rw [← map_sub]; exact norm_le_zero_iff.mp hu)
  change η y.val = ξ f
  rw [hη]
  exact heq

/-- A bidual functional bounded by the adjoint seminorm factors through
the bidual of the domain. The adjoint range need not be closed. -/
theorem lift_of_adjoint_bound (J : H →L[ℝ] X) (hr : Reflexive H)
    (ξ : Bidual X) (C : ℝ) (hb : ∀ f : Dual X, ‖ξ f‖ ≤ C * ‖f.comp J‖) :
    ∃ x : X, incl X x = ξ := by
  let A : Dual X →ₗ[ℝ] Dual H := {
    toFun := fun f => f.comp J
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  obtain ⟨η, hη⟩ := dominated_extension A ξ C hb
  obtain ⟨z, hz⟩ := hr η
  refine ⟨J z, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  change incl H z (A f) = ξ f
  rw [hz, hη]

variable [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- It suffices that the image of one bounded ball be dense in the
positive interval. The operator itself need not preserve order. -/
theorem intervalLift_of_dense {w : X} (J : H →L[ℝ] X) (hr : Reflexive H)
    (C : ℝ) (_hC : 0 ≤ C) (h : Icc 0 w ⊆ closure (J '' Metric.closedBall 0 C)) :
    IntervalLift w := by
  intro ξ hξ hξw
  have hw : 0 ≤ w := (incl_nonneg _).mp (hξ.trans hξw)
  have hpos (f : Dual X) : ξ f ≤ C * ‖f.comp J‖ := by
    have hup : f⁺ w ≤ C * ‖f.comp J‖ := by
      rw [dual_posPart_apply _ hw]
      apply csSup_le (s := f '' Icc 0 w) ⟨f 0, 0, ⟨le_rfl, hw⟩, rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      have hc : IsClosed {y : X | f y ≤ C * ‖f.comp J‖} :=
        isClosed_le f.continuous continuous_const
      refine closure_minimal ?_ hc (h hx)
      rintro _ ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      change f (J z) ≤ _
      rw [mul_comm C]
      exact (Real.le_norm_self _).trans ((f.comp J).le_opNorm_of_le hz)
    exact ((dual_mono_iff.mpr hξ) (le_posPart f)).trans
      ((hξw _ (posPart_nonneg f)).trans hup)
  apply lift_of_adjoint_bound J hr ξ C
  intro f
  rw [Real.norm_eq_abs, abs_le']
  refine ⟨hpos f, ?_⟩
  have he : (-f).comp J = -(f.comp J) := rfl
  simpa only [map_neg, he, norm_neg] using hpos (-f)

/-- An exact bounded lift is a special case of the dense interval hypothesis. -/
theorem intervalLift_of_ball {w : X} (J : H →L[ℝ] X) (hr : Reflexive H)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x : X, 0 ≤ x → x ≤ w → ∃ z, ‖z‖ ≤ C ∧ J z = x) : IntervalLift w := by
  apply intervalLift_of_dense J hr C hC
  intro x hx
  obtain ⟨z, hz, he⟩ := h x hx.1 hx.2
  exact subset_closure ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right], he⟩

/-- A dense image of the auxiliary order interval is enough. Its norm
bound follows from solidity in the domain. -/
theorem intervalLift_of_interval [Lattice H] [IsOrderedAddMonoid H] [HasSolidNorm H]
    {w : X} {b : H} (J : H →L[ℝ] X) (hr : Reflexive H)
    (h : Icc 0 w ⊆ closure (J '' Icc 0 b)) : IntervalLift w := by
  apply intervalLift_of_dense J hr ‖b‖ (norm_nonneg _)
  apply h.trans
  apply closure_mono
  apply Set.image_mono
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg hy.1).le.trans (hy.2.trans (le_abs_self _)))

end BL.Q8
