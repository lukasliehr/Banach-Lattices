import Lean_Code.Free.Universal.Property
import Lean_Code.Free.PConvex

/-!
# The product construction with a convexity restriction

Keep the same product as for the ordinary free lattice. At the coordinates
whose target fails the required inequality, every generator has value zero.
This persists throughout the closed sublattice and lets the ordinary and
convex constructions share their linear, order, and closure arguments.
-/

open scoped ENNReal
noncomputable section

namespace BL.F1
universe u v

namespace Convex

/-- Scalar-valued tests in any universe, using the one-point space. -/
private def pointEquiv : C(PUnit.{u+1}, ℝ) ≃ₗᵢ[ℝ] ℝ where
  toFun f := f PUnit.unit
  invFun x := ContinuousMap.const _ x
  left_inv f := by ext t; cases t; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    refine le_antisymm (f.norm_coe_le_norm _) ?_
    apply (ContinuousMap.norm_le f (norm_nonneg _)).mpr
    intro t
    cases t
    exact le_rfl

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pConvex_point : PConvex p C(PUnit.{u+1}, ℝ) :=
  pConvex_of_embedding pointEquiv.toLinearIsometry (fun _ => rfl) (pConvex_real p)

/-- The retained test at a coordinate, or zero at an unused coordinate. -/
def selected (i : Test.{u,u} E) : E →L[ℝ] i.Space := by
  classical
  exact if PConvex p i.Space then i.op else 0

theorem selected_eq (i : Test.{u,u} E) (hi : PConvex p i.Space) :
    selected p i = i.op := by simp [selected, hi]

theorem selected_zero (i : Test.{u,u} E) (hi : ¬ PConvex p i.Space) :
    selected p i = 0 := by simp [selected, hi]

theorem selected_le (i : Test.{u,u} E) (x : E) : ‖selected p i x‖ ≤ ‖x‖ := by
  by_cases hi : PConvex p i.Space
  · rw [selected_eq p i hi]
    simpa only [one_mul] using i.op.le_of_opNorm_le i.bound x
  · simp [selected_zero p i hi]

/-- Evaluation on the selected tests. -/
def sampleMap (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] Ambient.{u,u} E where
  toFun x := ⟨fun i => selected p i x, memℓp_infty <| by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact selected_le p i x⟩
  map_add' x y := lp.ext (funext fun i => map_add (selected p i) x y)
  map_smul' c x := lp.ext (funext fun i => map_smul (selected p i) c x)

theorem norm_sampleMap (x : E) : ‖sampleMap p E x‖ = ‖x‖ := by
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (norm_nonneg x) (fun i => selected_le p i x)
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ x
  let e := pointEquiv.{u}
  let T := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp f
  have ht : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro y
    change ‖e.symm (f y)‖ ≤ _
    rw [e.symm.norm_map]
    exact f.le_of_opNorm_le hf y
  let i : Test.{u,u} E := { Space := C(PUnit.{u+1}, ℝ), op := T, bound := ht }
  have hi : PConvex p i.Space := pConvex_point.{u} p
  have hlo : ‖selected p i x‖ ≤ ‖sampleMap p E x‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero (sampleMap p E x) i
  rw [selected_eq p i hi] at hlo
  change ‖e.symm (f x)‖ ≤ _ at hlo
  simpa [hfx] using hlo

def samples (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗᵢ[ℝ] Ambient.{u,u} E :=
  ⟨sampleMap p E, norm_sampleMap p⟩

end Convex

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The free Banach lattice with constant-one `p`-convexity, including
the exponent infinity. -/
abbrev FreeP (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(closedHull (Convex.samples p E))

/-- The canonical linear isometry into the free convex lattice. -/
def deltaP (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗᵢ[ℝ] FreeP p E :=
  intoHull (Convex.samples p E)

theorem generatedP (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Generates (deltaP p E) :=
  generates_hull (Convex.samples p E)

namespace Convex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp] theorem coordinate_delta (i : Test.{u,u} E) (x : E) :
    coordinate (samples p E) i (deltaP p E x) = selected p i x := rfl

theorem unused_coordinate (i : Test.{u,u} E) (hi : ¬ PConvex p i.Space) (z : FreeP p E) :
    coordinate (samples p E) i z = 0 := by
  let A := coordinate (samples p E) i
  have he : A = 0 := by
    apply (generatedP p E).hom_ext (A := A) (B := 0)
    · exact fun _ => rfl
    · simp
    · intro x
      rw [zero_apply]
      change selected p i x = 0
      rw [selected_zero p i hi, zero_apply]
  exact DFunLike.congr_fun he z

end Convex

/-- Each finite lattice test is bounded in every active component. The
inactive components vanish. Taking the supremum yields the same bound in
the product norm. -/
theorem pConvex_free (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PConvex p (FreeP p E) := by
  intro n k hk v a h
  let M := ‖WithLp.toLp p (fun i => ‖v i‖)‖
  let z : FreeP p E := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
    (fun j => |∑ i, a j i • v i|)
  change ‖z.val‖ ≤ M
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro i
  let A := coordinate (Convex.samples p E) i
  change ‖A z‖ ≤ M
  by_cases hi : PConvex p i.Space
  · have hs (x y : FreeP p E) : A (x ⊔ y) = A x ⊔ A y := rfl
    have ha (x : FreeP p E) : A |x| = |A x| := rfl
    have hbound : ‖A z‖ ≤ ‖WithLp.toLp p (fun l => ‖A (v l)‖)‖ := by
      unfold z
      rw [Finset.apply_sup'_eq_sup'_comp _ A hs]
      simpa only [Function.comp_def, map_sum, map_smul, ha] using
        hi n k hk (fun l => A (v l)) a h
    apply hbound.trans
    apply scalar_mono p
    intro l
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (v l).val i
  · have he : A z = 0 := Convex.unused_coordinate p i hi z
    rw [he, norm_zero]
    exact norm_nonneg _

end BL.F1
