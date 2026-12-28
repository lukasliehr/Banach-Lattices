import Lean_Code.Core.Order

/-!
# The product of Banach lattice tests

The target universe is independent of the universe of the generators.
A test carries both its space and a contraction. The bounded product has
pointwise order and the supremum norm of the component norms.
-/

open scoped ENNReal

noncomputable section

namespace BL.F1
universe u v

/-- All Banach lattice targets and all contractions into them. -/
structure Test (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Space : Type v
  [group : NormedAddCommGroup Space]
  [linear : NormedSpace ℝ Space]
  [complete : CompleteSpace Space]
  [lattice : Lattice Space]
  [ordered : IsOrderedAddMonoid Space]
  [positive : PosSMulMono ℝ Space]
  [solid : HasSolidNorm Space]
  op : E →L[ℝ] Space
  bound : ‖op‖ ≤ 1

attribute [instance] Test.group Test.linear Test.complete Test.lattice Test.ordered
  Test.positive Test.solid

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly bounded families with a value at each test. -/
abbrev Ambient := ↥(lp (fun i : Test.{u,v} E => i.Space) ∞)

variable {E}

private def productSup (x y : Ambient.{u,v} E) : Ambient.{u,v} E :=
  ⟨fun i => x i ⊔ y i, memℓp_infty <| by
    refine ⟨‖x‖ + ‖y‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (norm_sup_le_add (x i) (y i)).trans <|
      add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero y i)⟩

private def productInf (x y : Ambient.{u,v} E) : Ambient.{u,v} E :=
  ⟨fun i => x i ⊓ y i, memℓp_infty <| by
    refine ⟨‖x‖ + ‖y‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (norm_inf_le_add (x i) (y i)).trans <|
      add_le_add (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero y i)⟩

instance ambientLattice : Lattice (Ambient.{u,v} E) where
  le x y := ∀ i, x i ≤ y i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g i := (h i).trans (g i)
  le_antisymm _ _ h g := lp.ext (funext fun i => le_antisymm (h i) (g i))
  sup := productSup
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h g i := sup_le (h i) (g i)
  inf := productInf
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h g i := le_inf (h i) (g i)

instance ambientOrdered : IsOrderedAddMonoid (Ambient.{u,v} E) where
  add_le_add_left _ _ h c i := add_le_add_left (h i) (c i)
  add_le_add_right _ _ h c i := add_le_add_right (h i) (c i)

instance ambientPositive : PosSMulMono ℝ (Ambient.{u,v} E) where
  smul_le_smul_of_nonneg_left _ hr _ _ h i := smul_le_smul_of_nonneg_left (h i) hr

instance ambientSolid : HasSolidNorm (Ambient.{u,v} E) where
  solid := by
    intro x y h
    apply lp.norm_mono ENNReal.top_ne_zero
    exact fun i => norm_le_norm_of_abs_le_abs (show |x i| ≤ |y i| from h i)

@[simp] theorem ambient_abs (x : Ambient.{u,v} E) (i : Test.{u,v} E) :
    (|x| : Ambient.{u,v} E) i = |x i| := rfl

/-- Send a vector to its value under each test. -/
def sample (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] Ambient.{u,v} E where
  toFun x := ⟨fun i => i.op x, memℓp_infty <| by
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa only [one_mul] using i.op.le_of_opNorm_le i.bound x⟩
  map_add' x y := lp.ext (funext fun i => map_add i.op x y)
  map_smul' c x := lp.ext (funext fun i => map_smul i.op c x)

@[simp] theorem sample_apply (x : E) (i : Test.{u,v} E) :
    sample E x i = i.op x := rfl

private def scalarOp (f : E →L[ℝ] ℝ) : E →L[ℝ] C(PUnit.{v+1}, ℝ) where
  toFun x := ContinuousMap.const _ (f x)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp
  cont := by fun_prop

private theorem scalarOp_bound (f : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) :
    ‖scalarOp.{u,v} f‖ ≤ 1 := by
  apply (scalarOp.{u,v} f).opNorm_le_bound zero_le_one
  intro x
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  exact fun _ => f.le_of_opNorm_le hf x

/-- Scalar norming functionals are tested as constant functions on a
one-point compact space in the target universe. -/
theorem norm_sample (x : E) : ‖sample.{u,v} E x‖ = ‖x‖ := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro i
    simpa only [one_mul, sample_apply] using i.op.le_of_opNorm_le i.bound x
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ x
  let i : Test.{u,v} E := {
    Space := C(PUnit.{v+1}, ℝ)
    op := scalarOp f
    bound := scalarOp_bound f hf }
  have hlo : ‖f x‖ ≤ ‖sample E x i‖ := (scalarOp.{u,v} f x).norm_coe_le_norm PUnit.unit
  have h := hlo.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (sample E x) i)
  simpa [hfx] using h

end BL.F1
