import Mathlib

/-! # Euclidean coordinates with the pointwise order -/

open scoped RealInnerProductSpace
noncomputable section

namespace BL.Q1.Model

abbrev E (Ω : Type) := EuclideanSpace ℝ Ω

variable {Ω : Type}

scoped instance euclideanLattice (Ω : Type) : Lattice (E Ω) :=
  (WithLp.equiv 2 (Ω → ℝ)).lattice

scoped instance euclideanOrdered (Ω : Type) : IsOrderedAddMonoid (E Ω) where
  add_le_add_left x y h z := by
    change x.ofLp ≤ y.ofLp at h
    change x.ofLp + z.ofLp ≤ y.ofLp + z.ofLp
    exact add_le_add_left h _

scoped instance euclideanPositive (Ω : Type) : PosSMulMono ℝ (E Ω) where
  smul_le_smul_of_nonneg_left := by
    intro c hc x y h
    change x.ofLp ≤ y.ofLp at h
    change c • x.ofLp ≤ c • y.ofLp
    exact smul_le_smul_of_nonneg_left h hc

lemma euclidean_abs (x : E Ω) (w : Ω) : |x| w = |x w| := rfl

scoped instance euclideanSolid (Ω : Type) [Fintype Ω] : HasSolidNorm (E Ω) where
  solid := by
    intro x y h
    change |x.ofLp| ≤ |y.ofLp| at h
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => ?_))
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

scoped instance piSolid (ι : Type) [Fintype ι] (Ω : Type) [Fintype Ω] :
    HasSolidNorm (ι → E Ω) where
  solid := by
    intro x y h
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (norm_le_norm_of_abs_le_abs (show |x i| ≤ |y i| from h i)).trans
      (norm_le_pi_norm y i)

def permute (e : Equiv.Perm Ω) : E Ω →ₗ[ℝ] E Ω where
  toFun x := WithLp.toLp 2 (fun w => x (e w))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permute_apply (e : Equiv.Perm Ω) (x : E Ω) (w : Ω) :
    permute e x w = x (e w) := rfl

theorem permute_abs (e : Equiv.Perm Ω) (x : E Ω) :
    permute e |x| = |permute e x| := by
  apply PiLp.ext
  intro i
  rfl

theorem permute_inner [Fintype Ω] (e : Equiv.Perm Ω) (x y : E Ω) :
    ⟪permute e x, permute e y⟫ = ⟪x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp e (fun w => ⟪x w, y w⟫)

end BL.Q1.Model
