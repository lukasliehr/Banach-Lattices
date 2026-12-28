import Lean_Code.AM.Sum.Defs

/-! # The coordinatewise Banach lattice structure on a c₀ sum -/

open Filter Topology
open scoped ENNReal
noncomputable section

namespace BL.Q1.C0

variable (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    [∀ n, Lattice (E n)] [∀ n, IsOrderedAddMonoid (E n)] [∀ n, HasSolidNorm (E n)]

/-- A tuple whose norms are dominated by the sum of two c₀ tuples
is again in the space. -/
private def dominated (x y : C0 E) (z : ∀ n, E n)
    (h : ∀ n, ‖z n‖ ≤ ‖x.val n‖ + ‖y.val n‖) : C0 E :=
  ⟨⟨z, ((lp.memℓp x.val).norm.add (lp.memℓp y.val).norm).mono h⟩, by
    refine squeeze_zero (fun _ => norm_nonneg _) h ?_
    have ht := (tendsto E x).add (tendsto E y)
    rw [zero_add] at ht
    exact ht⟩

instance lattice : Lattice (C0 E) where
  le x y := ∀ n, x.val n ≤ y.val n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g n := (h n).trans (g n)
  le_antisymm x y h g := ext E (fun n => le_antisymm (h n) (g n))
  sup x y := dominated E x y (fun n => x.val n ⊔ y.val n)
    (fun n => norm_sup_le_add (x.val n) (y.val n))
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h g n := sup_le (h n) (g n)
  inf x y := dominated E x y (fun n => x.val n ⊓ y.val n)
    (fun n => norm_inf_le_add (x.val n) (y.val n))
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h g n := le_inf (h n) (g n)

instance ordered : IsOrderedAddMonoid (C0 E) where
  add_le_add_left _ _ h c n := add_le_add_left (h n) (c.val n)
  add_le_add_right _ _ h c n := add_le_add_right (h n) (c.val n)

instance positive [∀ n, PosSMulMono ℝ (E n)] : PosSMulMono ℝ (C0 E) where
  smul_le_smul_of_nonneg_left _ hr _ _ h n := smul_le_smul_of_nonneg_left (h n) hr

instance solid : HasSolidNorm (C0 E) where
  solid := by
    intro x y h
    change ‖x.val‖ ≤ ‖y.val‖
    exact lp.norm_mono ENNReal.top_ne_zero fun i =>
      norm_le_norm_of_abs_le_abs (show |x.val i| ≤ |y.val i| from h i)

@[simp] theorem proj_abs (n : ℕ) (x : C0 E) : proj E n |x| = |proj E n x| := rfl

end BL.Q1.C0
