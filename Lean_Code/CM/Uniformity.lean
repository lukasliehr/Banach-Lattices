import Lean_Code.CM.Basic

/-! # From equal K-functionals to failure of uniformity

These conversions use the quantitative clauses in the public statement.
The cost is the maximum of the two operator norms, with arbitrary signs.
-/

open Set
namespace BL.CM

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : X →L[ℝ] Y)

theorem k_decompositions (t : ℝ) (x : Y) :
    K ι t x = sInf {c : ℝ | ∃ (u : X) (v : Y), x = ι u + v ∧ c = ‖u‖ + t * ‖v‖} := by
  apply congrArg sInf
  ext c
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,x-ι u,(add_sub_cancel ..).symm,rfl⟩
  · rintro ⟨u,v,rfl,rfl⟩
    exact ⟨u,by simp only [add_sub_cancel_left]⟩

/-- A single bound on the realizing operator for every dominated output and input. -/
def IsUniform : Prop :=
  ∃ C : ℝ, ∀ x y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) →
    ∃ U V, Sends ι x y U V ∧ max ‖U‖ ‖V‖ ≤ C

/-- The lower bound asserts nonuniformity even with equality in the tests.
The admissible set in each infimum is nonempty. -/
theorem nonuniform
    (hc : ∀ x y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) → ∃ U V, Sends ι x y U V)
    (hl : ∀ m : ℕ, 1 ≤ m → ∃ x y,
      (∀ t : ℝ, 0 < t → K ι t y = K ι t x) ∧
      ∀ U V, Sends ι x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖) :
    ¬ IsUniform ι ∧ ∀ m : ℕ, 1 ≤ m → ∃ x y,
      (∀ t : ℝ, 0 < t → K ι t y = K ι t x) ∧
      (m : ℝ) / 100 ≤ sInf {c : ℝ | ∃ U V, Sends ι x y U V ∧ max ‖U‖ ‖V‖ = c} := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (max (100*C) 0)
    have hp : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
    have hm' : 0 < m := by exact_mod_cast hp
    obtain ⟨x,y,hk,hh⟩ := hl m hm'
    obtain ⟨U,V,hs,hu⟩ := hC x y (fun t ht => (hk t ht).le)
    linarith [(le_max_left _ _).trans_lt hm,hh U V hs]
  · intro m hm
    obtain ⟨x,y,hk,hh⟩ := hl m hm
    obtain ⟨U,V,hs⟩ := hc x y (fun t ht => (hk t ht).le)
    refine ⟨x,y,hk,le_csInf ⟨_,U,V,hs,rfl⟩ ?_⟩
    rintro _ ⟨A,B,hAB,rfl⟩
    exact hh A B hAB

end BL.CM
