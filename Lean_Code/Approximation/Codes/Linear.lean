import Lean_Code.Approximation.Codes.Counting

/-! # Finite binary duality and surjective tests -/

namespace BL.A1.Binary
open Finset
noncomputable section

variable {m r : ℕ}

theorem point_exists {x : Bits m} (hx : x ≠ 0) : ∃ i, x i = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact ⟨i,bit_one _ hi⟩

/-- Apply the specified list of linear forms to a point. -/
def forms (b : Fin r → Bits m) : Bits m →ₗ[ZMod 2] Bits r where
  toFun x i := b i ⬝ᵥ x
  map_add' x y := funext fun i => dotProduct_add (b i) x y
  map_smul' c x := funext fun i => dotProduct_smul c (b i) x

/-- Apply a variable list of forms at one fixed vector. -/
def testForms (r : ℕ) (x : Bits m) :
    (Fin r → Bits m) →ₗ[ZMod 2] Bits r where
  toFun b := forms b x
  map_add' b c := funext fun i => add_dotProduct (b i) (c i) x
  map_smul' c b := funext fun i => smul_dotProduct c (b i) x

theorem testForms_onto (r : ℕ) {x : Bits m} (hx : x ≠ 0) :
    Function.Surjective (testForms r x) := by
  obtain ⟨i,hi⟩ := point_exists hx
  intro y
  refine ⟨fun j => Pi.single i (y j), ?_⟩
  ext j
  change Pi.single i (y j) ⬝ᵥ x = y j
  rw [single_dotProduct, hi, mul_one]

/-- Every functional on the binary cube is the dot product with its values
at the coordinate vectors. -/
theorem dot_form (F : Bits m →ₗ[ZMod 2] ZMod 2) (x : Bits m) :
    (fun i => F (Pi.single i 1)) ⬝ᵥ x = F x := by
  have he : ∑ i, x i • (Pi.single i 1 : Bits m) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = F (∑ i, x i • (Pi.single i 1 : Bits m)) := by
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]
    _ = _ := by rw [he]

/-- Transposition in the dot product identification with the dual. -/
def transpose (A : Bits m →ₗ[ZMod 2] Bits r) : Bits r →ₗ[ZMod 2] Bits m :=
  forms (fun i => A (Pi.single i 1))

theorem transpose_dot (A : Bits m →ₗ[ZMod 2] Bits r) (y : Bits m) (x : Bits r) :
    A y ⬝ᵥ x = y ⬝ᵥ transpose A x := by
  let F : Bits m →ₗ[ZMod 2] ZMod 2 := {
    toFun z := A z ⬝ᵥ x
    map_add' u v := by rw [map_add, add_dotProduct]
    map_smul' c z := by rw [map_smul, smul_dotProduct]; rfl }
  rw [dotProduct_comm y]
  exact (dot_form F y).symm

theorem transpose_forms_single (b : Fin r → Bits m) (i : Fin r) :
    transpose (forms b) (Pi.single i 1) = b i := by
  ext j
  change (forms b (Pi.single j 1)) ⬝ᵥ Pi.single i 1 = b i j
  rw [dotProduct_single_one]
  exact dotProduct_single_one (b i) j

private theorem onto_by_dual {X Y : Type} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup Y] [Module (ZMod 2) Y] (A : X →ₗ[ZMod 2] Y)
    (h : ∀ F : Y →ₗ[ZMod 2] ZMod 2, (∀ x, F (A x) = 0) → F = 0) :
    Function.Surjective A := by
  apply LinearMap.dualMap_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro F hF
  exact h F (fun x => DFunLike.congr_fun hF x)

theorem transpose_onto (A : Bits m →ₗ[ZMod 2] Bits r) (hA : Function.Injective A) :
    Function.Surjective (transpose A) := by
  apply onto_by_dual
  intro F hF
  let y : Bits m := fun i => F (Pi.single i 1)
  have hy : A y = 0 := by
    apply dotProduct_eq_zero
    intro x
    rw [transpose_dot]
    exact (dot_form F _).trans (hF x)
  have hy' : y = 0 := hA (hy.trans (map_zero A).symm)
  exact LinearMap.ext fun x => (dot_form F x).symm.trans (by
    change y ⬝ᵥ x = 0
    rw [hy', zero_dotProduct])

/-- Injectivity of a sum of the two dual maps gives joint surjectivity. -/
theorem pair_onto (A B : Bits m →ₗ[ZMod 2] Bits r)
    (h : ∀ y z : Bits m, A y + B z = 0 → y = 0 ∧ z = 0) :
    Function.Surjective fun x => (transpose A x, transpose B x) := by
  apply onto_by_dual ((transpose A).prod (transpose B))
  intro F hF
  let F₁ := F.comp (LinearMap.inl (ZMod 2) _ _)
  let F₂ := F.comp (LinearMap.inr (ZMod 2) _ _)
  let y : Bits m := fun i => F₁ (Pi.single i 1)
  let z : Bits m := fun i => F₂ (Pi.single i 1)
  have hrep (a b : Bits m) : F (a,b) = y ⬝ᵥ a + z ⬝ᵥ b := by
    have hsplit : (a,b) = (a,0) + (0,b) := by simp
    rw [hsplit, map_add]
    exact congrArg₂ (· + ·) (dot_form F₁ a).symm (dot_form F₂ b).symm
  have hz : A y + B z = 0 := by
    apply dotProduct_eq_zero
    intro x
    rw [add_dotProduct, transpose_dot, transpose_dot, ← hrep]
    exact hF x
  obtain ⟨h₁,h₂⟩ := h y z hz
  apply LinearMap.ext
  rintro ⟨a,b⟩
  rw [hrep, h₁, h₂, zero_dotProduct, zero_dotProduct, zero_add]
  rfl

end
end BL.A1.Binary
