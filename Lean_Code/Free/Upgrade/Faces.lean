import Lean_Code.Free.Upgrade.Compact
import Lean_Code.Free.Upgrade.Terms

/-!
# Splitting terms into faces

For one variable split a term into its value with this variable zeroed
and the difference from that value. Iteration over the finite support
gives a linear decomposition into terms which vanish if any of their
active inputs is zero. Such a term is bounded in modulus by a multiple
of *each* active input on a positive family.
-/

open Set

noncomputable section

namespace BL.F1.Upgrade

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

/-- The family for a term and its active variables. Unsupported choices
of active variables give the empty family. -/
def face (H : Set X) (j : Term × Finset ℕ) : Set X :=
  {z | j.1.Uses X j.2 ∧ j.1.Vanishes X j.2 ∧
    ∃ x : ℕ → X, (∀ i, x i ∈ H) ∧ j.1.eval x = z}

/-- The variables in s already have the vanishing property, while u
lists the ones still to be processed. -/
private theorem mem_of_faces (H : Set X) (M : Submodule ℝ X)
    (hM : ∀ j, face H j ⊆ M)
    (x : ℕ → X) (hx : ∀ i, x i ∈ H)
    (u : Finset ℕ) (p : Term) (s : Finset ℕ)
    (hu : p.Uses X (u ∪ s)) (hv : p.Vanishes X s) :
    p.eval x ∈ M := by
  induction u using Finset.induction_on generalizing s p with
  | empty =>
    rw [Finset.empty_union] at hu
    exact hM (p, s) ⟨hu, hv, x, hx, rfl⟩
  | @insert a u _ ih =>
    rw [Finset.insert_union] at hu
    have hu₀ : (p.erase a).Uses X (u ∪ s) := by
      intro y z h
      rw [Term.eval_erase, Term.eval_erase]
      apply hu
      intro i hi
      by_cases hia : i = a
      · simp [hia]
      · rw [Function.update_of_ne hia, Function.update_of_ne hia]
        exact h i ((Finset.mem_insert.mp hi).resolve_left hia)
    have hv₀ : (p.erase a).Vanishes X s := by
      intro y i hi hy
      rw [Term.eval_erase]
      apply hv _ i hi
      by_cases hia : i = a
      · simp [hia]
      · rwa [Function.update_of_ne hia]
    have hu₁ : (p.diff a).Uses X (u ∪ insert a s) := by
      rw [Finset.union_insert]
      intro y z h
      have h' := hu₀ y z (fun i hi => h i (Finset.mem_insert_of_mem hi))
      rw [Term.eval_erase, Term.eval_erase] at h'
      rw [Term.eval_diff, Term.eval_diff, hu y z h, h']
    have hv₁ : (p.diff a).Vanishes X (insert a s) := by
      intro y i hi hy
      rw [Term.eval_diff]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · have he : Function.update y i 0 = y := by
          exact hy ▸ Function.update_eq_self i y
        rw [he, sub_self]
      · have h' := hv₀ y i hi hy
        rw [Term.eval_erase] at h'
        rw [hv y i hi hy, h', sub_zero]
    have h₀ := ih (p.erase a) s hu₀ hv₀
    have h₁ := ih (p.diff a) (insert a s) hu₁ hv₁
    rw [Term.eval_erase] at h₀
    rw [Term.eval_diff] at h₁
    simpa only [sub_add_cancel] using M.add_mem h₁ h₀

/-- All rational term values belong to the algebraic span of the faces. -/
theorem values_subset_span (H : Set X) :
    Term.values H ⊆ (Submodule.span ℝ (⋃ j, face H j) : Set X) := by
  rintro _ ⟨p, x, hx, rfl⟩
  obtain ⟨u, hu⟩ := p.finite_support (X := X)
  refine mem_of_faces H _ (fun j _ hz => Submodule.subset_span (mem_iUnion.mpr ⟨j, hz⟩))
    x hx u p ∅ ?_ ?_
  · simpa only [Finset.union_empty] using hu
  · intro _ _ hi
    simp at hi

variable [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- A face has weakly null values off finite sets. Only the finitely many
active variables are used when counting the possible values. -/
theorem face_null {H : Set X} (hp : ∀ x ∈ H, 0 ≤ x) (hH : OffFinite H)
    (j : Term × Finset ℕ) : OffFinite (face H j) := by
  classical
  obtain ⟨p, s⟩ := j
  intro f ε hε
  obtain ⟨g, hg⟩ := majorant f
  obtain ⟨C, hC, hbound⟩ := p.coordinate_bound (X := X)
  let E := {z : X | z ∈ H ∧ ε / (C + 1) ≤ |g z|}
  have hE : E.Finite := hH g _ (by positivity)
  let _ := hE.to_subtype
  let extend (a : s → E) (i : ℕ) := if hi : i ∈ s then (a ⟨i, hi⟩).val else (0 : X)
  apply (Set.finite_range (fun a : s → E => p.eval (extend a))).subset
  rintro _ ⟨⟨hu, hv, x, hx, rfl⟩, hfx⟩
  have hm (i : ℕ) (hi : i ∈ s) : x i ∈ E := by
    have hb := hbound i x (Function.update x i 0)
      (fun j hj => (Function.update_of_ne hj _ _).symm)
    have hz : p.eval (Function.update x i 0) = 0 :=
      hv _ i hi (Function.update_self _ _ _)
    rw [hz, sub_zero, Function.update_self, sub_zero, abs_of_nonneg (hp _ (hx i))] at hb
    have hl := hg _ _ hb
    rw [map_smul, smul_eq_mul] at hl
    refine ⟨hx i, (div_le_iff₀ (by positivity : 0 < C + 1)).mpr ?_⟩
    rw [mul_comm]
    exact (hfx.trans hl).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hC).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)))
  let a : s → E := fun i => ⟨x i, hm i i.property⟩
  refine ⟨a, hu (extend a) x ?_⟩
  intro i hi
  simp [extend, hi, a]

end BL.F1.Upgrade
