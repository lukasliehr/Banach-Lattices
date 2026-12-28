import Lean_Code.AM.Blocks.Defs

/-!
# A lattice of sequences with finitely many active profiles

A vector agrees on the tail of each label with some member of the finite
profile submodule. Outside a finite family of labels it is eventually zero.
These conditions are stable under linear operations and modulus, and the
norm closure therefore gives the required Banach lattice.
-/

open Filter BoundedContinuousFunction
noncomputable section

namespace BL.Q1.Profile

abbrev Label := BL.Q5.Branch

/-- Finite data needed to pass from the individual blocks to the sequence
space. The constants for both factors are retained. -/
structure Data (N : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] where
  J : V N →ₗ[ℝ] F
  B : F →ₗ[ℝ] V N
  H : Submodule ℝ ((Fin 3 × Fin N) → F)
  left : ∀ z, B (J z) = z
  jBound : ∀ z, ‖J z‖ ≤ Real.sqrt 2 * ‖z‖
  bBound : ∀ y, ‖B y‖ ≤ ‖y‖
  modulus : ∀ h ∈ H, |h| ∈ H
  forward : ∀ t, (fun sk => J (A sk.1 sk.2 t)) ∈ H
  backward : ∀ h ∈ H, ∃ t, ∀ sk : Fin 3 × Fin N, B (h sk) = A sk.1 sk.2 t

variable {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
variable (P : Patterns N) (D : Data N F)

/-- Along each label, only its own profile matters outside a finite set. -/
def profiles : Submodule ℝ (ℕ →ᵇ F) := by
  classical
  exact {
    carrier := {z |
      (∀ ξ : Label, ∃ h ∈ D.H, ∀ᶠ n in cofinite, n ∈ P.B ξ →
        z n = h (P.s ξ n, P.k ξ n)) ∧
      ∃ s : Finset Label, ∀ᶠ n in cofinite, (∀ ξ ∈ s, n ∉ P.B ξ) → z n = 0}
    zero_mem' := ⟨fun _ => ⟨0, D.H.zero_mem, Eventually.of_forall fun _ _ => rfl⟩,
      ∅, Eventually.of_forall fun _ _ => rfl⟩
    add_mem' := by
      rintro x y ⟨hx, s, hs⟩ ⟨hy, t, ht⟩
      constructor
      · intro ξ
        obtain ⟨f, hf, he⟩ := hx ξ
        obtain ⟨g, hg, he'⟩ := hy ξ
        refine ⟨f + g, D.H.add_mem hf hg, ?_⟩
        filter_upwards [he, he'] with n hn hn'
        intro h
        rw [BoundedContinuousFunction.add_apply, hn h, hn' h]
        rfl
      · refine ⟨s ∪ t, ?_⟩
        filter_upwards [hs, ht] with n hn hn'
        intro h
        rw [BoundedContinuousFunction.add_apply, hn (fun i hi => h i (Finset.mem_union_left _ hi)),
          hn' (fun i hi => h i (Finset.mem_union_right _ hi)), zero_add]
    smul_mem' := by
      rintro c x ⟨hx, s, hs⟩
      constructor
      · intro ξ
        obtain ⟨f, hf, he⟩ := hx ξ
        refine ⟨c • f, D.H.smul_mem c hf, ?_⟩
        filter_upwards [he] with n hn
        intro h
        rw [BoundedContinuousFunction.smul_apply, hn h]
        rfl
      · refine ⟨s, ?_⟩
        filter_upwards [hs] with n hn
        intro h
        rw [BoundedContinuousFunction.smul_apply, hn h, smul_zero] }

/-- The ambient norm is the supremum of the block norms. -/
def space : Submodule ℝ (ℕ →ᵇ F) := (profiles P D).topologicalClosure

abbrev Y := ↥(space P D)

theorem space_closed : IsClosed (space P D : Set (ℕ →ᵇ F)) :=
  (profiles P D).isClosed_topologicalClosure

instance complete [CompleteSpace F] : CompleteSpace (Y P D) :=
  IsClosed.completeSpace_coe (hs := space_closed P D)

variable [IsOrderedAddMonoid F] [HasSolidNorm F]

theorem profiles_abs {x : ℕ →ᵇ F} (hx : x ∈ profiles P D) : |x| ∈ profiles P D := by
  obtain ⟨h, s, hs⟩ := hx
  constructor
  · intro ξ
    obtain ⟨f, hf, he⟩ := h ξ
    refine ⟨|f|, D.modulus f hf, ?_⟩
    filter_upwards [he] with n hn
    intro hm
    change |x n| = |f (P.s ξ n, P.k ξ n)|
    rw [hn hm]
  · refine ⟨s, ?_⟩
    filter_upwards [hs] with n hn
    intro hm
    change |x n| = 0
    rw [hn hm, abs_zero]

theorem space_abs {x : ℕ →ᵇ F} (hx : x ∈ space P D) : |x| ∈ space P D :=
  map_mem_closure (f := fun z : ℕ →ᵇ F => |z|) (continuous_id.sup continuous_id.neg)
    (s := (profiles P D : Set (ℕ →ᵇ F))) (t := (profiles P D : Set (ℕ →ᵇ F))) hx
    (fun _ hz => profiles_abs P D hz)

instance lattice : Lattice (Y P D) := by
  refine Subtype.lattice (P := fun x => x ∈ space P D) ?_ ?_
  · intro x y hx hy
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ]
    exact (space P D).smul_mem _ ((space P D).add_mem ((space P D).add_mem hx hy)
      (space_abs P D ((space P D).sub_mem hy hx)))
  · intro x y hx hy
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
    exact (space P D).smul_mem _ ((space P D).sub_mem ((space P D).add_mem hx hy)
      (space_abs P D ((space P D).sub_mem hy hx)))

instance ordered : IsOrderedAddMonoid (Y P D) where
  add_le_add_left _ _ h c i := add_le_add_left (h i) (c.val i)
  add_le_add_right _ _ h c i := add_le_add_right (h i) (c.val i)

instance positive [PosSMulMono ℝ F] : PosSMulMono ℝ (Y P D) where
  smul_le_smul_of_nonneg_left _ hr _ _ h i := smul_le_smul_of_nonneg_left (h i) hr

instance solid : HasSolidNorm (Y P D) where
  solid := by
    intro x y h
    change ‖x.val‖ ≤ ‖y.val‖
    exact norm_le_norm_of_abs_le_abs (show |x.val| ≤ |y.val| from h)

end BL.Q1.Profile
