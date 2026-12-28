import Lean_Code.AM.Profile.Lattice
import Lean_Code.AM.Sum.Defs

/-!
# Lifting the block factorization to the sequence space

The projection of a profiled sequence is a finite sum of pattern vectors
up to a finitely supported error. Almost disjointness makes this identity
valid outside one finite set.
-/

open Filter BoundedContinuousFunction
noncomputable section

namespace BL.Q1.Profile

variable {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
variable (P : Patterns N) (D : Data N F)

/-- Apply the sampling map to every coordinate. -/
def forward : Ambient N →L[ℝ] (ℕ →ᵇ F) :=
  ContinuousLinearMap.compLeftContinuousBounded ℕ
    (D.J.mkContinuous (Real.sqrt 2) D.jBound)

/-- Apply the finite retraction to every coordinate. -/
def backward : (ℕ →ᵇ F) →L[ℝ] Ambient N :=
  ContinuousLinearMap.compLeftContinuousBounded ℕ
    (D.B.mkContinuous 1 (fun y => by simpa only [one_mul] using D.bBound y))

@[simp] theorem forward_apply (x : Ambient N) (n : ℕ) :
    forward D x n = D.J (x n) := rfl

@[simp] theorem backward_apply (x : ℕ →ᵇ F) (n : ℕ) :
    backward D x n = D.B (x n) := rfl

private theorem eventually_off {ξ η : Label} (hne : ξ ≠ η) :
    ∀ᶠ n in cofinite, n ∈ P.B ξ → n ∉ P.B η := by
  apply eventually_cofinite.mpr
  simpa only [Classical.not_imp, not_not, Set.ofPred_and, Set.ofPred_mem_eq] using P.inter ξ η hne

theorem forward_unit (m : ℕ) (i : I N) : forward D (basisUnit N m i) ∈ profiles P D := by
  have h0 : ∀ᶠ n in cofinite, forward D (basisUnit N m i) n = 0 := by
    filter_upwards [show ∀ᶠ n in cofinite, n ≠ m from
      eventually_cofinite.mpr (by simp)] with n h
    rw [forward_apply, basisUnit_apply, if_neg h, map_zero]
  exact ⟨fun _ => ⟨0, D.H.zero_mem, h0.mono (fun _ hn _ => hn)⟩,
    ∅, h0.mono (fun _ hn _ => hn)⟩

theorem forward_pattern (ξ : Label) (t : Plane) :
    forward D (basisPattern P ξ t) ∈ profiles P D := by
  constructor
  · intro η
    by_cases h : η = ξ
    · subst η
      refine ⟨_, D.forward t, Eventually.of_forall ?_⟩
      intro n hn
      rw [forward_apply, basisPattern_of_mem P ξ t hn]
    · refine ⟨0, D.H.zero_mem, ?_⟩
      filter_upwards [eventually_off P h] with n hn
      intro hm
      rw [forward_apply, basisPattern_of_notMem P ξ t (hn hm), map_zero]
      rfl
  · refine ⟨{ξ}, Eventually.of_forall ?_⟩
    intro n hn
    rw [forward_apply, basisPattern_of_notMem P ξ t (hn ξ (Finset.mem_singleton_self _)),
      map_zero]

theorem forward_mem (x : X P) : forward D x.val ∈ space P D := by
  have h : raw P ≤ (profiles P D).comap (forward D).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro z (⟨m, i, rfl⟩ | ⟨ξ, t, rfl⟩)
    · exact forward_unit P D m i
    · exact forward_pattern P D ξ t
  exact map_mem_closure (forward D).continuous x.property
    (show Set.MapsTo (forward D) (raw P : Set (Ambient N)) (profiles P D : Set (ℕ →ᵇ F)) from
      fun _ hz => h hz)

private theorem eventually_unique (s : Finset Label) :
    ∀ᶠ n in cofinite, ∀ ξ ∈ s, ∀ η ∈ s, η ≠ ξ → n ∈ P.B ξ → n ∉ P.B η := by
  apply (eventually_all_finset s).mpr
  intro ξ _
  apply (eventually_all_finset s).mpr
  intro η _
  by_cases h : η = ξ
  · exact Eventually.of_forall fun _ hne => (hne h).elim
  exact (eventually_off P (Ne.symm h)).mono fun _ hn _ => hn

/-- Agreement on each of finitely many tails is simultaneous off a
finite set, where the tails are disjoint. -/
theorem backward_profile {y : ℕ →ᵇ F} (hy : y ∈ profiles P D) :
    backward D y ∈ carrier P := by
  classical
  obtain ⟨hprofile, s, hout⟩ := hy
  choose h hh he using hprofile
  choose t ht using fun ξ => D.backward (h ξ) (hh ξ)
  let z := ∑ ξ ∈ s, basisPattern P ξ (t ξ)
  have hz : z ∈ carrier P := (raw P).le_topologicalClosure
    ((raw P).sum_mem fun _ _ => pattern_raw P _ _)
  have hall : ∀ᶠ n in cofinite, ∀ ξ ∈ s,
      n ∈ P.B ξ → y n = h ξ (P.s ξ n, P.k ξ n) :=
    (eventually_all_finset s).mpr fun ξ _ => he ξ
  have hzero : ∀ᶠ n in cofinite, (backward D y - z) n = 0 := by
    filter_upwards [hout, hall, eventually_unique P s] with n ho ha hu
    change D.B (y n) - (∑ ξ ∈ s, basisPattern P ξ (t ξ)) n = 0
    rw [BoundedContinuousFunction.sum_apply, sub_eq_zero]
    by_cases hactive : ∃ ξ ∈ s, n ∈ P.B ξ
    · obtain ⟨ξ, hξ, hn⟩ := hactive
      rw [Finset.sum_eq_single_of_mem ξ hξ, ha ξ hξ hn, ht, basisPattern_of_mem P ξ _ hn]
      · intro η hη hne
        exact basisPattern_of_notMem P η _ (hu ξ hξ η hη hne hn)
    · push Not at hactive
      rw [ho hactive, map_zero]
      exact (Finset.sum_eq_zero fun ξ hξ => basisPattern_of_notMem P ξ _ (hactive ξ hξ)).symm
  have hfin : (Function.support ⇑(backward D y - z)).Finite := eventually_cofinite.mp hzero
  simpa only [sub_add_cancel] using (carrier P).add_mem (mem_of_finite P _ hfin) hz

theorem backward_mem (y : Y P D) : backward D y.val ∈ carrier P :=
  closure_minimal (s := (profiles P D : Set (ℕ →ᵇ F)))
    (t := (backward D) ⁻¹' (carrier P : Set (Ambient N)))
    (fun _ hz => backward_profile P D hz)
    ((carrier_closed P).preimage (backward D).continuous) y.property

def embed : X P →L[ℝ] Y P D :=
  ((forward D).comp (carrier P).subtypeL).codRestrict (space P D) (forward_mem P D)

def retract : Y P D →L[ℝ] X P :=
  ((backward D).comp (space P D).subtypeL).codRestrict (carrier P) (backward_mem P D)

theorem retract_embed (x : X P) : retract P D (embed P D x) = x :=
  Subtype.ext (BoundedContinuousFunction.ext fun n => D.left (x.val n))

theorem norm_embed (x : X P) : ‖embed P D x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  change ‖forward D x.val‖ ≤ _
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n => ?_
  exact (D.jBound _).trans (mul_le_mul_of_nonneg_left (x.val.norm_coe_le_norm n)
    (Real.sqrt_nonneg _))

theorem norm_retract (y : Y P D) : ‖retract P D y‖ ≤ ‖y‖ := by
  change ‖backward D y.val‖ ≤ _
  refine (BoundedContinuousFunction.norm_le (norm_nonneg y)).mpr fun n => ?_
  exact (D.bBound _).trans (y.val.norm_coe_le_norm n)

private theorem controlled_of_bounds {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (J : E →L[ℝ] Z) (B : Z →L[ℝ] E)
    (hJ : ∀ x, ‖J x‖ ≤ Real.sqrt 2 * ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖)
    (he : ∀ x, B (J x) = x) : Controlled E Z := by
  refine ⟨J, B, J.opNorm_le_bound (Real.sqrt_nonneg _) hJ, ?_, he⟩
  apply B.opNorm_le_bound zero_le_one
  intro y
  simpa only [one_mul] using hB y

/-- All the stated bounds on the block maps pass to the closed sequence
spaces with exactly the same constants. -/
theorem controlled : Controlled (X P) (Y P D) :=
  controlled_of_bounds (embed P D) (retract P D)
    (norm_embed P D) (norm_retract P D) (retract_embed P D)

theorem factors [CompleteSpace F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    (D : Data N F) : Factors (X P) :=
  ⟨Y P D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, controlled P D⟩

end BL.Q1.Profile
