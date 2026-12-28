import Lean_Code.Continuous.Cap
import Lean_Code.Continuous.Exhaust
import Lean_Code.Continuous.Obstruction
import Lean_Code.Continuous.Peaks
import Lean_Code.Core.Signs

/-! # Q7. No complemented copy of the continuous functions on the unit interval -/

namespace BL.Q7

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- Every subset of a finite order partition admits a single common
square-root bound after application of a bounded linear map. -/
theorem square_bound (T : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] X)
    (f : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (hf : ∀ s : Finset ℕ, ∑ i ∈ s, |f i| ≤ 1) :
    PrefixBound (fun i => T (f i)) ‖T‖ :=
  signs _ _ (signed_image T f hf)

/-- The main assertion of Q7. Both maps in a proposed retraction are arbitrary
real continuous linear maps. The ambient lattice may be nonseparable. -/
theorem main (hX : IsDedekindSigmaComplete X) :
    ¬ IsComplementedIn C(Set.Icc (0 : ℝ) 1, ℝ) X := by
  rintro ⟨T, R, hRT⟩
  obtain ⟨g, f, t, hp, hf⟩ := peaks (PeakTest T R) (stabilize T R (square_bound T))
  choose z hz using fun i => peak_witness T R hRT (t i) g (f i) (hp i)
  exact contradiction_of_increments R z (fun i => |T (f i)| ⊓ |T g|) t hz
    (cap _ ‖T‖ (square_bound T f hf) _ (abs_nonneg _)) (exhaust hX R)

end BL.Q7

