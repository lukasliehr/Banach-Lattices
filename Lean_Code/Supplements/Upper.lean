import Lean_Code.Supplements.Upper.Point
import Lean_Code.Supplements.Upper.Range
import Lean_Code.AM.Profile

/-! # The upper factorization cost for a single pattern assignment

Keep the common profiles of the Hilbert model and take the supremum
of the normalized scalar samples on the sequence space.
-/

open BoundedContinuousFunction
noncomputable section
namespace BL.Q1
open Model

namespace Upper

variable {N : ℕ}

def data (hN : 0 < N) : Profile.Data N (F N) where
  J := J
  B := B
  H := LinearMap.range (profile N)
  left := left_inverse
  jBound := norm_J hN
  bBound := norm_B
  modulus := by
    rintro _ ⟨f,rfl⟩
    exact ⟨|f|,profile_abs f⟩
  forward := fun t => ⟨lin N t,funext fun sk => profile_lin sk.1 sk.2 t⟩
  backward := by
    rintro _ ⟨f,rfl⟩
    exact ⟨coefficients f, fun sk => read_profile f sk.1 sk.2⟩

abbrev Index (N : ℕ) := ℕ × Option (Fin N) × Ω N

variable (P : Patterns N) (D : Profile.Data N (F N))

def sample (a : Index N) (y : Profile.Y P D) : ℝ :=
  scale N * y.val a.1 a.2.1 a.2.2

theorem upper_profile (hN : 0 < N) (hD : D.J = J) :
    CostUpper (X P) (cost N) := by
  refine of_samples (E := X P) (Y := Profile.Y P D) (sample P D)
    ?_ ?_ ?_ (scale N) (scale_nn _) ?_ ?_
    (fun x => Profile.embed P D x) (fun y => Profile.retract P D y)
    ?_ ?_ ?_ ?_ (cost N) (cost_nn _) ?_ ?_ ?_
  · rintro ⟨n,i,w⟩ x y
    exact mul_add (scale N) (x.val n i w) (y.val n i w)
  · rintro ⟨n,i,w⟩ c x
    exact mul_left_comm (scale N) c (x.val n i w)
  · rintro ⟨n,i,w⟩ x
    change scale N * |x.val n i w| = |scale N * x.val n i w|
    rw [abs_mul,abs_of_nonneg (scale_nn _)]
  · rintro ⟨n,i,w⟩ y
    exact (sample_bound (y.val n) i w).trans
      (mul_le_mul_of_nonneg_left (y.val.norm_coe_le_norm n) (scale_nn _))
  · intro y r hr hu
    change ‖y.val‖ ≤ r
    exact (BoundedContinuousFunction.norm_le hr).mpr
      (fun n => lower (y.val n) r hr fun i w => hu (n,i,w))
  · intro x y
    exact map_add (Profile.embed P D) x y
  · intro c x
    exact map_smul (Profile.embed P D) c x
  · intro x y
    exact map_add (Profile.retract P D) x y
  · intro c x
    exact map_smul (Profile.retract P D) c x
  · rintro x ⟨n,i,w⟩
    change |scale N * D.J (x.val n) i w| ≤ _
    rw [hD]
    exact (point_bound hN _ _ _).trans
      (mul_le_mul_of_nonneg_left (x.val.norm_coe_le_norm n) (cost_nn _))
  · intro y
    exact Profile.norm_retract P D y
  · intro x
    exact Profile.retract_embed P D x

end Upper

/-- For every positive block size and every admissible pattern assignment,
the identity factors through an AM-space at cost at most √(2(N+1)). -/
theorem upper {N : ℕ} (hN : 0 < N) (P : Patterns N) :
    CostUpper (X P) (Real.sqrt (2 * ((N : ℝ) + 1))) :=
  Upper.upper_profile P (Upper.data hN) hN rfl

end BL.Q1
end
