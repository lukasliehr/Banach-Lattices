import Lean_Code.Attainment.Spike
import Lean_Code.Attainment.Local
import Lean_Code.Attainment.Rotations
import Lean_Code.Attainment.Tail

/-! # The obstruction at infinity for the rotating sequence space -/

open Filter Topology
noncomputable section
namespace BL.R7

local notation "V" => Fin 3 → ℝ
local notation "Rot" => (V ≃ₗ[ℝ] V)
namespace Frames

variable (F : Frames)

instance : Nontrivial F.Space := by
  refine ⟨F.unit 1, 0, fun h => ?_⟩
  have he := congrArg F.limit h
  rw [F.limit_unit, map_zero] at he
  exact one_ne_zero he

def readAt (n : ℕ) : F.Space →L[ℝ] V :=
  (F.coord n).mkContinuous 1 fun x => by
    rw [one_mul]
    exact (norm_le_lpNorm (exponent_gt n).le _).trans (F.coord_le x n)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- At every finite index there is no overlap where the retraction
sees all three axes of that frame. -/
theorem coordinate_zero (J : F.Space →L[ℝ] Y) (R : Y →L[ℝ] F.Space)
    (hJ : ‖J‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hid : ∀ x, R (J x) = x)
    (n : ℕ) (y : Y)
    (hy : ∀ i, |y| ≤ |J (F.unit ((F.U n).symm (Pi.single i 1)))|) :
    F.coord n (R y) = 0 := by
  let A := J.toLinearMap.comp (F.spike n)
  let D := J.toLinearMap.comp (F.away n)
  let B : Fin 3 → Y →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp ((F.readAt n).comp R)
  have hc : ∀ z, lpNorm (exponent n) (fun i => B i z) ≤ ‖z‖ := by
    intro z
    refine (F.coord_le (R z) n).trans ?_
    simpa only [one_mul] using R.le_of_opNorm_le hR z
  have he (x t : V) : A x + D t = J (F.spike n x + F.away n t) :=
    (map_add J _ _).symm
  have hv : ∀ x t : V, 4 * ‖t‖ < ‖x‖ → ‖A x + D t‖ ≤ lpNorm (exponent n) x := by
    intro x t ht
    rw [he]
    exact (J.le_opNorm_of_le (F.test_bound n x t ht)).trans
      (mul_le_of_le_one_left (lpNorm_nonneg _ _) hJ)
  have hb : ∀ x t : V, 4 * ‖t‖ < ‖x‖ → (fun i => B i (A x + D t)) = x := by
    intro x t _
    change F.coord n (R (A x + D t)) = x
    rw [he, hid, coord_test]
  let u := fun i : Fin 3 => (F.U n).symm (Pi.single i 1)
  have hh (i : Fin 3) : |y| ≤ |A (Pi.single i 1) + D (u i)| := by
    rw [he]
    have hsum : F.spike n (Pi.single i 1) + F.away n (u i) = F.unit (u i) := by
      simp [away, u]
    rw [hsum]
    exact hy i
  exact funext (no_common_mass_lp _ (exponent_gt n) A D B hc hv hb u y hh)

/-- Repeating a finite family of frames cofinally makes the local
annihilation constraint hold at infinity for every frame. -/
theorem incompatible {m : ℕ} (U : Fin m → Rot)
    (ho : ∀ r x, U r x ⬝ᵥ U r x = x ⬝ᵥ x)
    {c : ℝ} (hc : 0 < c) (hcov : ∀ x : V, ∃ r : Fin m, ∀ i, c * ‖x‖ ≤ |U r x i|)
    (hfreq : ∀ r, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ k, F.U (φ k) = U r)
    (J : F.Space →L[ℝ] Y) (R : Y →L[ℝ] F.Space)
    (hJ : ‖J‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hid : ∀ x, R (J x) = x) : False := by
  let A := J.toLinearMap.comp F.unit
  let Q := F.limit.comp R.toLinearMap
  have hQ (r : Fin m) (y : Y) (hy : ∀ i, |y| ≤ |A ((U r).symm (Pi.single i 1))|) :
      Q y = 0 := by
    obtain ⟨φ,hφ,hr⟩ := hfreq r
    have hz (k : ℕ) : F.coord (φ k) (R y) = 0 := by
      apply F.coordinate_zero J R hJ hR hid
      rw [hr]
      exact hy
    refine tendsto_nhds_unique ((F.convergence (R y)).comp hφ) ?_
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun k => by simp only [Function.comp_apply, hz, map_zero]
  have h := transfer U ho hc hcov A Q hQ 1
  change F.limit (R (J (F.unit 1))) = 0 at h
  rw [hid, limit_unit] at h
  exact one_ne_zero h

end Frames

/-- A single choice of periodic frames, independent of the target universe. -/
structure Periodic where
  m : ℕ
  pos : 0 < m
  U : Fin m → Rot
  ortho : ∀ r x, U r x ⬝ᵥ U r x = x ⬝ᵥ x
  c : ℝ
  hc : 0 < c
  cover : ∀ x : V, ∃ r : Fin m, ∀ i, c * ‖x‖ ≤ |U r x i|

theorem periodic_exists : Nonempty Periodic := by
  obtain ⟨m, hm, U, ho, c, hc, hcov⟩ := cover
  exact ⟨⟨m, hm, U, ho, c, hc, hcov⟩⟩

def Periodic.frames (P : Periodic) : Frames where
  U n := P.U ⟨n % P.m, Nat.mod_lt n P.pos⟩
  ortho _ := P.ortho _

theorem Periodic.repeat_frame (P : Periodic) (r : Fin P.m) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ k, P.frames.U (φ k) = P.U r := by
  refine ⟨fun k => P.m * k + r.val, tendsto_atTop_mono
    (f := id) (fun k => (Nat.le_mul_of_pos_left k P.pos).trans (Nat.le_add_right _ _)) tendsto_id, ?_⟩
  intro k
  apply congrArg P.U
  exact Fin.ext ((Nat.mul_add_mod P.m k r.val).trans (Nat.mod_eq_of_lt r.isLt))

theorem no_retraction.{v} (P : Periodic) : NoRetraction.{v} P.frames.Space :=
  fun _ _ _ _ _ _ _ _ => P.frames.incompatible P.U P.ortho P.hc P.cover P.repeat_frame

end BL.R7
