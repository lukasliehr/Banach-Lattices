import Lean_Code.Preduals.Atoms.Defs

/-! # The compact closure of the positive coordinate ball -/

open Set
open scoped BL
noncomputable section

namespace BL.A3
namespace Selected

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {U : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Selected D U L)

include h

theorem injective : Function.Injective U := by
  intro x y he
  have hb := h.lower (x-y)
  rw [map_sub, he, sub_self, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

theorem nonneg {x : D.E} : 0 ≤ U x ↔ 0 ≤ x := by
  constructor
  · intro hx
    exact (abs_nonneg x).trans_eq (h.injective ((h.modulus x).trans (abs_of_nonneg hx)))
  · intro hx
    exact (abs_nonneg (U x)).trans_eq ((h.modulus x).symm.trans (congrArg U (abs_of_nonneg hx)))

theorem mono : Monotone U := by
  intro x y hxy
  rw [← sub_nonneg, ← map_sub]
  exact h.nonneg.mpr (sub_nonneg.mpr hxy)

theorem atom {x : D.E} (hx : IsLatticeAtom (U x)) : Atom x := by
  refine ⟨h.nonneg.mp hx.1.le, fun h0 => hx.1.ne' (by rw [h0,map_zero]), ?_⟩
  intro y hy hyx
  obtain ⟨t,ht,ht',he⟩ := hx.2 (U y) (h.nonneg.mpr hy) (h.mono hyx)
  exact ⟨t,⟨ht,ht'⟩,h.injective (by rw [map_smul,he])⟩

end Selected

namespace Atoms

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- View the coordinate map in the weak dual, keeping algebraic linearity. -/
def emb (U : D.E →L[ℝ] StrongDual ℝ Y) : D.E →ₗ[ℝ] WeakDual ℝ Y :=
  StrongDual.toWeakDual.toLinearMap.comp U.toLinearMap

def positiveBall (D : Coordinate) := {x : D.E | 0 ≤ x ∧ ‖x‖ ≤ 1}

def compactBall (U : D.E →L[ℝ] StrongDual ℝ Y) :=
  closure (emb U '' positiveBall D)

variable (U : D.E →L[ℝ] StrongDual ℝ Y)

theorem image_mem {x : D.E} (hx : 0 ≤ x) (hb : ‖x‖ ≤ 1) :
    emb U x ∈ compactBall U := subset_closure ⟨x, ⟨hx,hb⟩,rfl⟩

theorem zero_mem : (0 : WeakDual ℝ Y) ∈ compactBall U := by
  simpa only [map_zero] using image_mem U (x := 0) le_rfl (by simp)

theorem compact : IsCompact (compactBall U) := by
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ Y) ‖U‖).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ (WeakDual.isClosed_closedBall _ _))
  rintro _ ⟨x,⟨_,hx⟩,rfl⟩
  change U x ∈ Metric.closedBall (0 : StrongDual ℝ Y) ‖U‖
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (U.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

theorem convex : Convex ℝ (compactBall U) := by
  have hp : Convex ℝ (positiveBall D) := by
    have he : positiveBall D = Ici (0 : D.E) ∩ Metric.closedBall (0 : D.E) 1 := by
      ext x
      simp [positiveBall,Metric.mem_closedBall]
    rw [he]
    exact (convex_Ici _).inter (convex_closedBall _ _)
  exact (hp.linear_image (emb U)).closure

variable [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {U : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Selected D U L)

include h

theorem ball_nonneg {z : WeakDual ℝ Y} (hz : z ∈ compactBall U) :
    0 ≤ z.toStrongDual := by
  refine dual_nonneg_iff.mpr fun y hy => ?_
  have hset : emb U '' positiveBall D ⊆ {w : WeakDual ℝ Y | 0 ≤ w y} := by
    rintro _ ⟨x,⟨hx,_⟩,rfl⟩
    exact dual_nonneg_iff.mp (h.nonneg.mpr hx) y hy
  exact closure_minimal hset (isClosed_le continuous_const (WeakDual.eval_continuous y)) hz

/-- All points of the weak-star compact ball lift, with a uniform norm bound. -/
theorem lift_ball {z : WeakDual ℝ Y} (hz : z ∈ compactBall U) :
    ∃ x : D.E, emb U x = z ∧ 0 ≤ x ∧ ‖x‖ ≤ L := by
  have hs : positiveBall D ⊆ {x : D.E | ‖x‖ ≤ 1 ∧ D.p D.unit x ≤ 1} :=
    fun x hx => ⟨hx.2,(D.p_le _ _).trans hx.2⟩
  obtain ⟨x,hx,hb⟩ := h.bound D.unit 1 1 zero_le_one zero_le_one z
    (closure_mono (Set.image_mono hs) hz)
  rw [D.p_unit,mul_one] at hb
  refine ⟨x,hx,h.nonneg.mp ?_,hb⟩
  have hp := ball_nonneg h hz
  rw [← hx,StrongDual.toStrongDual_toWeakDual] at hp
  exact hp

end Atoms
end BL.A3
