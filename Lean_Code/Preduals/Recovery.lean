import Lean_Code.Preduals.Recovery.Isometry

/-!
# Recovering the order from a controlled coordinate

The coordinate isometry permutes all norm balls and every seminorm sublevel
set. The two images agree as sets, so their weak-star closures agree without
any continuity assumption on that isometry for a weak-star topology.
-/

open Filter Topology Set
open scoped BL

namespace BL.A3

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- Passing to the lattice embedding costs no extra factor in the estimates. -/
theorem Controlled.selected {D : Coordinate} {A : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ}
    (h : Controlled D A L) : ∃ U : D.E →L[ℝ] StrongDual ℝ Y, Selected D U L := by
  obtain ⟨T, ht, hm⟩ := h.remove_signs
  let U := A.comp T.symm.toLinearIsometry.toContinuousLinearMap
  have he (x : D.E) : U x = A (T.symm x) := rfl
  have hi (x : D.E) : U (T x) = A x := by rw [he, T.symm_apply_apply]
  have hp (i : D.H) (x : D.E) : D.p i (T x) = D.p i x :=
    congrArg (D.eval i) (ht x)
  have hp' (i : D.H) (x : D.E) : D.p i (T.symm x) = D.p i x := by
    rw [← hp i (T.symm x), T.apply_symm_apply]
  refine ⟨U, h.pos, hm, ?_, ?_, ?_⟩
  · intro x
    exact (T.symm.norm_map x).symm.trans_le (h.lower (T.symm x))
  · have hr : U.range = A.range := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨T.symm x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨T x, hi x⟩
    rw [hr]
    exact h.ideal
  · intro i M a hM ha z hz
    have hu : (fun x => StrongDual.toWeakDual (U x)) ''
        {x : D.E | ‖x‖ ≤ M ∧ D.p i x ≤ a} =
        (fun x => StrongDual.toWeakDual (A x)) ''
        {x : D.E | ‖x‖ ≤ M ∧ D.p i x ≤ a} := by
      ext w
      constructor
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨T.symm x, ⟨(T.symm.norm_map x).trans_le hx, (hp' i x).trans_le hx'⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨T x, ⟨(T.norm_map x).trans_le hx, (hp i x).trans_le hx'⟩,
          congrArg StrongDual.toWeakDual (hi x)⟩
    rw [hu] at hz
    obtain ⟨x, hx, hx'⟩ := h.bound i M a hM ha z hz
    exact ⟨T x, (congrArg StrongDual.toWeakDual (hi x)).trans hx, (hp i x).trans_le hx'⟩

theorem recovery (D : Coordinate) (A : D.E →L[ℝ] StrongDual ℝ Y) (L : ℝ)
    (h : Controlled D A L) :
    ∃ (U : D.E →L[ℝ] StrongDual ℝ Y) (M : ℝ), Selected D U M := by
  obtain ⟨U, hu⟩ := h.selected
  exact ⟨U, L, hu⟩

end BL.A3
