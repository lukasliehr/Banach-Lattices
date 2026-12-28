import Lean_Code.Preduals.Atoms.Extreme

/-!
# A nonzero part of the state supported away from zero

Split the extreme points at a positive evaluation threshold. The closed
convex hull of the upper part, with zero adjoined, plus the lower part of
the original ball is compact and convex. It therefore contains the state.
The upper summand is nonzero and both summands are positive. Additivity
of the norm on the cone makes the remaining norm strictly less than one.
-/

open Set
open scoped BL Pointwise
noncomputable section

namespace BL.A3.Atoms

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {U : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Selected D U L)

include h

theorem emb_injective : Function.Injective (emb U) :=
  fun _ _ he => h.injective (StrongDual.toWeakDual.injective he)

private theorem state_positive : ∃ y : Y, 0 < emb U D.state y := by
  have hn : U D.state ≠ 0 := by
    intro he
    have hz := h.injective (he.trans (map_zero U).symm)
    have h1 := D.state_norm
    rw [hz,norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp hn
  change U D.state y ≠ 0 at hy
  exact ⟨|y|,(abs_pos.mpr hy).trans_le (F1.abs_f_le _ (dual_mono_iff.mpr
    (h.nonneg.mpr D.state_pos)) y)⟩

theorem piece :
    ∃ K : Set (WeakDual ℝ Y), IsCompact K ∧ K ⊆ atomic U ∧ 0 ∉ K ∧
      ∃ x : D.E, emb U x ∈ closure (convexHull ℝ (insert 0 K)) ∧ ‖D.state - x‖ < 1 := by
  obtain ⟨y,hy⟩ := state_positive h
  let t := emb U D.state y / 2
  have ht : 0 < t := half_pos hy
  have ht' : t < emb U D.state y := half_lt_self hy
  let K := atomic U ∩ {z : WeakDual ℝ Y | t ≤ z y}
  have hk : IsCompact K :=
    (compact_atomic U).inter_right (isClosed_le continuous_const (WeakDual.eval_continuous y))
  have hk0 : (0 : WeakDual ℝ Y) ∉ K := fun h0 => ht.not_ge h0.2
  let A := closure (convexHull ℝ (insert 0 K))
  let B := compactBall U ∩ {z : WeakDual ℝ Y | z y ≤ t}
  have ha : A ⊆ compactBall U := by
    apply closure_minimal _ (compact U).isClosed
    apply convexHull_min _ (convex U)
    exact insert_subset (zero_mem U) (fun _ hx => hx.1.1)
  have hac : IsCompact A := (compact U).of_isClosed_subset isClosed_closure ha
  have hbc : IsCompact B :=
    (compact U).inter_right (isClosed_le (WeakDual.eval_continuous y) continuous_const)
  have hav : Convex ℝ A := (convex_convexHull ℝ _).closure
  have hbv : Convex ℝ B := (convex U).inter
    (convex_halfSpace_le (f := fun z : WeakDual ℝ Y => z y)
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩ t)
  have hsub : atomic U ⊆ A + B := by
    intro z hz
    rcases le_total (z y) t with hle | hge
    · exact ⟨0, subset_closure (subset_convexHull ℝ _ (mem_insert _ _)),
        z, ⟨hz.1,hle⟩, zero_add _⟩
    · exact ⟨z, subset_closure (subset_convexHull ℝ _ (Or.inr ⟨hz,hge⟩)),
        0, ⟨zero_mem _,ht.le⟩, add_zero _⟩
  have hs : emb U D.state ∈ A + B :=
    closure_minimal (convexHull_min hsub (hav.add hbv)) (hac.add hbc).isClosed (atomic_hull h)
  obtain ⟨z,hz,w,hw,he⟩ := hs
  change z + w = emb U D.state at he
  obtain ⟨x,hx,hx',_⟩ := lift_ball h (ha hz)
  obtain ⟨b,hb,hb',_⟩ := lift_ball h hw.1
  have hsum : x + b = D.state := emb_injective h (by rw [map_add,hx,hb,he])
  have hne : x ≠ 0 := by
    intro hx0
    rw [hx0, map_zero] at hx
    rw [← hx,zero_add] at he
    exact ht'.not_ge (he ▸ (show w y ≤ t from hw.2))
  refine ⟨K,hk,inter_subset_left,hk0,x,hx.symm ▸ hz,?_⟩
  have hn := D.norm_add x b hx' hb'
  rw [hsum,D.state_norm] at hn
  rw [← hsum,add_sub_cancel_left]
  linarith [norm_pos_iff.mpr hne]

end BL.A3.Atoms
