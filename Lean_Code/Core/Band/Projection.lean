import Lean_Code.Core.Band.Disjoint

/-! # Algebra of band projections -/

noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X]

/-- The complementary projection. -/
def bandCompl (P : X →L[ℝ] X) : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - P

omit [Lattice X] [IsOrderedAddMonoid X] in
@[simp] theorem bandCompl_apply (P : X →L[ℝ] X) (x : X) :
    bandCompl P x = x - P x := rfl

abbrev bandRange (P : X →L[ℝ] X) := LinearMap.range P.toLinearMap

namespace IsBandProjection
variable {P Q : X →L[ℝ] X}

omit [IsOrderedAddMonoid X] in
theorem zero : IsBandProjection (0 : X →L[ℝ] X) :=
  ⟨fun _ _ => le_rfl, fun _ h => h, fun _ => rfl⟩

omit [IsOrderedAddMonoid X] in
theorem id : IsBandProjection (ContinuousLinearMap.id ℝ X) :=
  ⟨fun _ h => h, fun _ _ => le_rfl, fun _ => rfl⟩

theorem mono (h : IsBandProjection P) : Monotone P := by
  intro x y he
  simpa only [map_sub, sub_nonneg] using h.pos (sub_nonneg.mpr he)

theorem compl (h : IsBandProjection P) : IsBandProjection (bandCompl P) := by
  refine ⟨fun _ hx => sub_nonneg.mpr (h.le hx), fun _ hx => sub_le_self _ (h.pos hx), ?_⟩
  intro x
  rw [bandCompl_apply, bandCompl_apply, map_sub, h.idem, sub_self, sub_zero]

theorem abs_le_map_abs (h : IsBandProjection P) (x : X) : |P x| ≤ P |x| :=
  abs_le'.mpr ⟨h.mono (le_abs_self x), by rw [← map_neg]; exact h.mono (neg_le_abs x)⟩

theorem abs_le (h : IsBandProjection P) (x : X) : |P x| ≤ |x| :=
  (h.abs_le_map_abs x).trans (h.le (abs_nonneg x))

theorem map_abs (h : IsBandProjection P) (x : X) : P |x| = |P x| := by
  have hc := h.compl.abs_le_map_abs x
  rw [bandCompl_apply, bandCompl_apply] at hc
  refine le_antisymm ?_ (h.abs_le_map_abs x)
  have he : |x| ≤ |P x| + |x - P x| := by
    simpa only [add_sub_cancel] using abs_add_le (P x) (x - P x)
  have hb : |x| ≤ |P x| + (|x| - P |x|) := he.trans (add_le_add_right hc _)
  rw [← add_sub_assoc, le_sub_iff_add_le, add_comm |P x|] at hb
  exact le_of_add_le_add_left hb

theorem norm_le [HasSolidNorm X] (h : IsBandProjection P) (x : X) : ‖P x‖ ≤ ‖x‖ :=
  norm_le_norm_of_abs_le_abs (h.abs_le x)

theorem contractive [HasSolidNorm X] (h : IsBandProjection P) : ‖P‖ ≤ 1 := by
  apply P.opNorm_le_bound zero_le_one
  intro x
  simpa only [one_mul] using h.norm_le x

omit [IsOrderedAddMonoid X] in
theorem mem_range_iff (h : IsBandProjection P) (x : X) :
    x ∈ bandRange P ↔ P x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact h.idem y
  · intro hx
    exact ⟨x, hx⟩

theorem mem_compl_iff (h : IsBandProjection P) (x : X) :
    x ∈ bandRange (bandCompl P) ↔ P x = 0 := by
  rw [h.compl.mem_range_iff, bandCompl_apply, sub_eq_self]

omit [IsOrderedAddMonoid X] in
theorem mem_range (h : IsBandProjection P) (x : X) : P x ∈ bandRange P :=
  (h.mem_range_iff _).mpr (h.idem x)

theorem range_ideal (h : IsBandProjection P) : IsLatticeIdeal (bandRange P) := by
  intro x y hy hxy
  have he : bandCompl P y = 0 := sub_eq_zero.mpr ((h.mem_range_iff y).mp hy).symm
  have hle := h.compl.mono hxy
  rw [h.compl.map_abs, h.compl.map_abs, he, abs_zero] at hle
  have hz : bandCompl P x = 0 :=
    le_antisymm ((le_abs_self _).trans hle) (neg_nonpos.mp ((neg_le_abs _).trans hle))
  exact (h.mem_range_iff _).mpr (sub_eq_zero.mp hz).symm

theorem range_band (h : IsBandProjection P) : IsBand (bandRange P) := by
  refine ⟨h.range_ideal, ?_⟩
  intro s hn hS hp z hz
  obtain ⟨x, hx⟩ := hn
  apply (h.mem_range_iff z).mpr
  refine le_antisymm (h.le ((hp _ hx).trans (hz.1 hx))) (hz.2 ?_)
  intro y hy
  exact ((h.mem_range_iff _).mp (hS hy)).ge.trans (h.mono (hz.1 hy))

omit [IsOrderedAddMonoid X] in
theorem range_closed (h : IsBandProjection P) : IsClosed (bandRange P : Set X) := by
  have he : (bandRange P : Set X) = {x | P x = x} := Set.ext h.mem_range_iff
  rw [he]
  exact isClosed_eq P.continuous continuous_id

theorem disjoint (h : IsBandProjection P) {x y : X} (hx : P x = x) (hy : P y = 0) :
    DisjointVec x y := by
  let z := |x| ⊓ |y|
  have hz : 0 ≤ z := le_inf (abs_nonneg _) (abs_nonneg _)
  have h₁ : z ∈ bandRange P :=
    h.range_ideal ((h.mem_range_iff x).mpr hx) ((abs_of_nonneg hz).le.trans inf_le_left)
  have h₂ : z ∈ bandRange (bandCompl P) :=
    h.compl.range_ideal ((h.mem_compl_iff y).mpr hy) ((abs_of_nonneg hz).le.trans inf_le_right)
  exact ((h.mem_range_iff z).mp h₁).symm.trans ((h.mem_compl_iff z).mp h₂)

theorem disjoint_parts (h : IsBandProjection P) (x : X) :
    DisjointVec (P x) (x - P x) :=
  h.disjoint (h.idem x) (by rw [map_sub, h.idem, sub_self])

theorem preserves_ideal (h : IsBandProjection P) {S : Submodule ℝ X}
    (hS : IsLatticeIdeal S) {x : X} (hx : x ∈ S) : P x ∈ S :=
  hS hx (h.abs_le x)

theorem commute (h : IsBandProjection P) (g : IsBandProjection Q) (x : X) :
    P (Q x) = Q (P x) := by
  have h₁ := (h.mem_range_iff _).mp (g.preserves_ideal h.range_ideal (h.mem_range x))
  have h₂ := (h.mem_compl_iff _).mp
    (g.preserves_ideal h.compl.range_ideal (h.compl.mem_range x))
  rw [bandCompl_apply, map_sub, map_sub, h₁] at h₂
  exact sub_eq_zero.mp h₂

theorem comp (h : IsBandProjection P) (g : IsBandProjection Q) :
    IsBandProjection (P.comp Q) := by
  refine ⟨fun _ hx => h.pos (g.pos hx), fun _ hx => (h.le (g.pos hx)).trans (g.le hx), ?_⟩
  intro x
  change P (Q (P (Q x))) = P (Q x)
  rw [g.commute h, g.idem, h.idem]

theorem sub (h : IsBandProjection P) (g : IsBandProjection Q)
    (hle : ∀ x, P (Q x) = Q x) : IsBandProjection (P - Q) := by
  have he : P - Q = P.comp (bandCompl Q) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, bandCompl_apply, map_sub, hle, sub_apply]
  rw [he]
  exact h.comp g.compl

theorem add (h : IsBandProjection P) (g : IsBandProjection Q)
    (hd : ∀ x, P (Q x) = 0) : IsBandProjection (P + Q) := by
  refine ⟨fun _ hx => add_nonneg (h.pos hx) (g.pos hx), ?_, ?_⟩
  · intro x hx
    have hu := h.le (g.compl.pos hx)
    rw [bandCompl_apply, map_sub, hd, sub_zero] at hu
    exact le_sub_iff_add_le.mp hu
  · intro x
    simp only [add_apply, map_add, h.idem, g.idem, hd, g.commute h, add_zero, zero_add]

theorem sign_abs (h : IsBandProjection P) (x : X) :
    |P x - bandCompl P x| = |x| := by
  have hd : DisjointVec (P x) (bandCompl P x) := h.disjoint_parts x
  have hn : DisjointVec (P x) (-bandCompl P x) := hd.mono_right (abs_neg _).le
  rw [sub_eq_add_neg, hn.abs_add, abs_neg, ← hd.abs_add, bandCompl_apply, add_sub_cancel]

theorem sign_norm [HasSolidNorm X] (h : IsBandProjection P) (x : X) :
    ‖P x - bandCompl P x‖ = ‖x‖ := by
  rw [← norm_abs_eq_norm, h.sign_abs, norm_abs_eq_norm]

end IsBandProjection
end BL
