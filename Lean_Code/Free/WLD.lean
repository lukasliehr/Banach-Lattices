import Lean_Code.Free.WLD.Induction
import Lean_Code.Free.WLD.Projection

/-!
# Weak Lindelöf determination

The same cardinal induction proves inheritance by closed subspaces and
the implication from weak compact generation.
-/

open Set

namespace BL.F8
open Support

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- Pull a countably supporting set in the range of an isometric
embedding back to the original Banach space. -/
private theorem pullback (T : X →ₗᵢ[ℝ] Y) {B : Set Y}
    (hb : B ⊆ T.toLinearMap.range) (hs : Sparse B)
    (hd : ∀ x, T x ∈ Hull B) : WLD X := by
  let D := T ⁻¹' B
  have hc : Sparse D := by
    intro f
    let l := f.comp T.equivRange.symm.toLinearIsometry.toContinuousLinearMap
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq T.toLinearMap.range l
    have he (x : X) : g (T x) = f x := by
      have h := hg (T.equivRange x)
      change g (T x) = f (T.equivRange.symm (T.equivRange x)) at h
      rwa [LinearIsometryEquiv.symm_apply_apply] at h
    apply ((hs g).preimage (f := T) T.injective).mono
    exact fun x hx => ⟨hx.1, by rw [he]; exact hx.2⟩
  let M := (Hull D).map T.toLinearMap
  have hm : IsClosed (M : Set Y) := T.isometry.isClosedEmbedding.isClosedMap _ (closed D)
  have he : B ⊆ M := by
    intro y hy
    obtain ⟨x, hxy⟩ := hb hy
    exact ⟨x, incl (show T.toLinearMap x ∈ B by rwa [hxy]), hxy⟩
  apply Support.normalize hc
  intro x
  obtain ⟨z, hz, heq⟩ := hull_le hm he (hd x)
  exact T.injective heq ▸ hz

/-- Weak Lindelöf determination descends to isometric subspaces. -/
theorem inherit (T : X →ₗᵢ[ℝ] Y) (hY : WLD Y) : WLD X := by
  obtain ⟨D, _, hd, hs⟩ := hY
  have hc : Sparse (insert 0 D) := sparse_insert_zero hs
  have hr : IsClosed (T.toLinearMap.range : Set Y) := T.isometry.isClosedEmbedding.isClosed_range
  obtain ⟨B,hb,hsp,hcl⟩ := Support.decompose D (insert 0 D) (subset_insert _ _)
    (fun x _ => hd x) (mem_insert _ _) (Or.inl hc) _ hr
  exact pullback T (hb.trans inter_subset_left) hsp fun x => hcl _ (hd _) ⟨x,rfl⟩

/-- Every weakly compactly generated Banach space is weakly Lindelöf determined. -/
theorem wcg (h : BL.F1.WCG X) : WLD X := by
  obtain ⟨D, hc, hd⟩ := h
  have hk : IsCompact (weak X '' insert 0 D) := by
    rw [Set.image_insert_eq]
    exact hc.insert _
  obtain ⟨B,_,hs,hcl⟩ := Support.decompose D (insert 0 D) (subset_insert _ _)
    (fun x _ => hd x) (mem_insert _ _) (Or.inr hk) ⊤ (by simp)
  exact Support.normalize hs fun x => hcl _ (hd x) Submodule.mem_top

end BL.F8
