import Lean_Code.Free.WLD.Closure

/-!
# A contractive projection onto a countable part of a witness

The agreement relation used for cardinal induction also yields an actual
bounded linear projection. The selected part may be required to contain
a specified countable subset, and the same projection preserves a given
closed subspace.
-/

open Set Cardinal
noncomputable section

namespace BL.F8
open Support

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem projection_from_tests {A : Set X} {F : Set (Dual X)} {Z : Submodule ℝ X}
    (hn : Norms Z A F) (h : ∀ x : X, ∃ y ∈ Hull A, Agree F y x) :
    ∃ P : X →L[ℝ] X, ‖P‖ ≤ 1 ∧ (∀ x, P (P x) = P x) ∧
      P.range = Hull A ∧ (∀ x ∈ Z, P x ∈ Z) ∧ (∀ x ∈ ann F, P x = 0) := by
  choose p hp he using h
  have uniq (x y : X) (hy : y ∈ Hull A) (ha : Agree F y x) : p x = y := by
    refine sub_eq_zero.mp (hn.zero ((Hull _).sub_mem (hp x) hy) (mem_ann.mpr ?_))
    intro f hf
    rw [map_sub, he x f hf, ha f hf, sub_self]
  let L : X →ₗ[ℝ] X := {
    toFun := p
    map_add' := fun x y => uniq _ _ ((Hull A).add_mem (hp x) (hp y))
      (fun f hf => by rw [map_add, map_add, he x f hf, he y f hf])
    map_smul' := fun c x => uniq _ _ ((Hull A).smul_mem c (hp x))
      (fun f hf => by simp only [map_smul, he x f hf, RingHom.id_apply]) }
  have hb (x : X) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact hn.norm _ (hp x) _ (he x)
  let P := L.mkContinuous 1 hb
  have hfix (x : X) (hx : x ∈ Hull A) : P x = x := uniq x x hx (fun _ _ => rfl)
  refine ⟨P, P.opNorm_le_bound zero_le_one hb, fun x => hfix _ (hp x), ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact hp y
    · exact fun hx => ⟨x, hfix x hx⟩
  · exact fun x hx => hn.sub _ (hp x) x hx (he x)
  · exact fun x hx => uniq x 0 (Hull A).zero_mem
      (fun f hf => (map_zero f).trans (mem_ann.mp hx f hf).symm)

/-- Enlarge a countable subset of a WLD witness and obtain a projection
which kills all other witness vectors, while respecting the closed subspace Z. -/
theorem supportProjection {D : Set X} (hd : Witness D)
    (Z : Submodule ℝ X) (hz : IsClosed (Z : Set X)) {G : Set X}
    (hg : G ⊆ D) (hc : G.Countable) :
    ∃ A : Set X, G ⊆ A ∧ A ⊆ D ∧ A.Countable ∧
      ∃ P : X →L[ℝ] X, ‖P‖ ≤ 1 ∧ (∀ x, P (P x) = P x) ∧
      P.range = (Submodule.span ℝ A).topologicalClosure ∧ (∀ x ∈ Z, P x ∈ Z) ∧
      (∀ x ∈ D, x ∉ A → P x = 0) := by
  have hs : Sparse (insert 0 D) := sparse_insert_zero hd.2.2
  obtain ⟨C,T,hcount,hsub,hstage⟩ := requests Z hz (Or.inl hs) (mem_insert _ _)
  let B := saturate C G
  let A := B ∩ D
  have hb : B ⊆ insert 0 D := saturate_subset hsub (hg.trans (subset_insert _ _))
  have hB : B.Countable := le_aleph0_iff_set_countable.mp
    (saturate_size hcount le_rfl (le_aleph0_iff_set_countable.mpr hc))
  have hsame : Hull B = Hull A := by
    refine le_antisymm (hull_le (closed _) ?_) (Support.mono inter_subset_left)
    intro x hx
    rcases hb hx with rfl | hxd
    · exact (Hull _).zero_mem
    · exact incl ⟨hx,hxd⟩
  have h := hstage B (saturated C G)
  have hl (x : X) (hx : x ∈ D) : ∃ y ∈ Hull B, Agree (mark T B) y x := by
    obtain ⟨y,_,hy,he⟩ := h.get x (Or.inr hx)
    exact ⟨y, hy, he⟩
  obtain ⟨P,hp,hi,hr,hz',hk⟩ := projection_from_tests h.norms
    (fun x => Support.lift h.norms.norm hl x (hd.2.1 x))
  refine ⟨A, fun x hx => ⟨seed_subset C G hx, hg hx⟩, inter_subset_right,
    hB.mono inter_subset_left, P, hp, hi, hr.trans hsame, hz', ?_⟩
  intro x hx hxa
  exact hk x (mem_ann.mpr (h.kill hs x (Or.inr hx) (fun hxb => hxa ⟨hxb,hx⟩)))

end BL.F8
