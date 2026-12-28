import Lean_Code.Free.WLD.Compact

/-! # Cardinal induction on a set of generators -/

open Set Cardinal TopologicalSpace
noncomputable section

namespace BL.F8.Support
universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every closed subspace of the span of a weakly compact or countably
supporting family has a countably supporting set with dense linear span
in that subspace. At smaller cardinals the ambient family is intersected
with a closed span and the target with the annihilator of the prior tests.
This keeps the entire induction in X. -/
theorem decompose (D K : Set X) (hD : D ⊆ K) (hK : K ⊆ Hull D) (h0 : 0 ∈ K) (hg : Good K)
    (Z : Submodule ℝ X) (hz : IsClosed (Z : Set X)) :
    ∃ B : Set X, B ⊆ (Z : Set X) ∩ (Hull D : Set X) ∧ Sparse B ∧
      ∀ x ∈ Hull D, x ∈ Z → x ∈ Hull B := by
  classical
  suffices H : ∀ c : Cardinal.{u}, ∀ D : Set X, #D = c →
      ∀ K : Set X, D ⊆ K → K ⊆ Hull D → 0 ∈ K → Good K →
      ∀ Z : Submodule ℝ X, IsClosed (Z : Set X) →
      ∃ B : Set X, B ⊆ (Z : Set X) ∩ (Hull D : Set X) ∧ Sparse B ∧
        ∀ x ∈ Hull D, x ∈ Z → x ∈ Hull B from H _ _ rfl _ hD hK h0 hg _ hz
  clear hD hK h0 hg hz Z K D
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro D heq K hD hK h0 hg Z hz
    subst c
    rcases le_or_gt #D ℵ₀ with hd | hd
    · have hcount : D.Countable := le_aleph0_iff_set_countable.mp hd
      have hsep : IsSeparable (Hull D : Set X) := hcount.isSeparable.span.closure
      obtain ⟨B, hb, hc, hcl⟩ :=
        (hsep.mono (inter_subset_right (s := (Z : Set X)))).exists_countable_dense_subset
      refine ⟨B, hb, ?_, ?_⟩
      · intro f
        exact hc.mono fun _ hx => hx.1
      · intro x hx hxz
        exact closure_minimal incl (closed B) (hcl ⟨hxz, hx⟩)
    obtain ⟨C,T,hc,hsub,hs⟩ := requests Z hz hg h0
    obtain ⟨A, hm, hall, hk, hstable, hsize⟩ := stages hD hd hc hsub
    have ha (i) := hs _ (hstable i)
    have hp (i) : Stage Z K (through A (Iio i)) (prior T A i) :=
      hs _ (stable_through hm hstable _)
    have step (i) := ih _ (hsize i) (A i) rfl (K ∩ (Hull (A i) : Set X))
      (fun x hx => ⟨hk i hx, incl hx⟩) inter_subset_right
      ⟨h0, (Hull _).zero_mem⟩ (good_part hg (A i))
      (Z ⊓ ann (prior T A i)) (hz.inter (closed_ann _))
    choose B hb hsp hcl using step
    refine ⟨⋃ i, B i, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hb' := hb i hi
      have hle : Hull (A i) ≤ Hull D := hull_le (closed _) ((hk i).trans hK)
      exact ⟨hb'.1.1, hle hb'.2⟩
    · intro f
      have hcount : {i | ∃ z ∈ jump T A i, f z ≠ 0}.Countable :=
        hg.elim (fun h => sparse_jumps hk h hp f) (fun h => compact_jumps hm hk h ha hp f)
      have hu : (⋃ i ∈ {i | ∃ z ∈ jump T A i, f z ≠ 0}, {x : X | x ∈ B i ∧ f x ≠ 0}).Countable :=
        hcount.biUnion fun i _ => hsp i f
      apply hu.mono
      rintro x ⟨hx,hfx⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hb' := hb i hi
      exact mem_iUnion₂.mpr ⟨i, ⟨x, ⟨hb'.2, hb'.1.2⟩, hfx⟩, hi, hfx⟩
    · have hpart (i) (x : X) (hx : x ∈ jump T A i) (hxz : x ∈ Z) : x ∈ Hull (⋃ i, B i) :=
        mono (subset_iUnion B i) (hcl i x hx.1 ⟨hxz,hx.2⟩)
      exact fun x hx hxz => Support.join hm hk ha hp (closed _) hpart x (mono hall hx) hxz

end BL.F8.Support
