import Lean_Code.Free.Upgrade.Faces

/-!
# From positive lattice generators to weak compact linear generation

Rescale the generating sets and combine them. The rational lattice terms
in this union are dense, and each is a finite linear combination of
members of countably many weakly null families.
-/

namespace BL.F1

open Set Upgrade

/-- Countably many positive families, each weakly null off finite sets,
that generate a real normed lattice as a closed sublattice make the space
weakly compactly generated. -/
theorem upgrade {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    (G : ℕ → Set X) (hpos : ∀ n x, x ∈ G n → 0 ≤ x)
    (hnull : ∀ n (f : X →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
      {x : X | x ∈ G n ∧ ε ≤ |f x|}.Finite)
    (hgen : ∀ S : Submodule ℝ X, IsClosed (S : Set X) →
      (∀ n x, x ∈ G n → x ∈ S) → (∀ x ∈ S, |x| ∈ S) → S = ⊤) :
    WCG X := by
  let H := combined G
  have h0 : (0 : X) ∈ H := Or.inl rfl
  have hp (x : X) (hx : x ∈ H) : 0 ≤ x := by
    rcases hx with rfl | hx
    · exact le_rfl
    obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact smul_nonneg (weight_pos n y).le (hpos n y hy)
  have hn : OffFinite H := combined_null hnull
  have htop : Term.closedSpan H h0 = ⊤ := by
    apply hgen _ isClosed_closure
    · exact mem_of_combined (fun _ hz => subset_closure (Term.mem_values hz))
    · exact fun _ hx => Term.modulus_closed hx
  have hd : Dense (Term.values H) := by
    intro x
    change x ∈ Term.closedSpan H h0
    rw [htop]
    exact Submodule.mem_top
  exact wcg_of_null_sets (face H) (face_null hp hn) (hd.mono (values_subset_span H))

/-- The same criterion for families indexed by an arbitrary nonempty
countable type, avoiding any choice of enumeration by the caller. -/
theorem upgrade_countable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    {ι : Type*} [Countable ι] [Nonempty ι] (G : ι → Set X)
    (hpos : ∀ i x, x ∈ G i → 0 ≤ x) (hnull : ∀ i, OffFinite (G i))
    (hgen : ∀ S : Submodule ℝ X, IsClosed (S : Set X) →
      (∀ i x, x ∈ G i → x ∈ S) → (∀ x ∈ S, |x| ∈ S) → S = ⊤) :
    WCG X := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine upgrade (G ∘ e) (fun n => hpos (e n)) (fun n => hnull (e n)) ?_
  intro S hs hg ha
  refine hgen S hs ?_ ha
  intro i
  obtain ⟨n, rfl⟩ := he i
  exact hg n

end BL.F1
