import Lean_Code.Preduals.Coordinate
import Lean_Code.Preduals.Array.Predual
import Lean_Code.Preduals.Detection
import Lean_Code.Preduals.Transport
import Lean_Code.Preduals.Selection
import Lean_Code.Preduals.Selection.Growth
import Lean_Code.Preduals.Recovery
import Lean_Code.Preduals.Atoms

/-! # A3. A dual Banach space with no lattice predual up to isomorphism -/

open Cardinal
open scoped BL
namespace BL.A3
open Transport

theorem obstruction {D : Coordinate} {K : Type} {c : Coloring D K}
    (hc : StrongColoring c) (hr : (#K).IsRegular)
    (hE : #D.E < #K) (hH : #D.H < #K) (hℝ : #ℝ < #K)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (T : Arrays c ≃L[ℝ] StrongDual ℝ Y) : False := by
  have hs (i j : K) (h : R T i j) : R T j i := fun x y => (h y x).symm
  have he (i : K) : ∃ f : D.E → Set K, (∀ x, (f x).Countable) ∧
      ∀ j, ¬ R T i j → ∃ x, j ∈ f x := by
    refine ⟨fun x => {j | ∃ y, ¬DisjointVec (A T i x) (A T j y)}, detect T i, ?_⟩
    intro j h
    unfold R at h
    push Not at h
    exact h
  have hg : ∃ i, Selection.Good (Z T) (L T) i := by
    by_contra hb
    exact Selection.no_failure (L_pos T).le (estimates T)
      (selection hc hr hE hH hℝ (R T) hs he (Z T) (L T) hb)
  obtain ⟨i,hi⟩ := hg
  obtain ⟨U,M,hU⟩ := recovery D _ _ (controlled T hi)
  exact impossible D U M hU

/-- The order on the putative predual is entirely arbitrary. Even the
underlying Banach spaces cannot be isomorphic. -/
theorem main.{v} :
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X)
    (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G),
    ¬ TopologicalSpace.SeparableSpace X ∧ Nonempty (X ≃ₗᵢ[ℝ] StrongDual ℝ G) ∧
    ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y],
      ¬ Nonempty (X ≃L[ℝ] StrongDual ℝ Y) := by
  let D := coordinate
  let m := max (max #D.E #D.H) #ℝ
  obtain ⟨l,K,c,hl,h1,_,hk,hr,hc⟩ := coloring (Option D.H) m
  have ht : l < #K := (Order.lt_succ _).trans_eq hk.symm
  have hm := hl.trans ht
  have hE : #D.E < #K := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hm
  have hH : #D.H < #K := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hm
  have hℝ : #ℝ < #K := lt_of_le_of_lt (le_max_right _ _) hm
  have : Uncountable K := aleph0_lt_mk_iff.mp (aleph0_lt_aleph_one.trans (h1.trans ht))
  refine ⟨Arrays (D := D) c, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Arrays.Pre (D := D) c,
    inferInstance, inferInstance, inferInstance, Arrays.nonseparable _, ⟨Arrays.duality _⟩, ?_⟩
  intro Y _ _ _ _ _ _ _ h
  obtain ⟨T⟩ := h
  exact obstruction (D := D) hc hr hE hH hℝ T

end BL.A3

