import Lean_Code.Supplements.Generators.Compact
import Lean_Code.Free.Main
import Lean_Code.Core.Order

/-!
# Complementation and the moduli of canonical generators

Both consequences apply to the tree space used for F1. The target of a
complemented embedding may belong to any universe. For the generators no
boundedness assumption on the linearly dense set is needed.
-/

open Filter Topology
open scoped ENNReal

namespace BL.F1
universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- The extension of the embedding, followed by its left inverse,
is a bounded surjection onto the original space. -/
theorem IsFree.wcg_of_complemented {ι : E →ₗᵢ[ℝ] F} (hι : IsFree.{u,v,w} ι)
    (hc : IsComplementedIn E Y) (hw : WCG F) : WCG E := by
  obtain ⟨J,R,hRJ⟩ := hc
  obtain ⟨U,_,hU,_⟩ := hι.2 Y J
  have hs : Function.Surjective (R.comp U) :=
    fun x => ⟨ι x, by rw [ContinuousLinearMap.comp_apply,hU,hRJ]⟩
  exact hw.of_denseRange (R.comp U) hs.denseRange

theorem wcg_of_complemented (hc : IsComplementedIn E Y) (hw : WCG (Free.{u,u} E)) : WCG E :=
  (free E).wcg_of_complemented hc hw

/-- No Banach lattice contains a complemented copy of the witness for F1. -/
theorem noComplementation (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    [HasSolidNorm Y] : ¬IsComplementedIn Tree.E Y :=
  fun hc => treeNotWCG (wcg_of_complemented hc free_wcg)

/-- Test moduli of generators along every sequence of distinct members
of a set, using the weak topology on the free lattice. -/
def CanonicalNull (ι : E →ₗᵢ[ℝ] F) (G : Set E) : Prop :=
  ∀ x : ℕ → E, Function.Injective x → (∀ n, x n ∈ G) →
    Tendsto (fun n => toWeakSpace ℝ F |ι (x n)|) atTop (𝓝 0)

/-- Scalar evaluation at any functional detects all exceptional
generators for that functional. -/
theorem CanonicalNull.offFinite {ι : E →ₗᵢ[ℝ] F} {G : Set E} (h : CanonicalNull ι G)
    (he : ∀ f : E →L[ℝ] ℝ, ExtensionLaw ι f) : OffFinite G := by
  intro f ε hε
  obtain ⟨A,habs,hgen,_⟩ := he f
  let S := {x : E | x ∈ G ∧ ε ≤ |f x|}
  by_contra hinf
  let b := Set.Infinite.natEmbedding S hinf
  let x (n : ℕ) := (b n).val
  have hx : Function.Injective x := Subtype.val_injective.comp b.injective
  have ht := h x hx (fun n => (b n).property.1)
  have hc : Continuous (fun z : WeakSpace ℝ F => A ((toWeakSpace ℝ F).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ F).flip A
  have hu : Tendsto (fun n => A |ι (x n)|) atTop (𝓝 (A 0)) :=
    (hc.tendsto 0).comp ht
  simp only [map_zero,habs,hgen] at hu
  obtain ⟨n,hn⟩ := (hu.eventually_lt_const hε).exists
  exact hn.not_ge (b n).property.2

theorem CanonicalNull.wcg {ι : E →ₗᵢ[ℝ] F} {G : Set E} (h : CanonicalNull ι G)
    (he : ∀ f : E →L[ℝ] ℝ, ExtensionLaw ι f) (hd : Dense ((Submodule.span ℝ G) : Set E)) :
    WCG E :=
  ⟨insert 0 G, (h.offFinite he).compact, hd.mono (Submodule.span_mono (Set.subset_insert _ _))⟩

/-- For the ordinary free lattice the sequential hypothesis on a
linearly dense family already forces the input space to be WCG. -/
theorem wcg_of_canonical_generators {G : Set E} (hd : Dense ((Submodule.span ℝ G) : Set E))
    (h : CanonicalNull (delta.{u,u} E) G) : WCG E :=
  h.wcg ((free E).2 ℝ) hd

theorem noCanonicalGenerators :
    ¬∃ G : Set Tree.E, Dense ((Submodule.span ℝ G) : Set Tree.E) ∧
      CanonicalNull (F := Free.{0,0} Tree.E) (delta.{0,0} Tree.E) G := by
  rintro ⟨G,hd,h⟩
  exact treeNotWCG (wcg_of_canonical_generators hd h)

/-- The same obstruction applies at every exponent, including infinity. -/
theorem noCanonicalGeneratorsP (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬∃ G : Set Tree.E, Dense ((Submodule.span ℝ G) : Set Tree.E) ∧
      CanonicalNull (F := FreeP p Tree.E) (deltaP p Tree.E) G := by
  rintro ⟨G,hd,h⟩
  exact treeNotWCG (h.wcg ((freeP p Tree.E).2.2 ℝ (pConvex_real p)) hd)

end BL.F1
