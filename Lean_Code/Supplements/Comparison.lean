import Lean_Code.Supplements.Comparison.Hilbert
import Lean_Code.Supplements.Comparison.Lattice
import Lean_Code.Free.Main
import Lean_Code.Free.Criterion

/-!
# Comparing weak compact generation by linear and by lattice operations

The Hilbert sum has a nonseparable Rademacher image in L¹. This rules
out weak Lindelöf determination of its free lattice by F8. The same
operator composed with the second projection works for the product
with the tree space from F1.
-/

open MeasureTheory TopologicalSpace

namespace BL.F1
universe u v

/-- A nonseparable L¹ image of the input excludes WLD of its free
lattice, hence also weak compact generation. -/
theorem not_wld_free_of_image {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
    (T : E →L[ℝ] Lp ℝ 1 μ) (ht : ¬IsSeparable (Set.range T)) :
    ¬F8.WLD (Free.{u,u} E) := by
  intro h
  have hh : F8.WLDAndSeparable.{u,v} E :=
    (F8.separableRangeIff E).mpr (F8.necessary h)
  exact ht (hh.2 Ω μ T)

theorem hilbert_free_comparison (Γ : Type u) [Uncountable Γ] :
    LWCG (Free.{u,u} ↥(lp (fun _ : Γ => ℝ) 2)) ∧
    ¬F8.WLD (Free.{u,u} ↥(lp (fun _ : Γ => ℝ) 2)) := by
  obtain ⟨hw,Ω,_,μ,_,T,_,ht⟩ := hilbertIntegralImage Γ
  exact ⟨hw.free_lwcg,not_wld_free_of_image T ht⟩

/-- A concrete second example is the supremum-norm product of the F1
tree space with the Hilbert space on the given uncountable set. -/
theorem tree_hilbert_comparison (Γ : Type u) [Uncountable Γ] :
    ¬WCG (Tree.E × ↥(lp (fun _ : Γ => ℝ) 2)) ∧
    ¬F8.WLD (Free.{u,u} (Tree.E × ↥(lp (fun _ : Γ => ℝ) 2))) ∧
    LWCG (Free.{u,u} (Tree.E × ↥(lp (fun _ : Γ => ℝ) 2))) := by
  let H := ↥(lp (fun _ : Γ => ℝ) 2)
  obtain ⟨hw,Ω,_,μ,_,T,_,ht⟩ := hilbertIntegralImage Γ
  refine ⟨?_,?_,free_product_lwcg free_wcg.lattice hw.free_lwcg⟩
  · intro h
    have hs : Function.Surjective (ContinuousLinearMap.fst ℝ Tree.E H) :=
      fun x => ⟨(x,0),rfl⟩
    exact treeNotWCG (h.of_denseRange _ hs.denseRange)
  · let U := T.comp (ContinuousLinearMap.snd ℝ Tree.E H)
    apply not_wld_free_of_image U
    intro hu
    apply ht
    apply hu.mono
    rintro _ ⟨y,rfl⟩
    exact ⟨(0,y),rfl⟩

/-- The free Banach lattice on an uncountable Hilbert sum is LWCG and
fails WCG. There is also a real Banach space such that both it and its
free lattice fail WCG while the latter is LWCG. -/
theorem lwcgNotWCG (Γ : Type u) [Uncountable Γ] :
    (LWCG (Free.{u,u} ↥(lp (fun _ : Γ => ℝ) 2)) ∧
     ¬WCG (Free.{u,u} ↥(lp (fun _ : Γ => ℝ) 2))) ∧
    ∃ (B : Type u) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B),
      ¬WCG B ∧ ¬WCG (Free.{u,u} B) ∧ LWCG (Free.{u,u} B) := by
  obtain ⟨hw,hn⟩ := hilbert_free_comparison Γ
  obtain ⟨hx,hy,hz⟩ := tree_hilbert_comparison Γ
  exact ⟨⟨hw,fun h => hn (F8.wcg h)⟩,Tree.E × ↥(lp (fun _ : Γ => ℝ) 2),
    inferInstance,inferInstance,inferInstance,hx,fun h => hy (F8.wcg h),hz⟩

end BL.F1
