import Lean_Code.Dyadic.Bands.Kernel

/-!
# Q3. Every Banach lattice isomorphic to the dyadic example is atomless

The hypotheses refer only to the original dyadic function norm. The
new lattice order enters through an arbitrary linear homeomorphism.
-/

open scoped BL
namespace BL.Q3
open Q8 Q8.Spec Q8.Spec.Space

theorem atomless {P : Spec} (h : P.SquareBound) (hr : P.Regular) (hl : P.Local) (hc : P.Chain)
    (ht : UniformTail (oneVector h) (φ P)) (hw : WeakTest P.profile)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    (U : P.Space ≃L[ℝ] Y) (a : Y) : ¬IsLatticeAtom a := by
  intro ha
  obtain ⟨_,hsep,_,hx,_⟩ := solution h hr hl hc ht
  let _ : TopologicalSpace.SeparableSpace Y := U.surjective.denseRange.separableSpace U.continuous
  let _ : TopologicalSpace.SeparableSpace (StrongDual ℝ P.Space) := hx.separableDual
  have hy := hx.transfer U
  have hf := atoms h hr hl hc ht hw U hy
  obtain ⟨R,hR,hna,hne,hfd⟩ := finite_complement hy.dedekind hf ha
  obtain ⟨I,x,Q,hI,hx',hs,hK,hk⟩ := branch_vectors hr hl hc (inessential hw) U hy hR hna hne hfd
  have hn := deep_null h hr ht (I := I) (fun i => (hI i).ge) hx' hs
  exact kernel_contradiction hr hl hc hw U hy hR hna hfd hx' hs hn hK hk

end BL.Q3
