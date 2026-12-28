import Lean_Code.Dyadic.Basis.Disjoint
import Lean_Code.Dyadic.Basis.Projections
import Lean_Code.Dyadic.Statements

/-! # From a complemented disjoint sequence in the dual to one in the primal -/

open Filter Topology
open scoped BL
noncomputable section

namespace BL.Q6
open BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem choose_eval {f : Dual X} (h : f ≠ 0) : ∃ w, f w = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hzero
    exact h (ContinuousLinearMap.ext hzero)
  exact ⟨(f x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]⟩

private theorem component (g : ℕ → Dual X) (p : ℕ → Dual X →L[ℝ] Dual X)
    (hself : ∀ i, p i (g i) = g i) (hkill : ∀ i j, i ≠ j → p i (g j) = 0)
    (i : ℕ) {φ : Dual X}
    (hφ : φ ∈ (Submodule.span ℝ (Set.range g)).topologicalClosure) :
    ∃ c : ℝ, c • g i = p i φ := by
  let M := Submodule.span ℝ ({g i} : Set (Dual X))
  have hs : Submodule.span ℝ (Set.range g) ≤ M.comap (p i).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change p i (g j) ∈ M
    by_cases hj : i = j
    · rw [← hj,hself]
      exact Submodule.subset_span (Set.mem_singleton _)
    · rw [hkill i j hj]
      exact M.zero_mem
  apply Submodule.mem_span_singleton.mp
  exact (Submodule.span ℝ (Set.range g)).topologicalClosure_minimal hs
    (M.closed_of_finiteDimensional.preimage (p i).continuous) hφ

variable [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

private theorem compressed (hr : Reflexive X) (g : ℕ → Dual X) (hg : ∀ i, g i ≠ 0)
    (hd : Pairwise fun i j => DisjointVec (g i) (g j))
    (P : Dual X →L[ℝ] Dual X) (hp : ∀ i, P (g i) = g i)
    (hspan : ∀ φ, P φ ∈ (Submodule.span ℝ (Set.range g)).topologicalClosure) :
    ∃ u : ℕ → X, Pairwise (fun i j => DisjointVec (u i) (u j)) ∧
      (∀ i, g i (u i) = 1) ∧ (∀ i j, i ≠ j → g i (u j) = 0) ∧
      ∀ (s : Finset ℕ) (x : X), ‖∑ i ∈ s, g i x • u i‖ ≤ ‖P‖ * ‖x‖ := by
  let p := fun i => principalProj dual_complete (g i)
  have hband (i) : IsBandProjection (p i) := principalProj_is _ _
  have hor (i j) (h : i ≠ j) (φ : Dual X) : p i (p j φ) = 0 :=
    principal_orthogonal dual_complete (hd h) φ
  have hself (i) : p i (g i) = g i := principalProj_self _ _
  have hkill (i j) (h : i ≠ j) : p i (g j) = 0 :=
    principalProj_kill dual_complete (hd h.symm)
  choose w hw using fun i => choose_eval (hg i)
  choose u hu using fun i => hr ((incl X (w i)).comp ((p i).comp (P.comp (p i))))
  have he (i) (φ) : φ (u i) = p i (P (p i φ)) (w i) := DFunLike.congr_fun (hu i) φ
  refine ⟨u,?_,?_,?_,?_⟩
  · intro i j hij
    apply disjoint_of_incl
    apply (adj_band (hband i)).disjoint
    · apply ContinuousLinearMap.ext
      intro φ
      change p i φ (u i) = φ (u i)
      rw [he,(hband i).idem,← he]
    · apply ContinuousLinearMap.ext
      intro φ
      change p i φ (u j) = 0
      rw [he,hor j i hij.symm,map_zero,map_zero,zero_apply]
  · intro i
    rw [he,hself,hp,hself,hw]
  · intro i j hij
    rw [he,hkill j i hij.symm,map_zero,map_zero,zero_apply]
  · intro s x
    obtain ⟨f,hf,hfx⟩ := exists_dual_vector'' ℝ (∑ i ∈ s, g i x • u i)
    let z := ∑ i ∈ s, p i (P (p i f))
    have hz : z x = ‖∑ i ∈ s, g i x • u i‖ := by
      refine Eq.trans ?_ hfx
      unfold z
      rw [map_sum,_root_.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨c,hc⟩ := component g p hself hkill i (hspan (p i f))
      rw [map_smul,he,← hc,smul_apply,smul_apply,hw]
      simp only [smul_eq_mul]
      ring
    have hb : ‖z‖ ≤ ‖P‖ := (diagonal_bound p hband hor s P f).trans
      (mul_le_of_le_one_right (norm_nonneg _) hf)
    rw [← hz]
    exact (le_abs_self _).trans (z.le_of_opNorm_le hb x)

/-- A disjoint complemented sequence in the dual would give one in X.
The diagonal bound and convergence of norm-bounded disjoint sums replace
any assumptions about a measure representation. -/
theorem dualProjection [CompleteSpace X] (hr : Reflexive X) (hn : NoDisjointSpan X) :
    NoDisjointSpan (Dual X) := by
  intro g hg hd P hp hspan
  obtain ⟨u,hu,hdiag,hoff,hb⟩ := compressed hr g hg hd P hp hspan
  let A := fun i => (g i).smulRight (u i)
  have hs (x) : Summable (fun i => A i x) := by
    apply disjoint_summable hr _ _ (fun s => hb s x)
    intro i j hij
    exact (((hu hij).smul_left (g i x)).symm.smul_left (g j x)).symm
  obtain ⟨T,hT⟩ := sumMap A hs hb
  apply hn u _ hu T _ (fun z => sum_mem_span_closure u (fun i => g i z) (hT z))
  · intro i hi
    have he := hdiag i
    rw [hi,map_zero] at he
    exact zero_ne_one he
  · intro i
    have hzero : ∀ j, j ≠ i → A j (u i) = 0 := fun j hj => by
      change g j (u i) • u j = 0
      rw [hoff j i hj,zero_smul]
    exact ((hT (u i)).unique (hasSum_single i hzero)).trans
      (by change g i (u i) • u i = u i; rw [hdiag,one_smul])

end BL.Q6
