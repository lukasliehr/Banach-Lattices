import Lean_Code.Dyadic.Bands.Signs
import Lean_Code.Dyadic.Bands.Transport
import Lean_Code.Dyadic.Basis.Compress

/-! # Atomic lines and complemented subsequences -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem IsCentral.scalar {A : Y →L[ℝ] Y} (h : IsCentral A)
    {P : Y →L[ℝ] Y} (hp : IsBandProjection P) {y : Y} (hy : P y = y)
    (hline : ∀ x, ∃ t : ℝ, P x = t • y) : ∃ t : ℝ, A y = t • y := by
  obtain ⟨t,ht⟩ := hline (A y)
  rw [h _ hp,hy] at ht
  exact ⟨t,ht⟩

/-- Bounded sequences supported on disjoint bands are weakly null by
order continuity in the dual. -/
theorem disjoint_weak_null (hr : Q8.Reflexive Y) {P : ℕ → Y →L[ℝ] Y}
    (hp : ∀ i, IsBandProjection (P i)) (ho : ∀ i j, i ≠ j → ∀ y, P i (P j y) = 0)
    {x : ℕ → Y} (hfix : ∀ n, P n (x n) = x n) {C : ℝ} (hb : ∀ i, ‖x i‖ ≤ C)
    (f : StrongDual ℝ Y) : Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
  let g (i) : StrongDual ℝ Y := |f|.comp (P i)
  let v (n) := ∑ i ∈ range n, g i
  have hg (i) : 0 ≤ g i := dual_nonneg_iff.mpr fun _ h =>
    dual_nonneg_iff.mp (abs_nonneg f) _ ((hp i).pos h)
  have hm : Monotone v := fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i _ _ => hg i)
  have hv (n) : v n ≤ |f| := by
    intro z hz
    have hu := (dual_mono_iff.mpr (abs_nonneg f)) ((finiteBands hp ho (range n)).le hz)
    simpa only [v,g,_root_.sum_apply,map_sum,ContinuousLinearMap.comp_apply] using hu
  have hnorm (n) : ‖v n‖ ≤ ‖f‖ := norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg (sum_nonneg (fun _ _ => hg _))).le.trans (hv n))
  obtain ⟨a,_,ha⟩ := hr.dual.increasing v hm ‖f‖ hnorm
  have ht : Tendsto g atTop (𝓝 0) := by
    have h := (ha.comp (tendsto_add_atTop_nat 1)).sub ha
    simpa only [Function.comp_def,v,sum_range_succ,add_sub_cancel_left,sub_self] using h
  have ht' : Tendsto (fun i => ‖g i‖ * C) atTop (𝓝 0) := by
    simpa using ht.norm.mul_const C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht'
  have hu := (g i).le_opNorm |x i|
  rw [norm_abs_eq_norm] at hu
  have he : g i |x i| = |f| |x i| := by
    simp only [g,ContinuousLinearMap.comp_apply,(hp i).map_abs,hfix]
  rw [he] at hu
  rw [Real.norm_eq_abs]
  exact ((abs_eval_le _ _).trans (Real.le_norm_self _)).trans
    (hu.trans (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)))

def atomicBands (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] : Set (Submodule ℝ Y) :=
  principalBand '' {a : Y | IsLatticeAtom a}

private theorem atomic_unit (hc : IsDedekindComplete Y) (U : X ≃L[ℝ] Y)
    {a : Y} (ha : IsLatticeAtom a) :
    ∃ z : X, ‖z‖ = 1 ∧ principalProj hc a (U z) = U z ∧
      ∀ y, ∃ t : ℝ, principalProj hc a y = t • U z := by
  let b := U.symm a
  have hb : b ≠ 0 := fun h => ha.1.ne' (U.symm.injective (h.trans (map_zero _).symm))
  have hn := norm_ne_zero_iff.mpr hb
  refine ⟨‖b‖⁻¹ • b,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  · simp only [b,map_smul,U.apply_symm_apply,principalProj_self]
  intro y
  have hm := principalProj_mem hc a y
  rw [ha.principalBand_eq hc] at hm
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨t*‖b‖,by rw [map_smul,← smul_smul,smul_inv_smul₀ hn,
    show U b = a from U.apply_symm_apply a,ht]⟩

theorem atomic_sequence (hr : Q8.Reflexive Y) (U : X ≃L[ℝ] Y)
    (hi : (atomicBands Y).Infinite) :
    ∃ (z : ℕ → X) (f : ℕ → StrongDual ℝ X),
      (∀ i, ‖z i‖ = 1) ∧ (∀ g : StrongDual ℝ X, Tendsto (fun i => g (z i)) atTop (𝓝 0)) ∧
      (∀ i, f i (z i) = 1) ∧ (∀ i j, i ≠ j → f i (z j) = 0) ∧
      (∀ i, ‖f i‖ ≤ ‖U.symm.toContinuousLinearMap‖ * ‖U.toContinuousLinearMap‖) ∧
      (∀ g : ℕ → ℕ, StrictMono g → ∃ Q : X →L[ℝ] X, (∀ i, Q (z (g i)) = z (g i)) ∧
        ∀ x, Q x ∈ (Submodule.span ℝ (Set.range (z ∘ g))).topologicalClosure) ∧
      ∀ A, IsCentral A → ∀ i, ∃ d : ℝ, transport U A (z i) = d • z i := by
  let b := hi.natEmbedding _
  choose a ha he using fun i => (b i).property
  have ha' (i) : IsLatticeAtom (a i) := ha i
  let hc := hr.dedekind
  let P (i) := principalProj hc (a i)
  have hp (i) : IsBandProjection (P i) := principalProj_is _ _
  have ho (i j) (h : i ≠ j) : ∀ x, P i (P j x) = 0 := by
    apply Q6.principal_orthogonal hc
    exact (ha' i).disjoint_of_ne_band (ha' j) hc fun e => h
      (b.injective (Subtype.ext ((he i).symm.trans (e.trans (he j)))))
  choose z hz hfix hline using fun i => atomic_unit hc U (ha' i)
  have hfix' (i) : P i (U (z i)) = U (z i) := hfix i
  choose l hl hn using fun i => exists_dual_vector ℝ (z i) ((hz i).trans_ne one_ne_zero)
  have hn' (i) : l i (z i) = 1 := by simpa [hz i] using hn i
  let f (i) := (l i).comp (transport U (P i))
  refine ⟨z,f,hz,?_,?_,?_,?_,?_,?_⟩
  · intro g
    have hb (i) : ‖U (z i)‖ ≤ ‖U.toContinuousLinearMap‖ :=
      (U.toContinuousLinearMap.le_opNorm _).trans_eq (by rw [hz,mul_one])
    have h := disjoint_weak_null hr hp ho hfix' hb (g.comp U.symm.toContinuousLinearMap)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      U.symm_apply_apply] using h
  · intro i
    simp only [f,ContinuousLinearMap.comp_apply,transport_apply,hfix',U.symm_apply_apply,hn']
  · intro i j hij
    change l i (U.symm (P i (U (z j)))) = 0
    rw [← hfix' j, ho i j hij, map_zero, map_zero]
  · intro i
    refine ((l i).opNorm_comp_le _).trans ?_
    rw [hl,one_mul]
    exact (transport_norm U (P i)).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (hp i).contractive) (norm_nonneg _))
  · intro g hg
    let B := bandUnion hc (P ∘ g)
    have hB : IsBandProjection B := bandUnion_is _ _
    refine ⟨transport U B,?_,?_⟩
    · intro i
      have h := ((hp (g i)).range_le_iff hB).mp (range_le_bandUnion hc (P ∘ g) i) (U (z (g i)))
      rw [hfix'] at h
      rw [transport_apply,h,U.symm_apply_apply]
    intro x
    have ht : HasSum (fun i => U.symm (P (g i) (U x))) (transport U B x) :=
      (hasSum_bands hr (P := P ∘ g) (fun _ => hp _)
        (fun i j h => ho _ _ (hg.injective.ne h)) (U x)).map U.symm U.symm.continuous
    apply (Submodule.span ℝ (Set.range (z ∘ g))).isClosed_topologicalClosure.mem_of_tendsto ht
    filter_upwards with s
    apply Submodule.le_topologicalClosure
    apply Submodule.sum_mem
    intro i _
    obtain ⟨t,h⟩ := hline (g i) (U x)
    change P (g i) (U x) = _ at h
    rw [h,map_smul,U.symm_apply_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  intro A hA i
  obtain ⟨t,ht⟩ := hA.scalar (hp i) (hfix' i) (hline i)
  exact ⟨t,by rw [transport_apply,ht,map_smul,U.symm_apply_apply]⟩


theorem finite_complement (hc : IsDedekindComplete Y) (hf : (atomicBands Y).Finite)
    {a : Y} (ha : IsLatticeAtom a) :
    ∃ R : Y →L[ℝ] Y, IsBandProjection R ∧ AtomlessOn R ∧
      R ≠ ContinuousLinearMap.id ℝ Y ∧ FiniteDimensional ℝ (bandCompl R).range := by
  have aux (s : Set (Submodule ℝ Y)) (hs : s.Finite) (hsub : s ⊆ atomicBands Y) :
      ∃ P : Y →L[ℝ] Y, IsBandProjection P ∧ FiniteDimensional ℝ (bandRange P) ∧
        ∀ V ∈ s, V ≤ bandRange P := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      refine ⟨0,IsBandProjection.zero,?_,by simp⟩
      have he : bandRange (0 : Y →L[ℝ] Y) = ⊥ := LinearMap.range_zero
      rw [he]; infer_instance
    | @insert V s hv hs ih =>
      obtain ⟨P,hp,hfd,hs'⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hsub)
      obtain ⟨b,hb,rfl⟩ := hsub (Set.mem_insert _ _)
      change IsLatticeAtom b at hb
      let Q := principalProj hc b
      have hq : IsBandProjection Q := principalProj_is _ _
      have hv : bandRange Q = principalBand b := principalProj_range _ _
      have hfd' : FiniteDimensional ℝ (bandRange Q) := by
        rw [hv,hb.principalBand_eq hc]
        exact Module.Finite.span_singleton _ _
      refine ⟨bandJoin P Q,hp.join hq,?_,?_⟩
      · rw [hp.range_join hq]; infer_instance
      intro W hw
      rw [hp.range_join hq]
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · rw [hv]; exact le_sup_right
      · exact (hs' W hw).trans le_sup_left
  obtain ⟨P,hp,hfd,hcover⟩ := aux _ hf Set.Subset.rfl
  have hna : AtomlessOn (bandCompl P) := by
    intro x hfix hx
    have hu : P x = x := (hp.mem_range_iff x).mp
      (hcover _ ⟨x,hx,rfl⟩ (mem_principalBand x))
    rw [bandCompl_apply,hu,sub_self] at hfix
    exact hx.1.ne hfix
  refine ⟨bandCompl P,hp.compl,hna,fun he => hna a (by rw [he]; rfl) ha,?_⟩
  rw [show bandCompl (bandCompl P) = P by unfold bandCompl; rw [sub_sub_cancel]]
  exact hfd

end BL.Q3
