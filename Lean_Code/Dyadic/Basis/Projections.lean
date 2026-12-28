import Lean_Code.Dyadic.Basis.Embedding
import Lean_Code.Dyadic.Reflexive.Defs

/-! # Normalization, subsequences and the dual unconditional basis -/

open Filter Topology Classical
noncomputable section

namespace BL.Q6
open BL.Q8

variable {ι κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem sum_mem_span_closure (v : ι → X) (a : ι → ℝ) {y : X}
    (hy : HasSum (fun i => a i • v i) y) :
    y ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
  apply (Submodule.span ℝ _).isClosed_topologicalClosure.mem_of_tendsto hy
  exact Eventually.of_forall fun s => Submodule.le_topologicalClosure _
    (Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))

variable (b : UnconditionalSchauderBasis ι ℝ X)

theorem dense_basis : Dense (Submodule.span ℝ (Set.range b.basis) : Set X) :=
  fun x => sum_mem_span_closure b.basis (fun i => b.coord i x) (b.expansion x)

theorem normalize_preserving :
    ∃ B : UnconditionalSchauderBasis ι ℝ X, (∀ i, ‖B i‖ = 1) ∧
      (OneUnconditional b → OneUnconditional B) := by
  have hn (i) : ‖b i‖ ≠ 0 := norm_ne_zero_iff.mpr ((basis_of_schauder b).ne_zero i)
  have he (x : X) (i) : (‖b i‖ • b.coord i) x • ‖b i‖⁻¹ • b i = b.coord i x • b i := by
    rw [smul_apply,smul_eq_mul,smul_smul,mul_comm ‖b i‖,mul_assoc,mul_inv_cancel₀ (hn i),
      mul_one]
  refine ⟨⟨fun i => ‖b i‖⁻¹ • b i,fun i => ‖b i‖ • b.coord i,?_,?_⟩,?_,?_⟩
  · intro i j
    rw [smul_apply,map_smul,b.ortho]
    by_cases hij : i = j
    · simp [hij,hn]
    · simp [Pi.single_eq_of_ne hij]
  · intro x
    simpa only [he] using b.expansion x
  · intro i
    change ‖‖b i‖⁻¹ • b i‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (hn i)]
  · intro h s c hc x
    change ‖∑ i ∈ s, (c i * (‖b i‖ • b.coord i) x) • ‖b i‖⁻¹ • b i‖ ≤ ‖x‖
    simpa only [← smul_smul,he] using h s c hc x

include b in
theorem normalize : ∃ B : UnconditionalSchauderBasis ι ℝ X, ∀ i, ‖B i‖ = 1 :=
  (normalize_preserving b).imp fun _ h => h.1

universe u

theorem Embeds.normalized {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Embeds E) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (B : UnconditionalSchauderBasis ℕ ℝ Y), (∀ i, ‖B i‖ = 1) ∧
        OneUnconditional B ∧ IsComplementedIn E Y := by
  obtain ⟨Y,_,_,_,b,hb,hr⟩ := h
  obtain ⟨B,hB,hu⟩ := normalize_preserving b
  exact ⟨Y,inferInstance,inferInstance,inferInstance,B,hB,hu hb,hr⟩

variable [CompleteSpace X]

theorem multipliers :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, |c i| ≤ 1) →
      ∀ x : X, ‖∑ i ∈ s, (c i * b.coord i x) • b i‖ ≤ K * ‖x‖ := by
  obtain ⟨C,hC⟩ := b.exists_norm_proj_le
  have hc := (norm_nonneg _).trans (hC ∅)
  refine ⟨2 * C + 1,by positivity,?_⟩
  intro s c hc' x
  simp only [← smul_smul]
  apply le_trans (signed_sum s (fun i => b.coord i x • b i) c hc' (C := C * ‖x‖) ?_)
  · linarith [norm_nonneg x]
  · intro t _
    rw [← GeneralSchauderBasis.proj_apply]
    exact (b.proj t).le_of_opNorm_le (hC t) x

theorem projections (hn : ∀ i, ‖b i‖ = 1) :
    ∃ K : ℝ, 0 < K ∧ (∀ i, 1 ≤ ‖b.coord i‖ ∧ ‖b.coord i‖ ≤ K) ∧
      ∀ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, |c i| ≤ 1) →
        ∀ x : X, ‖∑ i ∈ s, (c i * b.coord i x) • b i‖ ≤ K * ‖x‖ := by
  obtain ⟨K,hK,hm⟩ := multipliers b
  refine ⟨K,hK,fun i => ⟨?_,?_⟩,hm⟩
  · simpa [b.ortho,hn] using (b.coord i).le_opNorm (b i)
  · apply ContinuousLinearMap.opNorm_le_bound _ hK.le
    intro x
    simpa [norm_smul,hn] using hm {i} (fun _ => 1) (by simp) x

theorem subsequence (e : κ → ι) (he : Function.Injective e) :
    ∃ P : X →L[ℝ] X, (∀ i, P (b (e i)) = b (e i)) ∧
      ∀ x, P x ∈ (Submodule.span ℝ (Set.range (b.basis ∘ e))).topologicalClosure := by
  let A := fun i => (b.coord (e i)).smulRight (b (e i))
  have hs (x) : Summable (fun i => A i x) := (b.expansion x).summable.comp_injective he
  obtain ⟨C,hC⟩ := b.exists_norm_proj_le
  have h (s : Finset κ) (x) : ‖∑ i ∈ s, A i x‖ ≤ C * ‖x‖ := by
    have hb := (b.proj (s.image e)).le_of_opNorm_le (hC _) x
    rw [GeneralSchauderBasis.proj_apply,Finset.sum_image he.injOn] at hb
    exact hb
  obtain ⟨P,hP⟩ := sumMap A hs h
  refine ⟨P,fun i => ?_,fun x => sum_mem_span_closure (b.basis ∘ e)
    (fun i => b.coord (e i) x) (hP x)⟩
  have hzero : ∀ j, j ≠ i → A j (b (e i)) = 0 := by
    intro j hji
    simp [A,b.ortho,he.ne hji]
  have hi := (hP (b (e i))).unique (hasSum_single i hzero)
  simpa [A,b.ortho] using hi

omit [CompleteSpace X] in
theorem dense_coord (hr : Reflexive X) :
    Dense (Submodule.span ℝ (Set.range b.coord) : Set (Dual X)) := by
  let M := (Submodule.span ℝ (Set.range b.coord)).topologicalClosure
  let _ : IsClosed (M : Set (Dual X)) := (Submodule.span ℝ _).isClosed_topologicalClosure
  intro f
  obtain ⟨ψ,_,hψ⟩ := exists_dual_vector'' ℝ (M.mkQL f)
  obtain ⟨x,hx⟩ := hr (ψ.comp M.mkQL)
  have he (i) : b.coord i x = 0 := by
    change incl X x (b.coord i) = 0
    have hq : M.mkQL (b.coord i) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
    rw [hx,ContinuousLinearMap.comp_apply,hq,map_zero]
  have hx0 : x = 0 := (b.expansion x).unique (by simp [he])
  apply (Submodule.Quotient.mk_eq_zero M).mp
  have hh : ψ (M.mkQL f) = 0 := by
    change (ψ.comp M.mkQL) f = 0
    rw [← hx,hx0,map_zero]
    rfl
  have hnorm : ‖M.mkQL f‖ = 0 := hψ.symm.trans hh
  exact (norm_eq_zero (a := M.mkQL f)).mp hnorm

omit [CompleteSpace X] in
theorem dual_proj_bound {s : Finset ι} {C : ℝ} (h : ‖b.proj s‖ ≤ C) (f : Dual X) :
    ‖∑ i ∈ s, f (b i) • b.coord i‖ ≤ C * ‖f‖ := by
  have he : ∑ i ∈ s, f (b i) • b.coord i = f.comp (b.proj s) := by
    ext x
    simp [GeneralSchauderBasis.proj_apply,_root_.sum_apply,mul_comm]
  rw [he,mul_comm]
  exact (f.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- The basis in the dual uses evaluation at the original vectors for
its coefficient functionals. -/
theorem dual_basis (hr : Reflexive X) :
    ∃ B : UnconditionalSchauderBasis ι ℝ (Dual X),
      B.basis = b.coord ∧ ∀ i, B.coord i = incl X (b i) := by
  obtain ⟨C,hC⟩ := b.exists_norm_proj_le
  have ho : ∀ i j, incl X (b i) (b.coord j) = (Pi.single j (1 : ℝ) : ι → ℝ) i := by
    intro i j
    change b.coord j (b i) = _
    rw [b.ortho]
    simp [Pi.single_apply,eq_comm]
  refine ⟨of_dense b.coord (fun i => incl X (b i)) ho (dense_coord b hr)
    ((norm_nonneg _).trans (hC ∅)) (fun s f => dual_proj_bound b (hC s) f),rfl,fun _ => rfl⟩

end BL.Q6
