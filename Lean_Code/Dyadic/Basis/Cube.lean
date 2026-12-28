import Lean_Code.Dyadic.Basis.Bounds

/-!
# A coefficient space on the compact cube

A finite coefficient family is represented by the function
t ↦ ∑ᵢ tᵢ aᵢ vᵢ. Its sup norm is the unconditional coefficient norm.
-/

open Filter Topology Classical
noncomputable section

namespace BL.Q6.Cube

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Masks (ι : Type*) := ι → Set.Icc (-1 : ℝ) 1

def mask (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, |c i| ≤ 1) : Masks ι :=
  fun i => if hi : i ∈ s then ⟨c i,abs_le.mp (hc i hi)⟩ else ⟨0,by norm_num⟩

theorem mask_apply (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, |c i| ≤ 1) (i : ι) :
    (mask s c hc i).val = if i ∈ s then c i else 0 := by
  unfold mask
  split <;> rfl

variable (v : ι → X)

def atom (i : ι) : C(Masks ι,X) := ⟨fun t => (t i).val • v i, by fun_prop⟩

def subspace : Submodule ℝ C(Masks ι,X) :=
  (Submodule.span ℝ (Set.range (atom v))).topologicalClosure

def space := ↥(subspace v)

instance : NormedAddCommGroup (space v) := inferInstanceAs (NormedAddCommGroup ↥(subspace v))
instance : NormedSpace ℝ (space v) := inferInstanceAs (NormedSpace ℝ ↥(subspace v))
instance [CompleteSpace X] : CompleteSpace (space v) :=
  inferInstanceAs (CompleteSpace ↥(Submodule.span ℝ (Set.range (atom v))).topologicalClosure)

def emb : space v →ₗᵢ[ℝ] C(Masks ι, X) :=
  ⟨(subspace v).subtype, fun _ => rfl⟩

def e (i : ι) : space v :=
  (show ↥(subspace v) from
    ⟨atom v i,Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))⟩)

theorem dense : Dense (Submodule.span ℝ (Set.range (e v)) : Set (space v)) := by
  intro x
  rw [(emb v).isometry.isEmbedding.closure_eq_preimage_closure_image]
  change emb v x ∈ closure ((emb v).toLinearMap '' ↑(Submodule.span ℝ (Set.range (e v))))
  rw [← Submodule.map_coe, Submodule.map_span,← Set.range_comp]
  exact (show ↥(subspace v) from x).property

def ev (t : Masks ι) : space v →L[ℝ] X :=
  (ContinuousMap.evalCLM ℝ t).comp (emb v).toContinuousLinearMap

theorem ev_e (i : ι) (t : Masks ι) : ev v t (e v i) = (t i).val • v i := rfl

def synth : space v →L[ℝ] X := ev v (fun _ => ⟨1,by norm_num⟩)

theorem synth_e (i : ι) : synth v (e v i) = v i := one_smul ℝ _

theorem atom_bound (s : Finset ι) (a : ι → ℝ) {C : ℝ}
    (hb : ∀ t ⊆ s, ‖∑ i ∈ t, a i • v i‖ ≤ C) :
    ‖∑ i ∈ s, a i • e v i‖ ≤ 2 * C := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb s le_rfl)
  let x := ∑ i ∈ s, a i • e v i
  change ‖emb v x‖ ≤ 2 * C
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖ev v t (∑ i ∈ s, a i • e v i)‖ ≤ _
  rw [map_sum]
  simp only [map_smul,ev_e,smul_comm (a _) (_ : ℝ)]
  exact signed_sum s (fun i => a i • v i) (fun i => (t i).val)
    (fun i _ => abs_le.mpr (t i).property) hb

theorem lift_sum [CompleteSpace X] {a : ι → ℝ} (ha : Summable (fun i => a i • v i)) :
    Summable (fun i => a i • e v i) := by
  refine summable_iff_vanishing_norm.mpr ?_
  intro ε hε
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp ha (ε / 3) (by positivity)
  refine ⟨s,fun t ht => ?_⟩
  exact lt_of_le_of_lt (atom_bound v t a (C := ε/3)
    (fun u hu => (hs u (ht.mono_left hu)).le)) (by linarith)

variable (hv : ∀ i, v i ≠ 0)

def test (i : ι) : X →L[ℝ] ℝ :=
  ‖v i‖⁻¹ • (exists_dual_vector'' ℝ (v i)).choose

theorem test_apply (hv : ∀ i, v i ≠ 0) (i : ι) : test v i (v i) = 1 := by
  change ‖v i‖⁻¹ * (exists_dual_vector'' ℝ (v i)).choose (v i) = 1
  rw [(exists_dual_vector'' ℝ (v i)).choose_spec.2]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv i))

def coord (i : ι) : space v →L[ℝ] ℝ :=
  (test v i).comp (ev v (mask {i} (fun _ => 1) (by simp)))

theorem ortho (hv : ∀ i, v i ≠ 0) (i j : ι) :
    coord v i (e v j) = (Pi.single j (1 : ℝ) : ι → ℝ) i := by
  rw [coord,ContinuousLinearMap.comp_apply,ev_e,mask_apply]
  by_cases hij : i = j
  · simp [hij,test_apply v hv]
  · simp [hij,Ne.symm hij]

theorem eval_mask (hv : ∀ i, v i ≠ 0) (x : space v) (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, |c i| ≤ 1) :
    ev v (mask s c hc) x = ∑ i ∈ s, (c i * coord v i x) • v i := by
  let T := ev v (mask s c hc)
  let U := ∑ i ∈ s, (c i • coord v i).smulRight (v i)
  have he : T = U := by
    have hs : Submodule.span ℝ (Set.range (e v)) ≤ (T - U).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change T (e v j) - U (e v j) = 0
      apply sub_eq_zero.mpr
      simp [T,U,ev_e,mask_apply,_root_.sum_apply,ortho v hv,Pi.single_apply,ite_smul]
    exact sub_eq_zero.mp (ContinuousLinearMap.ext fun y =>
      closure_minimal hs (T-U).isClosed_ker (dense v y))
  change T x = _
  rw [he]
  simp [U,_root_.sum_apply]

theorem contractive (hv : ∀ i, v i ≠ 0) (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, |c i| ≤ 1) (x : space v) :
    ‖∑ i ∈ s, (c i * coord v i x) • e v i‖ ≤ ‖x‖ := by
  let y := ∑ i ∈ s, (c i * coord v i x) • e v i
  change ‖emb v y‖ ≤ ‖x‖
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  let d := fun i => (t i).val * c i
  have hd : ∀ i ∈ s, |d i| ≤ 1 := by
    intro i hi
    unfold d
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.mpr (t i).property) (abs_nonneg _) (hc i hi)
  have he : ev v t y = ev v (mask s d hd) x := by
    rw [eval_mask v hv]
    unfold y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,ev_e,smul_smul]
    unfold d
    ring_nf
  change ‖ev v t y‖ ≤ _
  rw [he]
  exact (emb v x).norm_coe_le_norm _

def schauder (hv : ∀ i, v i ≠ 0) : UnconditionalSchauderBasis ι ℝ (space v) :=
  of_dense (e v) (coord v) (ortho v hv) (dense v) zero_le_one
    (by intro s x; simpa using contractive v hv s (fun _ => 1) (by simp) x)

theorem one (hv : ∀ i, v i ≠ 0) : OneUnconditional (schauder v hv) :=
  contractive v hv

end BL.Q6.Cube
