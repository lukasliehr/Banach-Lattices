import Lean_Code.Dyadic.Bands.Defs

/-! # Second adjoints and one fixed scalar ultralimit -/

open Filter Topology Set BL.Q8
open scoped BL
noncomputable section
namespace BL.FX

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Retr (P : Bidual E →L[ℝ] E) : Prop := ∀ x, P (incl E x) = x

def adj (T : E →L[ℝ] F) : Dual F →L[ℝ] Dual E :=
  LinearMap.mkContinuous
    { toFun := fun f : Dual F => f.comp T
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ‖T‖
    (fun f => (f.opNorm_comp_le T).trans_eq (mul_comm ..))

def second (T : E →L[ℝ] F) : Bidual E →L[ℝ] Bidual F := adj (adj T)

theorem adj_norm (T : E →L[ℝ] F) : ‖adj T‖ ≤ ‖T‖ :=
  (adj T).opNorm_le_bound (norm_nonneg _) fun f =>
    (f.opNorm_comp_le T).trans_eq (mul_comm ..)

theorem second_norm (T : E →L[ℝ] F) : ‖second T‖ ≤ ‖T‖ :=
  (adj_norm (adj T)).trans (adj_norm T)

@[simp] theorem second_incl (T : E →L[ℝ] F) (x : E) :
    second T (incl E x) = incl F (T x) := rfl

theorem second_pos [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    (T : E →L[ℝ] F) (hT : ∀ x, 0 ≤ x → 0 ≤ T x) (z : Bidual E) (hz : 0 ≤ z) :
    0 ≤ second T z :=
  dual_nonneg_iff.mpr fun f hf => dual_nonneg_iff.mp hz (adj T f)
    (dual_nonneg_iff.mpr fun x hx => dual_nonneg_iff.mp hf _ (hT x hx))

theorem dual_factor (h : BL.IsComplementedIn E (Dual F)) :
    ∃ P : Bidual E →L[ℝ] E, Retr P := by
  obtain ⟨A,B,hBA⟩ := h
  let C : Bidual (Dual F) →L[ℝ] Dual F := adj (E := F) (F := Bidual F) (incl F)
  refine ⟨B.comp (C.comp (second A)),fun x => ?_⟩
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,second_incl]
  have he : C (incl (Dual F) (A x)) = A x := ContinuousLinearMap.ext fun _ => rfl
  rw [he,hBA]

def WLimit (a : ℕ → E) (z : Bidual E) : Prop :=
  ∀ f : Dual E, Tendsto (fun n => f (a n)) (hyperfilter ℕ).toFilter (𝓝 (z f))

namespace WLimit

theorem bound {a : ℕ → E} {z : Bidual E} (h : WLimit a z) {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ b) : ‖z‖ ≤ b := by
  apply z.opNorm_le_bound hb
  intro f
  apply le_of_tendsto (h f).norm
  filter_upwards [ha.filter_mono Nat.hyperfilter_le_atTop] with n hn
  exact (f.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (mul_comm ..))

theorem unique {a : ℕ → E} {z z' : Bidual E} (h : WLimit a z) (h' : WLimit a z') : z = z' :=
  ContinuousLinearMap.ext fun f => tendsto_nhds_unique (h f) (h' f)

theorem exists_of_bound (a : ℕ → E) (ha : ∀ n, ‖a n‖ ≤ 1) : ∃ z, WLimit a z := by
  have H (f : Dual E) : ∃ r : ℝ, ‖r‖ ≤ ‖f‖ ∧
      Tendsto (fun n => f (a n)) (hyperfilter ℕ).toFilter (𝓝 r) := by
    obtain ⟨r,hr,ht⟩ := (isCompact_closedBall (0 : ℝ) ‖f‖).ultrafilter_le_nhds'
      (Ultrafilter.map (fun n => f (a n)) (hyperfilter ℕ)) (by
        rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
        refine Eventually.of_forall fun n => ?_
        change f (a n) ∈ Metric.closedBall (0 : ℝ) ‖f‖
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (ha n)))
    rw [Metric.mem_closedBall,dist_zero_right] at hr
    rw [Ultrafilter.coe_map] at ht
    exact ⟨r,hr,ht⟩
  choose L hb ht using H
  let z : Dual E →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique (ht (f+g)) ((ht f).add (ht g))
      map_smul' := fun c f => tendsto_nhds_unique (ht (c • f)) ((ht f).const_mul c) }
  exact ⟨z.mkContinuous 1 (fun f => (hb f).trans_eq (one_mul _).symm),ht⟩

theorem const (x : E) : WLimit (fun _ => x) (incl E x) := fun _ => tendsto_const_nhds

theorem map {a : ℕ → E} {z : Bidual E} (h : WLimit a z) (T : E →L[ℝ] F) :
    WLimit (fun n => T (a n)) (second T z) := fun f => h (adj T f)

theorem sub {a b : ℕ → E} {z w : Bidual E} (h : WLimit a z) (h' : WLimit b w) :
    WLimit (fun n => a n - b n) (z-w) := by
  intro f
  simp only [map_sub,sub_apply]
  exact (h f).sub (h' f)

theorem smul {a : ℕ → E} {z : Bidual E} (h : WLimit a z) (c : ℝ) :
    WLimit (fun n => c • a n) (c • z) := by
  intro f
  simp only [map_smul,smul_apply]
  exact (h f).const_mul c

theorem sum {I : Type} (s : Finset I) {a : I → ℕ → E} {z : I → Bidual E}
    (h : ∀ i, WLimit (a i) (z i)) :
    WLimit (fun n => ∑ i ∈ s, a i n) (∑ i ∈ s, z i) := by
  intro f
  simp only [map_sum,sum_apply]
  exact tendsto_finsetSum s fun i _ => h i f

end WLimit
end BL.FX
