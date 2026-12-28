import Lean_Code.Dyadic.Bands.Average
import Lean_Code.Dyadic.Bands.Transport
import Lean_Code.Dyadic.Tests.Defs

/-! # Simultaneous central approximation for operators commuting modulo K -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

variable [CompleteSpace Y]

/-- Passing from one fixed sign to the whole family of signs uses
localization of both the input vector and its image under the operator. -/
theorem uniform_signs (hr : Q8.Reflexive Y) {φ : StrongDual ℝ Y} (hφ : StrictPositive φ)
    (A : Y →L[ℝ] Y) (v : ℕ → Y)
    (hv : Tendsto (fun n => φ |v n|) atTop (𝓝 0))
    (hw : Tendsto (fun n => φ |A (v n)|) atTop (𝓝 0))
    (ht : ∀ Q, IsBandProjection Q →
      Tendsto (fun n => ‖A (sign Q (v n)) - sign Q (A (v n))‖) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Q, IsBandProjection Q →
      ‖sign Q (A (sign Q (v n))) - A (v n)‖ ≤ ε := by
  by_contra he
  obtain ⟨g,hg,hlarge⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  push Not at hlarge
  choose C hc hbad using hlarge
  let w (i) := |v (g i)| + |A (v (g i))|
  have hw' : Tendsto (fun i => φ (w i)) atTop (𝓝 0) := by
    simpa only [w,map_add,Function.comp_def,zero_add] using (hv.add hw).comp hg
  let d (i : ℕ) := (1/2 : ℝ)^i
  obtain ⟨k,B,hk,hb,ho,h⟩ := localize_pos hφ hr w
    (fun i => add_nonneg (abs_nonneg _) (abs_nonneg _)) hw' d (fun _ => by unfold d; positivity)
  obtain ⟨P,hp,heq⟩ := paste hr.dedekind hb ho (C := C ∘ k) (fun _ => hc _)
  let z (i) := v (g (k i))
  have h₁ (i) : ‖sign P (z i) - sign (C (k i)) (z i)‖ ≤ 2 * d i :=
    (pasted_bound hp (hc _) (heq i) _).trans (mul_le_mul_of_nonneg_left
      (h i _ (le_add_of_nonneg_right (abs_nonneg _))).le (by norm_num))
  have h₂ (i) : ‖sign P (A (z i)) - sign (C (k i)) (A (z i))‖ ≤ 2 * d i :=
    (pasted_bound hp (hc _) (heq i) _).trans (mul_le_mul_of_nonneg_left
      (h i _ (le_add_of_nonneg_left (abs_nonneg _))).le (by norm_num))
  have h₃ : Tendsto (fun i => ‖A (sign P (z i)) - sign P (A (z i))‖) atTop (𝓝 0) :=
    ((ht P hp).comp hg).comp hk.tendsto_atTop
  have hd : Tendsto d atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have hlim := (((hd.const_mul 2).const_mul ‖A‖).add h₃).add (hd.const_mul 2)
  simp only [mul_zero,add_zero] at hlim
  obtain ⟨i,hi⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  let S := sign (C (k i))
  let T := sign P
  have he' : ‖A (S (z i)) - S (A (z i))‖ = ‖S (A (S (z i))) - A (z i)‖ := by
    rw [← sign_norm (hc (k i)) (A _ - S _),map_sub]
    change ‖S _ - sign (C (k i)) (sign (C (k i)) _)‖ = _
    rw [sign_involutive (hc _)]
  apply (hbad (k i)).not_ge
  change ‖S (A (S (z i))) - A (z i)‖ ≤ ε
  rw [← he']
  have hu : ‖A (S (z i) - T (z i))‖ ≤ ‖A‖ * (2 * d i) := by
    apply (A.le_opNorm _).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (h₁ _) (norm_nonneg _)
  rw [show A (S (z i)) - S (A (z i)) = A (S (z i) - T (z i)) +
    (A (T (z i)) - T (A (z i))) + (T (A (z i)) - S (A (z i))) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hu le_rfl)) (h₂ i)).trans hi.le)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The diagonal map is linear on the full operator algebra, so all
parent and child identities hold simultaneously. -/
theorem diagonal [TopologicalSpace.SeparableSpace Y] (hr : Q8.Reflexive Y)
    (P : Q8.Profile X) (U : X ≃L[ℝ] Y) :
    ∃ D : (Y →L[ℝ] Y) →ₗ[ℝ] (Y →L[ℝ] Y),
      D (ContinuousLinearMap.id ℝ Y) = ContinuousLinearMap.id ℝ Y ∧
      (∀ A, IsCentral (D A)) ∧ ∀ T : X →L[ℝ] X,
      (∀ B, IsBandProjection B → K P
        (T.comp (transport U (sign B)) - (transport U (sign B)).comp T)) →
      K P (T - transport U (D (transport U.symm T))) := by
  obtain ⟨D,hid,hcen,_,hb⟩ := central_average hr
  obtain ⟨φ,hφ⟩ := strictPositive_exists hr
  refine ⟨D,hid,hcen,?_⟩
  intro T hcom x hx
  let A := transport U.symm T
  let v := U ∘ x
  have hv : Tendsto (fun i => φ |v i|) atTop (𝓝 0) :=
    Q8.images P x hx.bounded hx.null U.toContinuousLinearMap φ hφ.1
  have he (i) : A (v i) = U (T (x i)) := by simp [A,v,transport_apply]
  have hw : Tendsto (fun i => φ |A (v i)|) atTop (𝓝 0) := by
    simp only [he]
    exact Q8.images P x hx.bounded hx.null (U.toContinuousLinearMap.comp T) φ hφ.1
  have ht (B) (hB : IsBandProjection B) :
      Tendsto (fun i => ‖A (sign B (v i)) - sign B (A (v i))‖) atTop (𝓝 0) := by
    have hu := (U.continuous.tendsto _).comp
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hcom B hB x hx))
    rw [map_zero] at hu
    apply tendsto_zero_iff_norm_tendsto_zero.mp
    apply hu.congr'
    filter_upwards with i
    change U (T _ - transport U (sign B) (T _)) = _
    rw [map_sub,apply_transport,he]
    rfl
  have hs : Tendsto (fun i => D A (v i) - A (v i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [uniform_signs hr hφ A v hv hw ht (ε/2) (half_pos hε)] with i hi
    rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
    exact (hb A _ _ _ hi).trans_lt (half_lt_self hε)
  have hl := (U.symm.continuous.tendsto _).comp hs.neg
  rw [neg_zero,map_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply hl.congr'
  filter_upwards with i
  change U.symm (-(D A (v i) - A (v i))) = _
  rw [neg_sub,map_sub,he,U.symm_apply_apply]
  rfl

end BL.Q3
