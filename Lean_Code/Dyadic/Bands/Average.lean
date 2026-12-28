import Lean_Code.Dyadic.Bands.Signs

/-! # Finite sign averages and weak operator limits -/

open Filter Topology Finset
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

private abbrev Operator (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Y →L[ℝ] Y
private abbrev Band (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] :=
  {P : Operator Y // IsBandProjection P}

omit [Lattice Y] [PosSMulMono ℝ Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y] in
private theorem commute_of_sign {A P : Operator Y}
    (h : ∀ x, sign P (A x) = A (sign P x)) (x : Y) : P (A x) = A (P x) := by
  have hx := h x
  rw [sign_apply,sign_apply,map_sub,map_sub] at hx
  have h' : (2:ℝ) • (P (A x) - A (P x)) = 0 := by
    rw [two_smul]
    exact (show _ = (P (A x) - (A x - P (A x))) - (A (P x) - (A x - A (P x))) by
      abel).trans (sub_eq_zero.mpr hx)
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left (by norm_num))

omit [PosSMulMono ℝ Y] in
private theorem finite_average (s : Finset (Band Y)) :
    ∃ D : Operator Y →ₗ[ℝ] Operator Y,
      D (ContinuousLinearMap.id ℝ Y) = ContinuousLinearMap.id ℝ Y ∧
      (∀ A x, ‖D A x‖ ≤ ‖A‖ * ‖x‖) ∧
      (∀ A, ∀ P ∈ s, ∀ x, sign P.val (D A x) = D A (sign P.val x)) ∧
      ∀ (A : Operator Y) (x z : Y) (ε : ℝ),
        (∀ Q : Band Y, ‖sign Q.val (A (sign Q.val x)) - z‖ ≤ ε) →
        ∀ Q : Band Y, ‖sign Q.val (D A (sign Q.val x)) - z‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,rfl,fun A x => A.le_opNorm x,by simp,fun _ _ _ _ h => h⟩
  | @insert P s _ ih =>
    obtain ⟨D,hid,hn,hc,hb⟩ := ih
    let S := sign P.val
    let F : Operator Y →ₗ[ℝ] Operator Y :=
      { toFun := fun A => (1/2:ℝ) • (D A + S.comp ((D A).comp S))
        map_add' := by
          intro A B
          ext x
          simp only [map_add,smul_apply,add_apply,ContinuousLinearMap.comp_apply]
          module
        map_smul' := by
          intro r A
          ext x
          simp only [map_smul,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
            RingHom.id_apply]
          module }
    have hF (A x) : F A x = (1/2:ℝ) • (D A x + S (D A (S x))) := rfl
    have hs (x) : S (S x) = x := sign_involutive P.property x
    have hsn (x) : ‖S x‖ = ‖x‖ := sign_norm P.property x
    refine ⟨F,?_,?_,?_,?_⟩
    · ext x
      rw [hF,hid,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply,hs]
      module
    · intro A x
      have hu := norm_add_le (D A x) (S (D A (S x)))
      have hv := hn A (S x)
      rw [hsn] at hu hv
      rw [hF,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith only [hu,hv,hn A x]
    · intro A Q hQ x
      rw [hF,hF,map_smul,map_add]
      rcases mem_insert.mp hQ with rfl | hQ
      · change (1/2:ℝ) • (S _ + S (S _)) = (1/2:ℝ) • (D A (S x) + S (D A (S (S x))))
        rw [hs,hs,add_comm]
      have hcom (y) : sign Q.val (S y) = S (sign Q.val y) := signs_commute Q.property P.property y
      rw [hc _ _ hQ,hcom,hc _ _ hQ,hcom]
    intro A x z ε h Q
    obtain ⟨R,hR,he⟩ := sign_mul P.property Q.property
    let B := sign Q.val (D A (sign Q.val x))
    let C := sign R (D A (sign R x))
    have hu : ‖B - z‖ ≤ ε := hb _ _ _ _ h Q
    have hv : ‖C - z‖ ≤ ε := hb _ _ _ _ h ⟨R,hR⟩
    have he' : sign Q.val (F A (sign Q.val x)) - z =
        (1/2 : ℝ) • ((B-z) + (C-z)) := by
      rw [hF,map_smul,map_add]
      unfold B C S
      rw [he,he,signs_commute P.property Q.property (D A _)]
      module
    rw [he',norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hu,hv,norm_add_le (B-z) (C-z)]

section Limits

variable {ι : Type*}

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] [Lattice Y] in
private theorem weak_limit (hr : Q8.Reflexive Y) (l : Ultrafilter ι) (v : ι → Y)
    (M : ℝ) (hb : ∀ i, ‖v i‖ ≤ M) :
    ∃ x : Y, ∀ f : StrongDual ℝ Y, Tendsto (fun i => f (v i)) l (𝓝 (f x)) := by
  let F (i : ι) := (Q8.incl Y (v i)).toWeakDual
  have hK := WeakDual.isCompact_closedBall (0 : Q8.Bidual Y) M
  have hu : (l.map F : Filter _) ≤ 𝓟 (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : Q8.Bidual Y) M) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    apply Eventually.of_forall
    intro i
    change Q8.incl Y (v i) ∈ Metric.closedBall 0 M
    rw [Metric.mem_closedBall]
    exact (dist_zero_right (Q8.incl Y (v i))).le.trans ((Q8.incl_norm _).le.trans (hb i))
  obtain ⟨w,_,hw⟩ := hK.ultrafilter_le_nhds (l.map F) hu
  obtain ⟨x,hx⟩ := hr w.toStrongDual
  refine ⟨x,?_⟩
  intro f
  change Tendsto _ _ (𝓝 (Q8.incl Y x f))
  rw [hx,WeakDual.toStrongDual_apply]
  have ht : Tendsto F (l : Filter ι) (𝓝 w) := hw
  exact ((WeakDual.eval_continuous f).tendsto w).comp ht

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] [Lattice Y] in
private theorem weak_bound {l : Filter ι} [l.NeBot] {v : ι → Y} {x : Y}
    (ht : ∀ f : StrongDual ℝ Y, Tendsto (fun i => f (v i)) l (𝓝 (f x))) {M : ℝ}
    (hb : ∀ i, ‖v i‖ ≤ M) : ‖x‖ ≤ M := by
  obtain ⟨g,hg,hx⟩ := exists_dual_vector'' ℝ x
  change g x = ‖x‖ at hx
  rw [← hx]
  exact le_of_tendsto (ht g) (Eventually.of_forall fun i =>
    (Real.le_norm_self _).trans (((g.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hg)).trans (hb i)))

end Limits


omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] [Lattice Y] in
private theorem eq_of_dual {x y : Y} (h : ∀ f : StrongDual ℝ Y, f x = f y) : x = y :=
  sub_eq_zero.mp (weak_separate _ (fun f => by rw [map_sub,h,sub_self]))

omit [PosSMulMono ℝ Y] in
/-- One operator-valued averaging map works for all input operators.
For each vector, its value belongs to every closed ball containing all
conjugates evaluated at that vector. -/
theorem central_average (hr : Q8.Reflexive Y) :
    ∃ D : (Y →L[ℝ] Y) →ₗ[ℝ] (Y →L[ℝ] Y),
      D (ContinuousLinearMap.id ℝ Y) = ContinuousLinearMap.id ℝ Y ∧
      (∀ A, IsCentral (D A)) ∧ (∀ A : Y →L[ℝ] Y, ‖D A‖ ≤ ‖A‖) ∧
      ∀ (A : Y →L[ℝ] Y) (x z : Y) (ε : ℝ),
        (∀ Q, IsBandProjection Q → ‖sign Q (A (sign Q x)) - z‖ ≤ ε) →
        ‖D A x - z‖ ≤ ε := by
  choose F hid hn hc hb using fun s : Finset (Band Y) => finite_average s
  let l := Ultrafilter.of (atTop : Filter (Finset (Band Y)))
  choose v ht using fun (A : Operator Y) (x : Y) =>
    weak_limit hr l (fun s => F s A x) (‖A‖ * ‖x‖) (fun s => hn s A x)
  have hv (A : Operator Y) (x : Y) : ‖v A x‖ ≤ ‖A‖ * ‖x‖ :=
    weak_bound (ht A x) fun s => hn s A x
  let G (A : Operator Y) : Operator Y := LinearMap.mkContinuous
    { toFun := v A
      map_add' := by
        intro x y
        apply eq_of_dual
        intro f
        rw [map_add]
        exact tendsto_nhds_unique (ht A (x+y) f) (((ht A x f).add (ht A y f)).congr'
          (Eventually.of_forall fun s => by simp only [map_add]))
      map_smul' := by
        intro r x
        apply eq_of_dual
        intro f
        rw [RingHom.id_apply,map_smul]
        exact tendsto_nhds_unique (ht A (r • x) f) (((ht A x f).const_smul r).congr'
          (Eventually.of_forall fun s => by simp only [map_smul])) }
    ‖A‖ (hv A)
  let D : Operator Y →ₗ[ℝ] Operator Y :=
    { toFun := G
      map_add' := by
        intro A B
        ext x
        apply eq_of_dual
        intro f
        rw [add_apply,map_add]
        exact tendsto_nhds_unique (ht (A+B) x f) (((ht A x f).add (ht B x f)).congr'
          (Eventually.of_forall fun s => by simp only [map_add,add_apply]))
      map_smul' := by
        intro r A
        ext x
        apply eq_of_dual
        intro f
        rw [RingHom.id_apply,smul_apply,map_smul]
        exact tendsto_nhds_unique (ht (r • A) x f) (((ht A x f).const_smul r).congr'
          (Eventually.of_forall fun s => by simp only [map_smul,smul_apply])) }
  refine ⟨D,?_,?_,fun A => (D A).opNorm_le_bound (norm_nonneg _) (hv A),?_⟩
  · ext x
    apply eq_of_dual
    intro f
    apply tendsto_nhds_unique (ht _ _ f)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun s => by simp only [hid])
  · intro A P hp
    apply commute_of_sign
    intro x
    apply eq_of_dual
    intro f
    apply tendsto_nhds_unique (ht A x (f.comp (sign P)))
    apply (ht A (sign P x) f).congr'
    have hmem : ∀ᶠ s in (l : Filter (Finset (Band Y))), (⟨P,hp⟩ : Band Y) ∈ s :=
      (eventually_ge_atTop ({⟨P,hp⟩} : Finset (Band Y))).mono
        (fun _ hs => singleton_subset_iff.mp hs) |>.filter_mono (Ultrafilter.of_le _)
    filter_upwards [hmem] with s hs
    exact congrArg f (hc s A _ hs x).symm
  intro A x z ε h
  refine weak_bound (v := fun s => F s A x - z) (l := (l : Filter _)) ?_ ?_
  · intro f
    rw [map_sub]
    exact ((ht A x f).sub_const (f z)).congr' (Eventually.of_forall fun s => by simp only [map_sub])
  intro s
  have hh := hb s A x z ε (fun Q => h _ Q.property)
    ⟨ContinuousLinearMap.id ℝ Y,IsBandProjection.id⟩
  simpa only [sign_apply,ContinuousLinearMap.id_apply,sub_self,sub_zero] using hh

end BL.Q3
