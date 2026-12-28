import Lean_Code.Free.Represent.Cut

/-!
# Compact coordinates for a principal ideal

For a finite set of vectors, successively split the functional until every
piece evaluates each chosen modulus as the modulus of the evaluation. A piece
of positive mass at the order unit can be divided by this mass and recorded
in a fixed compact cube. A zero-mass piece vanishes on the whole ideal.
-/

open Filter Topology Set

namespace BL.F8.Rep

noncomputable section

abbrev Cube (X : Type*) := X → Icc (-1 : ℝ) 1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

open Classical in
private def radius (u x : X) : ℝ :=
  if h : BoundedBy u x then h.choose + 1 else 1

private theorem radius_pos (u x : X) : 0 < radius u x := by
  unfold radius
  split_ifs with h
  · exact add_pos_of_nonneg_of_pos h.choose_spec.1 one_pos
  · exact one_pos

/-- One compact coordinate for each possible vector of the principal ideal. -/
def coord (u x : X) : C(Cube X, ℝ) :=
  ⟨fun p => radius u x * (p x).val,
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply x))⟩

private def Decides (f : Form X) (x : X) : Prop := f |x| = |f x|

private theorem decides_split {f g : Form X} (hg : Monotone g) (hr : Monotone (f-g))
    {x : X} (h : Decides f x) : Decides g x ∧ Decides (f-g) x := by
  have ht := abs_add_le (g x) ((f-g) x)
  rw [sub_apply, add_sub_cancel] at ht
  have hu := mono_abs hg x
  have hv := mono_abs hr x
  simp only [sub_apply] at hv ⊢
  unfold Decides at *
  simp only [sub_apply]
  constructor <;> linarith

variable [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

private theorem ratio_bound (u : X) (hu : 0 ≤ u) (f : Form X) (hf : Monotone f)
    (x : X) (hx : BoundedBy u x) : |f x| ≤ f u * radius u x := by
  have h : |x| ≤ radius u x • u := by
    rw [radius, dif_pos hx]
    exact hx.choose_spec.2.trans
      (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu)
  exact (mono_abs hf _).trans ((hf h).trans_eq (by rw [map_smul, smul_eq_mul, mul_comm]))

/-- Realize a positive functional as one weighted point on the principal ideal. -/
private theorem atom (u : X) (hu : 0 ≤ u) (f : Form X) (hf : Monotone f) :
    ∃ p : Cube X, ∀ x, BoundedBy u x → f u * coord u x p = f x := by
  classical
  have one (x : X) : ∃ t : Icc (-1 : ℝ) 1, BoundedBy u x →
      f u * (radius u x * t.val) = f x := by
    by_cases hx : BoundedBy u x
    · have h := ratio_bound u hu f hf x hx
      rcases (mono_pos hf hu).eq_or_lt with he | hp
      · rw [← he, zero_mul] at h
        exact ⟨⟨0, by constructor <;> norm_num⟩, fun _ => by simp [abs_nonpos_iff.mp h]⟩
      · have hb := mul_pos hp (radius_pos u x)
        have hmem : |f x / (f u * radius u x)| ≤ 1 := by
          rw [abs_div, abs_of_pos hb, div_le_iff₀ hb, one_mul]
          exact h
        refine ⟨⟨_, abs_le.mp hmem⟩, fun _ => ?_⟩
        rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']
    · exact ⟨⟨0, by constructor <;> norm_num⟩, fun h => (hx h).elim⟩
  choose p hp using one
  exact ⟨p, hp⟩

variable [HasSolidNorm X]

private theorem split_sign (f : Form X) (hf : Monotone f) (x : X) :
    ∃ g : Form X, Monotone g ∧ Monotone (f-g) ∧ Decides g x ∧ Decides (f-g) x := by
  obtain ⟨g, hg, _, hr, he, hd⟩ := cut f hf x⁺ (posPart_nonneg x)
  have hn := hd x⁻ (negPart_nonneg _) (posPart_inf_negPart_eq_zero _)
  have hp : (f-g) x⁺ = 0 := by rw [sub_apply, he, sub_self]
  refine ⟨g, hg, hr, ?_, ?_⟩
  · calc
      g |x| = g x⁺ := by rw [← posPart_add_negPart x, map_add, hn, add_zero]
      _ = |g x| := by
        have h : g x = g x⁺ := by conv_lhs => rw [← posPart_sub_negPart x, map_sub, hn, sub_zero]
        rw [h, abs_of_nonneg (mono_pos hg (posPart_nonneg _))]
  · calc
      (f-g) |x| = (f-g) x⁻ := by rw [← posPart_add_negPart x, map_add, hp, zero_add]
      _ = |(f-g) x| := by
        have h : (f-g) x = -(f-g) x⁻ := by
          conv_lhs => rw [← posPart_sub_negPart x, map_sub, hp, zero_sub]
        rw [h, abs_neg, abs_of_nonneg (mono_pos hr (negPart_nonneg _))]

private theorem finite_chart (u : X) (hu : 0 ≤ u) (s : Finset X)
    (f : Form X) (hf : Monotone f) :
    ∃ L : C(Cube X, ℝ) →ₚ[ℝ] ℝ, L 1 = f u ∧
      ∀ x y z, BoundedBy u x → BoundedBy u y → BoundedBy u z →
        (x+y-z ∈ s ∨ Decides f (x+y-z)) →
        L |coord u x + coord u y - coord u z| = f |x+y-z| := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨p, hp⟩ := atom u hu f hf
    let L : C(Cube X, ℝ) →ₚ[ℝ] ℝ := {
      toFun := fun F => f u * F p
      map_add' := by intro F G; rw [ContinuousMap.add_apply, mul_add]
      map_smul' := by intro c F; simp [ContinuousMap.smul_apply, mul_left_comm]
      monotone' := fun _ _ h => mul_le_mul_of_nonneg_left (ContinuousMap.le_def.mp h p)
        (mono_pos hf hu) }
    refine ⟨L, by change f u * (1 : C(Cube X, ℝ)) p = _; simp, ?_⟩
    intro x y z hx hy hz h
    have he := h.resolve_left (Finset.notMem_empty _)
    change f u * (|coord u x + coord u y - coord u z|) p = _
    rw [ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ← abs_of_nonneg (mono_pos hf hu), ← abs_mul, mul_sub, mul_add,
      hp _ hx, hp _ hy, hp _ hz, he, map_sub, map_add]
  | @insert a s _ ih =>
    obtain ⟨g, hg, hr, hd, he⟩ := split_sign f hf a
    obtain ⟨L, hl, hL⟩ := ih g hg
    obtain ⟨R, hr', hR⟩ := ih (f-g) hr
    refine ⟨L+R, by rw [PositiveLinearMap.add_apply, hl, hr', sub_apply, add_sub_cancel], ?_⟩
    intro x y z hx hy hz h
    have h' : (x+y-z ∈ s ∨ Decides g (x+y-z)) ∧
        (x+y-z ∈ s ∨ Decides (f-g) (x+y-z)) := by
      rcases h with h | h
      · rcases Finset.mem_insert.mp h with ha | hs
        · rw [ha]
          exact ⟨Or.inr hd, Or.inr he⟩
        · exact ⟨Or.inl hs, Or.inl hs⟩
      · have h'' := decides_split hg hr h
        exact ⟨Or.inr h''.1, Or.inr h''.2⟩
    rw [PositiveLinearMap.add_apply, hL _ _ _ hx hy hz h'.1, hR _ _ _ hx hy hz h'.2,
      sub_apply, add_sub_cancel]

private theorem limit_functional {K α : Type*} [TopologicalSpace K] [CompactSpace K]
    (l : Ultrafilter α) (F : α → C(K, ℝ) →ₚ[ℝ] ℝ) (M : ℝ) (hM : ∀ i, F i 1 = M) :
    ∃ L : C(K, ℝ) →ₚ[ℝ] ℝ, ∀ h, Tendsto (fun i => F i h) (l : Filter α) (𝓝 (L h)) := by
  have hb (h : C(K, ℝ)) (i) : F i h ∈ Icc (-‖h‖ * M) (‖h‖ * M) := by
    have hab (x : K) : |h x| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
    have h₁ : (-‖h‖) • (1 : C(K, ℝ)) ≤ h := ContinuousMap.le_def.mpr (fun x => by
      simpa using (abs_le.mp (hab x)).1)
    have h₂ : h ≤ ‖h‖ • (1 : C(K, ℝ)) := ContinuousMap.le_def.mpr (fun x => by
      simpa using (abs_le.mp (hab x)).2)
    have hm : Monotone (F i) := (F i).monotone'
    constructor
    · simpa only [map_smul, hM, smul_eq_mul] using hm h₁
    · simpa only [map_smul, hM, smul_eq_mul] using hm h₂
  have limits (h : C(K, ℝ)) :
      ∃ r : ℝ, Tendsto (fun i => F i h) (l : Filter α) (𝓝 r) := by
    obtain ⟨r, _, hr⟩ := (isCompact_Icc (a := -‖h‖ * M) (b := ‖h‖ * M)).ultrafilter_le_nhds
      (l.map (fun i => F i h)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact Eventually.of_forall (hb h))
    exact ⟨r, hr⟩
  choose L hL using limits
  let T : C(K, ℝ) →ₚ[ℝ] ℝ := {
    toFun := L
    map_add' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hL (x+y)) ((hL x).add (hL y))
      (Eventually.of_forall (fun i => map_add (F i) x y))
    map_smul' := fun c x => tendsto_nhds_unique_of_eventuallyEq (hL (c • x))
      ((hL x).const_smul c) (Eventually.of_forall (fun i => map_smul (F i) c x))
    monotone' := fun x y h => le_of_tendsto_of_tendsto (hL x) (hL y)
      (Eventually.of_forall (fun i => (F i).monotone' h)) }
  exact ⟨T, hL⟩

private theorem chart_functional (u : X) (hu : 0 ≤ u) (f : Form X) (hf : Monotone f) :
    ∃ L : C(Cube X, ℝ) →ₚ[ℝ] ℝ, ∀ x y z,
      BoundedBy u x → BoundedBy u y → BoundedBy u z →
      L |coord u x + coord u y - coord u z| = f |x+y-z| := by
  choose F hF using fun s => finite_chart u hu s f hf
  let l := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨L, hL⟩ := limit_functional l F (f u) (fun s => (hF s).1)
  refine ⟨L, fun x y z hx hy hz => ?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq (hL _) tendsto_const_nhds
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop ({x+y-z} : Finset X)] with s h
  exact (hF s).2 x y z hx hy hz (Or.inl (h (Finset.mem_singleton_self _)))

open MeasureTheory
open scoped CompactlySupported

private theorem rmk {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (L : C(K, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ ∀ h : C(K, ℝ), (∫ x, h x ∂μ) = L h := by
  let T : C_c(K, ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun h => L h.toContinuousMap
    map_add' := fun h k => map_add L h.toContinuousMap k.toContinuousMap
    map_smul' := fun c h => map_smul L c h.toContinuousMap
    monotone' := fun _ _ h => L.monotone' h }
  refine ⟨RealRMK.rieszMeasure T, ⟨isCompact_univ.measure_lt_top⟩, fun h => ?_⟩
  exact RealRMK.integral_rieszMeasure T ⟨h, HasCompactSupport.of_compactSpace h⟩

/-- A single finite measure realizes all norms and additive relations on the
principal ideal. Three coordinates with coefficients 1, 1, -1 suffice. -/
theorem chart [MeasurableSpace (Cube X)] [BorelSpace (Cube X)]
    (u : X) (hu : 0 ≤ u) (f : Form X) (hf : Monotone f) :
    ∃ μ : Measure (Cube X), IsFiniteMeasure μ ∧ ∀ x y z,
      BoundedBy u x → BoundedBy u y → BoundedBy u z →
      (∫ p, |coord u x p + coord u y p - coord u z p| ∂μ) = f |x+y-z| := by
  obtain ⟨L, hL⟩ := chart_functional u hu f hf
  obtain ⟨μ, hμ, hi⟩ := rmk L
  refine ⟨μ, hμ, fun x y z hx hy hz => ?_⟩
  simpa only [ContinuousMap.abs_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply] using
    (hi |coord u x + coord u y - coord u z|).trans (hL x y z hx hy hz)

end
end BL.F8.Rep
