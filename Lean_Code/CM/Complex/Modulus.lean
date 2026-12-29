import Lean_Code.CM.Complex.Space
import Lean_Code.Core.Band.Defs

/-!
# The lattice modulus on the complexification of an AM-space

The modulus is the least upper bound in the real part of all rotated
real parts. Finite nets in the closed disk and the AM norm identity
give its existence even without Dedekind completeness.
-/

open Filter Topology Set
open scoped Classical
noncomputable section

namespace BL.CM.Cx

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]

omit [NormedSpace ℝ X] in
private lemma pos_bound {x y : X} (h : x ≤ y) : ‖x⁺‖ ≤ ‖y‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (posPart_nonneg x), posPart_def]
  exact sup_le (h.trans (le_abs_self _)) (abs_nonneg _)

omit [NormedSpace ℝ X] [HasSolidNorm X] in
private lemma join_bound (ham : BL.IsAMSpace X) {s : Finset X} (hs : s.Nonempty)
    (y : X) (r : ℝ) (h : ∀ x ∈ s, ‖(x - y)⁺‖ ≤ r) :
    ‖(s.sup' hs id - y)⁺‖ ≤ r := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => rw [Finset.sup'_singleton]; exact h x (Finset.mem_singleton_self _)
  | cons x s hx hs ih =>
    rw [Finset.sup'_cons hs, id_eq, sup_sub]
    have he (a b : X) : (a ⊔ b)⁺ = a⁺ ⊔ b⁺ := by
      rw [posPart_def, posPart_def, posPart_def, sup_sup_sup_comm a 0 b 0, sup_idem]
    rw [he, ham _ _ (posPart_nonneg _) (posPart_nonneg _)]
    exact max_le (h _ (Finset.mem_cons_self _ _)) (ih fun z hz => h _ (Finset.mem_cons.mpr (.inr hz)))

omit [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] in
private lemma join_net {A : Set X} (hc : IsCompact A) (hz : 0 ∈ A)
    {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset X), ↑s ⊆ A ∧ (0:X) ∈ s ∧ ∀ x ∈ A, ∃ y ∈ s, ‖x-y‖ ≤ r := by
  obtain ⟨D,hD,hf,hcov⟩ := hc.elim_finite_subcover_image (b := A) (c := fun a => Metric.ball a r)
    (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self hr⟩)
  refine ⟨insert 0 hf.toFinset, ?_, Finset.mem_insert_self _ _, fun x hx => ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with h|h
    · exact h.symm ▸ hz
    · exact hD (hf.mem_toFinset.mp h)
  · obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨y,Finset.mem_insert_of_mem (hf.mem_toFinset.mpr hy),
      by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hd).le⟩

omit [NormedSpace ℝ X] in
private lemma compact_lub [CompleteSpace X] (ham : BL.IsAMSpace X)
    {A : Set X} (hc : IsCompact A) (hz : 0 ∈ A) {C : ℝ} (hC : ∀ x ∈ A, ‖x‖ ≤ C) :
    ∃ u, IsLUB A u ∧ ‖u‖ ≤ C := by
  let δ (n : ℕ) := (1/2 : ℝ)^n
  have ht : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ha : Antitone δ := fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  choose s hs h0 happ using fun n => join_net hc hz (show 0 < δ n from by unfold δ; positivity)
  have hne (n) : (s n).Nonempty := ⟨0,h0 n⟩
  let u (n) := (s n).sup' (hne n) id
  have hub (n : ℕ) (x : X) (hx : x ∈ s n) : x ≤ u n := Finset.le_sup' id hx
  have hbound (n) : ‖u n‖ ≤ C := by
    have hh := join_bound ham (hne n) 0 C (fun x hx => by
      rw [sub_zero]; exact (pos_bound le_rfl).trans (hC x (hs n hx)))
    change ‖(u n - 0)⁺‖ ≤ C at hh
    rwa [sub_zero, posPart_eq_self.mpr (hub n 0 (h0 n))] at hh
  have hp (m n) : ‖(u m - u n)⁺‖ ≤ δ n := by
    apply join_bound ham
    intro x hx
    obtain ⟨y,hy,he⟩ := happ n x (hs m hx)
    exact (pos_bound (sub_le_sub_left (hub n y hy) x)).trans he
  have hu : CauchySeq u := by
    apply cauchySeq_of_le_tendsto_0 (fun n => δ n + δ n)
    · intro m n N hm hn
      rw [dist_eq_norm]
      have h := norm_sub_le (u m - u n)⁺ (u m - u n)⁻
      rw [posPart_sub_negPart, negPart_def, neg_sub, ← posPart_def] at h
      exact h.trans (add_le_add ((hp m n).trans (ha hn)) ((hp n m).trans (ha hm)))
    · simpa only [zero_add] using ht.add ht
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨v, ⟨?_,?_⟩, le_of_tendsto hv.norm (Eventually.of_forall hbound)⟩
  · intro x hx
    choose y hy he using fun n => happ n x hx
    have hh : Tendsto y atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact he n)
    exact le_of_tendsto_of_tendsto hh hv (Eventually.of_forall fun n => hub n _ (hy n))
  · intro b hb
    exact le_of_tendsto hv (Eventually.of_forall fun n =>
      Finset.sup'_le (hne n) id (fun x hx => hb (hs n hx)))

/-- The order modulus of a complex vector is computed in the real part. -/
def IsModulus (z : Cx X) (m : X) : Prop :=
  IsLUB (run z '' Metric.closedBall (0:ℂ) 1) m

omit [IsOrderedAddMonoid X] [HasSolidNorm X] in
lemma IsModulus.bounds {z : Cx X} {m : X} (hm : IsModulus z m) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    |run z a| ≤ m := by
  apply abs_le'.mpr
  constructor
  · exact hm.1 (mem_image_of_mem _ (by simpa using ha))
  · rw [← map_neg]
    exact hm.1 (mem_image_of_mem _ (by simpa using ha))

omit [HasSolidNorm X] in
lemma IsModulus.nonneg {z : Cx X} {m : X} (hm : IsModulus z m) : 0 ≤ m :=
  (abs_nonneg _).trans (hm.bounds 1 (by simp))

theorem has_modulus [CompleteSpace X] (ham : BL.IsAMSpace X) (z : Cx X) :
    ∃ m : X, IsModulus z m ∧ ‖m‖ = ‖z‖ := by
  have hc := (isCompact_closedBall (0:ℂ) 1).image (run z).continuous
  have hz : (0:X) ∈ run z '' Metric.closedBall (0:ℂ) 1 := ⟨0,by simp, map_zero _⟩
  have hb : ∀ x ∈ run z '' Metric.closedBall (0:ℂ) 1, ‖x‖ ≤ ‖z‖ := by
    rintro _ ⟨a,ha,rfl⟩
    exact ((run z).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by simpa using ha))
  obtain ⟨m, hm, hn⟩ := compact_lub ham hc hz hb
  refine ⟨m,hm, le_antisymm hn ?_⟩
  change ‖run z‖ ≤ ‖m‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  by_cases ha : a = 0
  · simp [ha]
  have hp := norm_pos_iff.mpr ha
  have he : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hu := (show IsModulus z m from hm).bounds _ he.le
  have hh := norm_le_norm_of_abs_le_abs (hu.trans (le_abs_self _))
  rwa [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_comm ‖a‖] at hh

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y]

omit [HasSolidNorm X] in
private lemma positive (ι : X →L[ℝ] Y) (ha : ∀ x, ι |x| = |ι x|) :
    Monotone ι := by
  intro x y h
  apply sub_nonneg.mp
  rw [← map_sub, ← abs_of_nonneg (sub_nonneg.mpr h), ha]
  exact abs_nonneg _

omit [HasSolidNorm X] in
private lemma reflect (ι : X →L[ℝ] Y) (hi : Function.Injective ι)
    (ha : ∀ x, ι |x| = |ι x|) {x y : X} (h : ι x ≤ ι y) : x ≤ y := by
  have hh : |y-x| = y-x := hi (by rw [ha,map_sub,abs_of_nonneg (sub_nonneg.mpr h)])
  exact sub_nonneg.mp (hh ▸ abs_nonneg (y-x))

omit [HasSolidNorm X] in
lemma map_modulus (ι : X →L[ℝ] Y) (hi : Function.Injective ι)
    (ha : ∀ x, ι |x| = |ι x|) (hI : BL.IsLatticeIdeal ι.range)
    {z : Cx X} {m : X} {n : Y} (hm : IsModulus z m) (hn : IsModulus (extend ι z) n) :
    ι m = n := by
  have hle : n ≤ ι m := by
    apply hn.2
    rintro _ ⟨a,ha',rfl⟩
    exact positive ι ha (hm.1 (mem_image_of_mem _ ha'))
  have hmem : n ∈ ι.range :=
    hI (show ι m ∈ ι.range from mem_range_self _) (by
      rw [abs_of_nonneg hn.nonneg]; exact hle.trans (le_abs_self _))
  obtain ⟨u,rfl⟩ := hmem
  apply le_antisymm _ hle
  apply positive ι ha
  apply hm.2
  rintro _ ⟨a,ha',rfl⟩
  exact reflect ι hi ha (hn.1 (mem_image_of_mem _ ha'))

omit [IsOrderedAddMonoid Y] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] in
lemma ideal_complex (ι : X →L[ℝ] Y) (hI : BL.IsLatticeIdeal ι.range)
    {z : Cx Y} {m : Y} (hm : IsModulus z m) {u : X} (h : m ≤ ι u) :
    z ∈ range (extend ι) := by
  have hmem (a : ℂ) (ha : ‖a‖ ≤ 1) : run z a ∈ ι.range :=
    hI (show ι u ∈ ι.range from mem_range_self _) ((hm.bounds a ha).trans
      (h.trans (le_abs_self _)))
  exact complex_range ι (hmem 1 (by simp)) (hmem (-Complex.I) (by simp))

omit [HasSolidNorm X] in
lemma IsModulus.rotations [PosSMulMono ℝ X] {z : Cx X} {m : X} (hm : IsModulus z m) :
    IsLUB ((fun a : ℂ => re X (a • z)) '' {a | ‖a‖ = 1}) m := by
  have he (a : ℂ) : re X (a • z) = run z a := by rw [re_def,run_smul,mul_one]
  simp only [he]
  refine ⟨?_,fun u hu => hm.2 ?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (le_abs_self _).trans (hm.bounds _ (le_of_eq ha))
  · have hb (a : ℂ) (ha : ‖a‖ = 1) : run z a ≤ u := hu (mem_image_of_mem _ ha)
    have h0 : 0 ≤ u := by
      have hh := hb (-1) (by simp)
      rw [map_neg] at hh
      exact (abs_nonneg _).trans (abs_le'.mpr ⟨hb 1 norm_one,hh⟩)
    rintro _ ⟨a,ha,rfl⟩
    by_cases h : a = 0
    · simpa [h] using h0
    have hp := norm_pos_iff.mpr h
    have hh := hb (‖a‖⁻¹ • a) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])
    rw [map_smul] at hh
    have ht := smul_le_smul_of_nonneg_left hh hp.le
    rw [smul_inv_smul₀ hp.ne'] at ht
    exact ht.trans (smul_le_of_le_one_left h0 (by simpa using ha))

end BL.CM.Cx
