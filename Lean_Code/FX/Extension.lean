import Lean_Code.FX.Dual

/-! # A positive contractive retraction for an order-unit norm

We extend the inverse of the canonical map as a positive linear relation.
Positivity on differences ensures that the relation is single-valued.
-/

open Filter Topology Set BL.Q8
open scoped BL
noncomputable section
namespace BL.FX

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private theorem dual_unit {e : E} (he : 0 ≤ e) (hu : ∀ x : E, |x| ≤ ‖x‖ • e)
    (f : Dual E) (hf : 0 ≤ f) : ‖f‖ ≤ f e := by
  apply f.opNorm_le_bound (dual_nonneg_iff.mp hf e he)
  intro x
  have hm := dual_mono_iff.mpr hf
  have h := hm (hu x)
  rw [map_smul,smul_eq_mul,mul_comm] at h
  rw [Real.norm_eq_abs,abs_le']
  refine ⟨(hm (le_abs_self x)).trans h,?_⟩
  rw [← map_neg]
  exact (hm (neg_le_abs x)).trans h

private theorem bidual_unit {e : E} (he : 0 ≤ e) (hu : ∀ x : E, |x| ≤ ‖x‖ • e)
    (z : Bidual E) : z ≤ incl E (‖z‖ • e) := by
  apply dual_le_iff.mpr
  intro f hf
  change z f ≤ f (‖z‖ • e)
  rw [map_smul,smul_eq_mul]
  have h := z.le_opNorm f
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left (dual_unit he hu f hf) (norm_nonneg _)))

private structure PartialInv (M : Set (Bidual E × E)) : Prop where
  fixed : ∀ x, (incl E x,x) ∈ M
  add : ∀ {z w x y}, (z,x) ∈ M → (w,y) ∈ M → (z+w,x+y) ∈ M
  smul : ∀ (c : ℝ) {z x}, (z,x) ∈ M → (c • z,c • x) ∈ M
  pos : ∀ {z x}, (z,x) ∈ M → 0 ≤ z → 0 ≤ x

namespace PartialInv

variable {M : Set (Bidual E × E)}

omit [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] in
private theorem neg_bid (c : ℝ) (z : Bidual E) : (-c) • z = -(c • z) := by
  apply ContinuousLinearMap.ext
  intro f
  change (-c) * z f = -(c * z f)
  rw [neg_mul]

private theorem neg (h : PartialInv M) {z x} (hx : (z,x) ∈ M) : (-z,-x) ∈ M := by
  have hh := h.smul (-1 : ℝ) hx
  rw [neg_bid, one_smul,neg_one_smul] at hh
  exact hh

private theorem mono (h : PartialInv M) {z w x y} (hx : (z,x) ∈ M)
    (hy : (w,y) ∈ M) (hle : z ≤ w) : x ≤ y := by
  have hmem : (w-z,y-x) ∈ M := by simpa [sub_eq_add_neg] using h.add hy (h.neg hx)
  exact sub_nonneg.mp (h.pos hmem (sub_nonneg.mpr hle))

private theorem unique (h : PartialInv M) {z x y} (hx : (z,x) ∈ M) (hy : (z,y) ∈ M) :
    x = y := le_antisymm (h.mono hx hy le_rfl) (h.mono hy hx le_rfl)

private theorem maximal :
    ∃ M : Set (Bidual E × E), Maximal PartialInv M := by
  let S := {M : Set (Bidual E × E) | PartialInv M}
  let graph := range (fun x : E => (incl E x,x))
  have g : PartialInv graph := by
    refine ⟨fun x => mem_range_self x,?_,?_,?_⟩
    · rintro _ _ _ _ ⟨x,hx⟩ ⟨y,hy⟩
      cases Prod.mk.inj hx
      cases Prod.mk.inj hy
      exact ⟨x+y,by simp_all⟩
    · rintro c _ _ ⟨x,hx⟩
      cases Prod.mk.inj hx
      exact ⟨c • x,by simp_all⟩
    · rintro z x ⟨y,hy⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
      exact (incl_nonneg _).mp
  have H (c : Set (Set (Bidual E × E))) (hc : c ⊆ S) (ht : IsChain (· ⊆ ·) c)
      (hn : c.Nonempty) : ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    obtain ⟨m,hm⟩ := hn
    have Hm {s} (hs : s ∈ c) : PartialInv s := hc hs
    refine ⟨⋃₀ c,?_,fun _ hs => subset_sUnion_of_mem hs⟩
    refine (show PartialInv (⋃₀ c) from ⟨fun x => ⟨m,hm,(Hm hm).fixed x⟩,?_,?_,?_⟩)
    · rintro _ _ _ _ ⟨s,hs,hx⟩ ⟨t,ht',hy⟩
      rcases ht.total hs ht' with h|h
      · exact ⟨t,ht',(Hm ht').add (h hx) hy⟩
      exact ⟨s,hs,(Hm hs).add hx (h hy)⟩
    · rintro a _ _ ⟨s,hs,hx⟩
      exact ⟨s,hs,(Hm hs).smul a hx⟩
    · rintro _ _ ⟨s,hs,hx⟩
      exact (Hm hs).pos hx
  obtain ⟨M,_,hm⟩ := zorn_subset_nonempty S H graph g
  exact ⟨M,hm⟩

private theorem total (hM : Maximal PartialInv M) (hd : BL.IsDedekindComplete E)
    {e : E} (he : 0 ≤ e) (hu : ∀ x : E, |x| ≤ ‖x‖ • e) (z : Bidual E) :
    ∃ x, (z,x) ∈ M := by
  have h := hM.1
  let A := {x : E | ∃ w ≤ z, (w,x) ∈ M}
  have hn : A.Nonempty := by
    have hw := bidual_unit he hu (-z)
    exact ⟨_,_,neg_le.mp hw,h.neg (h.fixed _)⟩
  have hb : BddAbove A := by
    refine ⟨‖z‖ • e,?_⟩
    rintro x ⟨w,hw,hx⟩
    exact h.mono hx (h.fixed _) (hw.trans (bidual_unit he hu z))
  obtain ⟨a,ha⟩ := hd _ hn hb
  have lower {w x} (hx : (w,x) ∈ M) (hw : w ≤ z) : x ≤ a := ha.1 ⟨_,hw,hx⟩
  have upper {w x} (hx : (w,x) ∈ M) (hw : z ≤ w) : a ≤ x := by
    apply ha.2
    rintro y ⟨u,hu',hy⟩
    exact h.mono hy hx (hu'.trans hw)
  let N := {p : Bidual E × E | ∃ (w : Bidual E) (x : E) (c : ℝ),
    (w,x) ∈ M ∧ p.1 = w + c • z ∧ p.2 = x + c • a}
  have hsub : M ⊆ N := fun ⟨w,x⟩ hx => ⟨w,x,0,hx,by simp,by simp⟩
  have hN : PartialInv N := by
    refine ⟨fun x => hsub (h.fixed x),?_,?_,?_⟩
    · rintro _ _ _ _ ⟨w,x,c,hx,rfl,rfl⟩ ⟨v,y,d,hy,rfl,rfl⟩
      exact ⟨w+v,x+y,c+d,h.add hx hy,by simp only [add_smul]; abel,
        by simp only [add_smul]; abel⟩
    · rintro d _ _ ⟨w,x,c,hx,rfl,rfl⟩
      exact ⟨d • w,d • x,d*c,h.smul d hx,by simp [smul_add,mul_smul],
        by simp [smul_add,mul_smul]⟩
    · rintro _ _ ⟨w,x,c,hx,rfl,rfl⟩ hw
      rcases lt_trichotomy c 0 with hc|hc|hc
      · have hp := neg_pos.mpr hc
        have hle : z ≤ (-c)⁻¹ • w := by
          have hr : 0 ≤ (-c)⁻¹ • (w - (-c) • z) :=
            smul_nonneg (inv_nonneg.mpr hp.le) (by rw [neg_bid,sub_neg_eq_add]; exact hw)
          rw [smul_sub,inv_smul_smul₀ hp.ne',sub_nonneg] at hr
          exact hr
        have hy := smul_le_smul_of_nonneg_left
          (upper (h.smul (-c)⁻¹ hx) hle) hp.le
        rw [smul_inv_smul₀ hp.ne',neg_smul,neg_le_iff_add_nonneg] at hy
        exact hy
      · subst c
        simp only [zero_smul,add_zero] at hw ⊢
        exact h.pos hx hw
      · have hle : -(c⁻¹ • w) ≤ z := by
          have hr := smul_nonneg (inv_nonneg.mpr hc.le) hw
          rw [smul_add,inv_smul_smul₀ hc.ne'] at hr
          exact neg_le_iff_add_nonneg'.mpr hr
        have hy := smul_le_smul_of_nonneg_left (lower (h.neg (h.smul c⁻¹ hx)) hle) hc.le
        rw [smul_neg,smul_inv_smul₀ hc.ne',neg_le_iff_add_nonneg'] at hy
        exact hy
  have hzero : (0,0) ∈ M := by simpa using h.fixed 0
  exact ⟨a,hM.2 hN hsub ⟨0,0,1,hzero,by simp,by simp⟩⟩

end PartialInv

theorem unit_extension (hd : BL.IsDedekindComplete E) (e : E) (he : 0 ≤ e) (hn : ‖e‖ ≤ 1)
    (hu : ∀ x : E, |x| ≤ ‖x‖ • e) :
    ∃ P : Bidual E →L[ℝ] E, Retr P ∧ (∀ z, 0 ≤ z → 0 ≤ P z) ∧ ‖P‖ ≤ 1 := by
  obtain ⟨M,hM⟩ := PartialInv.maximal (E := E)
  have h := hM.1
  choose T hT using PartialInv.total hM hd he hu
  let L : Bidual E →ₗ[ℝ] E :=
    { toFun := T
      map_add' := fun x y => h.unique (hT _) (h.add (hT x) (hT y))
      map_smul' := fun c x => h.unique (hT _) (h.smul c (hT x)) }
  have hb (z : Bidual E) : ‖L z‖ ≤ 1 * ‖z‖ := by
    have hp : |L z| ≤ ‖z‖ • e := by
      rw [abs_le']
      refine ⟨h.mono (hT z) (h.fixed _) (bidual_unit he hu z),?_⟩
      have hh := h.mono (h.neg (hT z)) (h.fixed _) (bidual_unit he hu (-z))
      rwa [norm_neg] at hh
    rw [one_mul]
    refine (norm_le_norm_of_abs_le_abs (hp.trans (le_abs_self _))).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) hn
  let P := L.mkContinuous 1 hb
  exact ⟨P,fun x => h.unique (hT _) (h.fixed x),fun z => h.pos (hT z),
    P.opNorm_le_bound zero_le_one hb⟩

end BL.FX
