import Lean_Code.Dyadic.Bands.Defs

/-! # Weak units and strictly positive functionals -/

open Filter Topology TopologicalSpace Set
open scoped BL
noncomputable section

namespace BL.Q3
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] [IsOrderedAddMonoid Y] in
theorem StrictPositive.eq_zero {φ : StrongDual ℝ Y} (h : StrictPositive φ)
    {x : Y} (hp : 0 ≤ x) (hz : φ x = 0) : x = 0 := by
  by_contra hn
  exact (h.2 _ (lt_of_le_of_ne hp (Ne.symm hn))).ne' hz

theorem WeakUnit.fixed {e : Y} (he : WeakUnit e) (hc : IsDedekindComplete Y)
    (x : Y) : principalProj hc e x = x := by
  have h : DisjointVec (x - principalProj hc e x) e := by
    apply (principalProj_zero_iff hc e _).mp
    rw [map_sub, (principalProj_is hc e).idem, sub_self]
  exact (sub_eq_zero.mp (he.2 _ h)).symm

theorem WeakUnit.truncations {e : Y} (he : WeakUnit e) (hr : Q8.Reflexive Y)
    {x : Y} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => x ⊓ n • e) atTop (𝓝 x) := by
  simpa only [he.fixed] using hr.truncations he.1 hx

omit [PosSMulMono ℝ Y] [HasSolidNorm Y] in
theorem WeakUnit.proj_ne_zero {e : Y} (he : WeakUnit e) {P : Y →L[ℝ] Y}
    (hp : IsBandProjection P) (hne : P ≠ 0) : P e ≠ 0 := by
  intro hz
  apply hne
  exact ContinuousLinearMap.ext fun x => he.2 _ (hp.disjoint (hp.idem x) hz)

private theorem unit_aux (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y] [PosSMulMono ℝ Y]
    [SeparableSpace Y] [CompleteSpace Y] :
    ∃ e : Y, WeakUnit e ∧ ∀ f : StrongDual ℝ Y, Monotone f → f e = 0 → f = 0 := by
  let d := denseSeq Y
  let c (n : ℕ) := (1/2 : ℝ)^n / (1 + ‖d n‖)
  let a (n : ℕ) := c n • |d n|
  have hc (n) : 0 < c n := by unfold c; positivity
  have ha (n) : 0 ≤ a n := smul_nonneg (hc n).le (abs_nonneg _)
  have hs : Summable a := by
    apply Summable.of_norm_bounded summable_geometric_two
    intro n
    unfold a
    rw [norm_smul, Real.norm_of_nonneg (hc n).le, norm_abs_eq_norm]
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  let e := ∑' n, a n
  have hle (n) : a n ≤ e := hs.le_tsum n (fun i _ => ha i)
  refine ⟨e, ⟨tsum_nonneg ha, ?_⟩, ?_⟩
  · intro x hx
    have hm (n) : DisjointVec (d n) x := by
      have hh := hx.symm.mono_left
        (show |a n| ≤ |e| from (abs_of_nonneg (ha n)).le.trans ((hle n).trans (le_abs_self e)))
      have hu := hh.smul_left (c n)⁻¹
      unfold a at hu
      rw [inv_smul_smul₀ (hc n).ne'] at hu
      exact hu.mono_left (abs_abs _).ge
    have hz : IsClosed {y : Y | DisjointVec y x} :=
      isClosed_eq ((continuous_id.sup continuous_id.neg).inf continuous_const) continuous_const
    have hsub : Set.range d ⊆ {y : Y | DisjointVec y x} := by
      rintro _ ⟨n, rfl⟩
      exact hm n
    exact DisjointVec.eq_zero (closure_minimal hsub hz (denseRange_denseSeq Y x))
  · intro f hf hz
    have hv (n) : f (d n) = 0 := by
      have h := (hf (hle n)).trans_eq hz
      unfold a at h
      rw [map_smul, smul_eq_mul] at h
      exact abs_nonpos_iff.mp ((F8.Rep.mono_abs hf _).trans
        (nonpos_of_mul_nonpos_right h (hc n)))
    apply ContinuousLinearMap.ext
    have he := (denseRange_denseSeq Y).equalizer f.continuous
      (continuous_const (y := (0 : ℝ))) (funext hv)
    exact congrFun he

theorem weakUnit_exists (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y] [PosSMulMono ℝ Y]
    [SeparableSpace Y] [CompleteSpace Y] : ∃ e : Y, WeakUnit e :=
  (unit_aux Y).imp fun _ h => h.1

theorem strictPositive_exists [SeparableSpace Y] (hr : Q8.Reflexive Y) :
    ∃ φ : StrongDual ℝ Y, StrictPositive φ := by
  let : SeparableSpace (StrongDual ℝ Y) := hr.separableDual
  obtain ⟨φ, hφ, h⟩ := unit_aux (StrongDual ℝ Y)
  refine ⟨φ, dual_mono_iff.mpr hφ.1, ?_⟩
  intro x hx
  have hp := dual_nonneg_iff.mp hφ.1 x hx.le
  apply lt_of_le_of_ne hp
  intro hz
  have he := h (Q8.incl Y x) (dual_mono_iff.mpr ((Q8.incl_nonneg _).mpr hx.le)) hz.symm
  have hi : Function.Injective (Q8.incl Y) := (NormedSpace.inclusionInDoubleDualLi ℝ).injective
  exact hx.ne' (hi (he.trans (map_zero _).symm))

theorem bands [CompleteSpace Y] [SeparableSpace Y] (hr : Q8.Reflexive Y) :
    ∃ (e : Y) (φ : StrongDual ℝ Y), WeakUnit e ∧ StrictPositive φ := by
  obtain ⟨e, he⟩ := weakUnit_exists Y
  obtain ⟨φ, hφ⟩ := strictPositive_exists hr
  exact ⟨e, φ, he, hφ⟩

end BL.Q3
