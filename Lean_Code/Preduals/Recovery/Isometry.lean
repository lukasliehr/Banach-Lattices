import Lean_Code.Preduals.Recovery.Steps

/-!
# Removing signs from the transported inverse

On the cone where A is positive, take absolute values. Additivity there
gives a linear extension. Disjointness implies that the extension preserves
all moduli, and every positive vector is obtained by taking the transported
modulus of a preimage.
-/

open Filter Topology Set
open scoped BL

namespace BL.A3

private theorem abs_sub_disjoint {D : Coordinate} {x y : D.E}
    (h : DisjointVec x y) : |x - y| = |x| + |y| := by
  have he : DisjointVec x (-y) := h.mono_right (abs_neg y).le
  rw [sub_eq_add_neg, he.abs_add, abs_neg]

namespace Controlled

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {A : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Controlled D A L)

include h

theorem remove_signs :
    ∃ T : D.E ≃ₗᵢ[ℝ] D.E, (∀ x, |T x| = |x|) ∧
      ∀ x, A (T.symm |x|) = |A (T.symm x)| := by
  have hp (x : D.E) : ∃ a, A a = (A x)⁺ :=
    h.ideal.posPart_mem (show A x ∈ A.range from ⟨x, rfl⟩)
  have hn (x : D.E) : ∃ b, A b = (A x)⁻ :=
    h.ideal.negPart_mem (show A x ∈ A.range from ⟨x, rfl⟩)
  choose a ha using hp
  choose b hb using hn
  have hpa (x) : 0 ≤ A (a x) := by rw [ha]; exact posPart_nonneg _
  have hpb (x) : 0 ≤ A (b x) := by rw [hb]; exact negPart_nonneg _
  have split (x) : a x - b x = x :=
    h.injective (by rw [map_sub, ha, hb, posPart_sub_negPart])
  have ABS (x) : A (a x + b x) = |A x| := by rw [map_add, ha, hb, posPart_add_negPart]
  have hd (x) : DisjointVec (a x) (b x) :=
    h.disjoint (by rw [ha, hb]; exact parts_disjoint _)
  let t (x : D.E) := |a x| - |b x|
  have tpos (x : D.E) (hx : 0 ≤ A x) : t x = |x| := by
    have he : a x = x := h.injective ((ha x).trans (posPart_of_nonneg hx))
    have hz : b x = 0 := h.injective (by rw [hb, negPart_of_nonneg hx, map_zero])
    unfold t
    rw [he, hz, abs_zero, sub_zero]
  have tabs (x : D.E) : |t x| = |x| := by
    have hd' : DisjointVec |a x| |b x| := by
      simpa only [DisjointVec, abs_abs] using hd x
    unfold t
    rw [abs_sub_disjoint hd', abs_abs, abs_abs, ← abs_sub_disjoint (hd x), split]
  have tsum (x y : D.E) : t (x+y) = t x + t y := by
    have he : a (x+y) + (b x + b y) = b (x+y) + (a x + a y) := by
      have h' : a (x+y) - b (x+y) = (a x + a y) - (b x + b y) := by
        rw [add_sub_add_comm, split, split, split]
      exact (sub_eq_sub_iff_add_eq_add.mp h').trans (add_comm _ _)
    have h₁ : 0 ≤ A (b x + b y) := by rw [map_add]; exact add_nonneg (hpb _) (hpb _)
    have h₂ : 0 ≤ A (a x + a y) := by rw [map_add]; exact add_nonneg (hpa _) (hpa _)
    have h' := congrArg abs he
    rw [h.transported_add (hpa _) h₁, h.transported_add (hpb _) h₂,
      h.transported_add (hpb _) (hpb _), h.transported_add (hpa _) (hpa _)] at h'
    unfold t
    rw [← add_sub_add_comm, sub_eq_sub_iff_add_eq_add, add_comm _ |b (x+y)|]
    exact h'
  have ht (x : D.E) : ‖t x‖ = ‖x‖ := by rw [← norm_abs_eq_norm, tabs, norm_abs_eq_norm]
  let T : D.E →+ D.E := {
    toFun := t
    map_zero' := by simpa using tpos 0 (by simp)
    map_add' := tsum }
  have hc : Continuous T :=
    AddMonoidHomClass.continuous_of_bound T 1 (fun x => (ht x).trans_le (one_mul _).ge)
  let T₀ : D.E →ₗᵢ[ℝ] D.E := {
    toLinearMap := (T.toRealLinearMap hc).toLinearMap
    norm_map' := ht }
  have he (x : D.E) : T₀ (a x + b x) = |x| := by
    have hx : 0 ≤ A (a x + b x) := by rw [ABS]; exact abs_nonneg _
    exact (tpos _ hx).trans (((hd x).abs_add).trans
      ((abs_sub_disjoint (hd x)).symm.trans (congrArg abs (split x))))
  have hsurj : Function.Surjective T₀ := by
    intro x
    refine ⟨(a x⁺ + b x⁺) - (a x⁻ + b x⁻), ?_⟩
    rw [map_sub, he, he, abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (negPart_nonneg _),
      posPart_sub_negPart]
  let R := LinearIsometryEquiv.ofSurjective T₀ hsurj
  refine ⟨R, tabs, ?_⟩
  intro x
  have ht' : |R.symm x| = |x| := (tabs (R.symm x)).symm.trans (congrArg abs (R.apply_symm_apply x))
  have hr : R (a (R.symm x) + b (R.symm x)) = |x| := (he _).trans ht'
  rw [← hr, R.symm_apply_apply, ABS]

end Controlled
end BL.A3
