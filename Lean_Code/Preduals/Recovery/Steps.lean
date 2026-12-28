import Lean_Code.Preduals.Recovery.Disjoint

/-!
# Additivity on the transported positive cone

The coordinate is an AL-space. It therefore suffices to approximate
the split in norm. The sum of the norms of the two lower and upper
step pieces is bounded by the norm of the original unsplit vector.
-/

open Filter Topology Set
open scoped BL

namespace BL.A3

namespace Coordinate

variable (D : Coordinate)

theorem disjoint_norm {x y : D.E} (h : DisjointVec x y) : ‖x+y‖ = ‖x‖ + ‖y‖ := by
  rw [← norm_abs_eq_norm, h.abs_add, D.norm_add _ _ (abs_nonneg _) (abs_nonneg _),
    norm_abs_eq_norm, norm_abs_eq_norm]

theorem disjoint_norm_sum {ι : Type*} (z : ι → D.E)
    (hd : ∀ i j, i ≠ j → DisjointVec (z i) (z j)) (s : Finset ι) :
    ‖∑ i ∈ s, z i‖ = ∑ i ∈ s, ‖z i‖ := by
  classical
  have aux (i : ι) (t : Finset ι) (hi : i ∉ t) : DisjointVec (z i) (∑ j ∈ t, z j) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact DisjointVec.zero_right _
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj]
      simp only [Finset.mem_insert, not_or] at hi
      exact (hd i j hi.1).add_right (ih hi.2)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, D.disjoint_norm (aux i s hi), ih]

theorem abs_add_of_norm_add {x y : D.E} (h : ‖x+y‖ = ‖x‖ + ‖y‖) :
    |x+y| = |x| + |y| := by
  have he := D.norm_add |x+y| (|x|+|y|-|x+y|) (abs_nonneg _) (sub_nonneg.mpr (abs_add_le x y))
  rw [add_sub_cancel, D.norm_add _ _ (abs_nonneg _) (abs_nonneg _), norm_abs_eq_norm,
    norm_abs_eq_norm, norm_abs_eq_norm, h] at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith : ‖|x|+|y|-|x+y|‖ = 0))).symm

/-- Complementary weights on disjoint vectors use at most their entire norm. -/
theorem split_norm {ι : Type*} (z : ι → D.E) (s : Finset ι)
    (hd : ∀ i j, i ≠ j → DisjointVec (z i) (z j)) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    ‖∑ i ∈ s, a i • z i‖ + ‖∑ i ∈ s, (1 - a i) • z i‖ ≤ ‖∑ i ∈ s, z i‖ := by
  rw [D.disjoint_norm_sum z hd]
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha i hi).1,
    Real.norm_of_nonneg (sub_nonneg.mpr (ha i hi).2)]
  ring

end Coordinate

namespace Controlled

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {A : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Controlled D A L)

include h

theorem transported_add {x y : D.E} (hx : 0 ≤ A x) (hy : 0 ≤ A y) :
    |x+y| = |x| + |y| := by
  apply D.abs_add_of_norm_add
  refine le_antisymm (norm_add_le _ _) ?_
  by_contra! hfail
  let w := x + y
  let δ := ‖x‖ + ‖y‖ - ‖w‖
  have hδ : 0 < δ := sub_pos.mpr hfail
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * L * ‖A w‖ / δ)
  have hn' : 0 < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.pos.le)
      (norm_nonneg _)) hδ.le) hn
  have hle : A x ≤ A w := by unfold w; rw [map_add]; exact le_add_of_nonneg_right hy
  obtain ⟨Q,hQ,horth,hsum,_,hp,hu⟩ :=
    bandSteps dual_complete hx hle n (Nat.cast_pos.mp hn')
  choose z hz using fun i => h.proj (Q i) (hQ i) w
  have he (i) : A (z i) = Q i (A w) := (hz i).1
  have hd (i j) (hij : i ≠ j) : DisjointVec (z i) (z j) := by
    apply h.disjoint
    rw [he, he]
    exact (hQ i).disjoint ((hQ i).idem _) (horth _ _ hij _)
  have heq : ∑ i ∈ Finset.range n, z i = w := by
    apply h.injective
    simp only [map_sum, he, hsum]
  let a := fun i : ℕ => (i : ℝ) / n
  let b := ∑ i ∈ Finset.range n, a i • z i
  have hbound : ‖b‖ + ‖w-b‖ ≤ ‖w‖ := by
    have hs := D.split_norm z (Finset.range n) hd a (by
      intro i hi
      exact ⟨div_nonneg (Nat.cast_nonneg _) hn'.le,
        (div_le_one hn').mpr (Nat.cast_le.mpr (Finset.mem_range.mp hi).le)⟩)
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib, heq] at hs
    exact hs
  have hnear : 2 * ‖x-b‖ < δ := by
    have hsmall : ‖A (x-b)‖ ≤ (n : ℝ)⁻¹ * ‖A w‖ := by
      simp only [b, a, map_sub, map_sum, map_smul, he]
      have h' := norm_le_norm_of_abs_le_abs
        ((abs_of_nonneg hp).le.trans (hu.trans (le_abs_self _)))
      rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)] at h'
    have h' := (h.lower (x-b)).trans (mul_le_mul_of_nonneg_left hsmall h.pos.le)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 2)) ?_
    rw [show 2 * (L * ((n : ℝ)⁻¹ * ‖A w‖)) = 2 * L * ‖A w‖ / n by ring]
    exact (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
  have h₁ := norm_add_le b (x-b)
  have h₂ := norm_sub_le (w-b) (x-b)
  rw [add_sub_cancel] at h₁
  rw [show w-b-(x-b) = y by unfold w; abel] at h₂
  unfold δ at hnear
  linarith

end Controlled
end BL.A3
