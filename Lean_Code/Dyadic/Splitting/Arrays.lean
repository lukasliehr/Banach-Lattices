import Lean_Code.Dyadic.Partition.Hypotheses
import Lean_Code.Core.Signs

/-! # A finite disjoint array estimate

The primal and dual signed bounds give two positive majorants. On a
common finite disjoint family the first majorant dominates the column
lengths, while the second controls all pairings in each column.
-/

open Finset
open scoped BL
noncomputable section

namespace BL.Q6.Splitting
open Q8

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

omit [HasSolidNorm X] in
lemma array_abs (s : Finset ι) (v : ι → X)
    (hd : Pairwise fun i j => DisjointVec (v i) (v j)) (a : ι → ℝ) :
    |∑ i ∈ s, a i • v i| = ∑ i ∈ s, |a i| • |v i| := by
  rw [abs_sum_of_disjoint]
  · simp only [Q7.smul_modulus]
  · intro i _ j _ h
    exact (((hd h).smul_left _).symm.smul_left _).symm

variable [Fintype ι]

omit [HasSolidNorm X] in
lemma array_mask (s : Finset ι) (v : ι → X)
    (hd : Pairwise fun i j => DisjointVec (v i) (v j)) (a : ι → ℝ) :
    |∑ i ∈ s, a i • v i| ≤ |∑ i, a i • v i| := by
  rw [array_abs s v hd, array_abs univ v hd]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => smul_nonneg (abs_nonneg _) (abs_nonneg _))

private def length (s : Finset ℕ) (a : ℕ → ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (∑ j ∈ s, (a j i)^2)

omit [HasSolidNorm X] in
private lemma array_sqrt (s : Finset ℕ) (x : ℕ → X) (v : ι → X)
    (hd : Pairwise fun i j => DisjointVec (v i) (v j)) (a : ℕ → ι → ℝ)
    (ha : ∀ j ∈ s, x j = ∑ i, a j i • v i) (w : X) (hw : 0 ≤ w)
    (hw' : ∀ b : ℕ → ℝ, ∑ j ∈ s, |b j| • |x j| ≤ Real.sqrt (∑ j ∈ s, b j^2) • w) :
    ∑ i, length s a i • |v i| ≤ w := by
  have hp (i) : 0 ≤ length s a i := Real.sqrt_nonneg _
  refine disjoint_sum_le _ (fun i => smul_nonneg (hp i) (abs_nonneg _)) ?_ hw ?_ _
  · intro i j h
    have hh : DisjointVec |v i| |v j| := by
      simpa only [DisjointVec,abs_abs] using hd h
    exact ((hh.smul_left _).symm.smul_left _).symm
  intro i
  rcases (hp i).eq_or_lt with hz | hpos
  · rw [← hz, zero_smul]; exact hw
  have h (j) (hj : j ∈ s) : |a j i| • |v i| ≤ |x j| := by
    rw [ha j hj, array_abs univ v hd]
    exact single_le_sum (f := fun k => |a j k| • |v k|)
      (fun _ _ => smul_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ i)
  apply le_of_smul_le_smul_left _ hpos
  calc
    _ = ∑ j ∈ s, |a j i| • (|a j i| • |v i|) := by
      rw [smul_smul, length, Real.mul_self_sqrt (by positivity),sum_smul]
      simp only [smul_smul, ← sq, sq_abs]
    _ ≤ _ := (sum_le_sum (fun j hj => smul_le_smul_of_nonneg_left (h j hj)
      (abs_nonneg (a j i)))).trans (hw' (fun j => a j i))


/-- The diagonal pairing estimate uses only finite disjoint expansions
of the primal vectors. The dual vectors may be arbitrary. -/
theorem array_bound (s : Finset ℕ) (x y : ℕ → X) (f : ℕ → StrongDual ℝ X)
    (hy : ∀ j ∈ s, |y j| ≤ |x j|)
    (v : ι → X) (hd : Pairwise fun i j => DisjointVec (v i) (v j))
    (a : ℕ → ι → ℝ) (ha : ∀ j ∈ s, x j = ∑ i, a j i • v i)
    (C D : ℝ)
    (hx : ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → ‖∑ j ∈ s, e j • x j‖ ≤ C)
    (hf : ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → ‖∑ j ∈ s, e j • f j‖ ≤ D) :
    ∑ j ∈ s, f j (y j) ≤ 2 * D * (2 * C) := by
  obtain ⟨w,hw,hn,hw'⟩ := Q7.weightedSigns x s C hx
  obtain ⟨g,hg,hm,hg'⟩ := Q7.weightedSigns f s D hf
  have hb (j) (hj : j ∈ s) :
      f j (y j) ≤ ∑ i, |a j i| * |f j| |v i| := by
    refine (le_abs_self _).trans ((abs_eval_le _ _).trans
      (((dual_mono_iff.mpr (abs_nonneg (f j))) (hy j hj)).trans_eq ?_))
    rw [ha j hj, array_abs univ v hd, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hc (i) : ∑ j ∈ s, |a j i| * |f j| |v i| ≤ g (length s a i • |v i|) := by
    have hu := hg' (fun j => a j i) _ (abs_nonneg (v i))
    rw [_root_.sum_apply] at hu
    simpa only [_root_.smul_apply, smul_eq_mul, map_smul,length] using hu
  calc
    _ ≤ _ := sum_le_sum hb
    _ = ∑ i, ∑ j ∈ s, |a j i| * |f j| |v i| := sum_comm
    _ ≤ _ := sum_le_sum (fun i _ => hc i)
    _ = g (∑ i, length s a i • |v i|) := (map_sum _ _ _).symm
    _ ≤ g w := dual_mono_iff.mpr hg (array_sqrt s x v hd a ha w hw hw')
    _ ≤ ‖g‖ * ‖w‖ := (Real.le_norm_self _).trans (g.le_opNorm _)
    _ ≤ _ := mul_le_mul hm hn (norm_nonneg _) ((norm_nonneg _).trans hm)

end BL.Q6.Splitting
end
