import Lean_Code.Preduals.Detection.Fourth
import Lean_Code.Preduals.Array.Tail

/-!
# Disjoint sequences and countable overlap of coordinate images

The bounded signed sums force convergence at each coordinate of the
array. The tail lemma upgrades this to norm convergence, and the dual
band argument gives a countable detecting family for each order interval.
-/

open Filter Topology
open scoped BL

namespace BL.A3
open Detection

variable {D : Coordinate} {K : Type} {c : Coloring D K}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]

/-- Every disjoint sequence of positive vectors bounded by `z` tends
to zero in the dual norm. -/
theorem interval (T : Arrays c ≃L[ℝ] StrongDual ℝ Y) (z : StrongDual ℝ Y) (hz : 0 ≤ z)
    (d : ℕ → StrongDual ℝ Y) (hp : ∀ i, 0 ≤ d i) (hu : ∀ i, d i ≤ z)
    (hd : Pairwise (fun i j => DisjointVec (d i) (d j))) :
    Tendsto (fun n => ‖d n‖) atTop (𝓝 0) := by
  let R := T.symm.toContinuousLinearMap
  let v (n : ℕ) := R (d n)
  let C := ‖R‖ * ‖z‖
  have hc : 0 ≤ C := mul_nonneg R.opNorm_nonneg (norm_nonneg z)
  have hsign (s : Finset ℕ) (e : ℕ → ℝ) (he : ∀ i, |e i| ≤ 1) :
      ‖∑ i ∈ s, e i • v i‖ ≤ C := by
    simpa only [v, C, map_sum, map_smul] using
      R.le_opNorm_of_le (signed_disjoint hz d hp hu hd s e he)
  have hsum (s : Finset ℕ) : ‖∑ i ∈ s, v i‖ ≤ C := by
    simpa only [one_smul] using hsign s (fun _ => 1) (fun _ => by norm_num)
  have hcoord (i : K) : Tendsto (fun n => (v n).val i) atTop (𝓝 0) := by
    apply coordinate_null (D := D) _ C hc
    intro s e he
    have h := (Arrays.coord_le _ i).trans (hsign s e he)
    simpa only [Arrays.val_sum, Arrays.val_smul, Finset.sum_apply, Pi.smul_apply] using h
  have ht := Arrays.norm_null v C hsum hcoord
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have hm := (T.continuous.tendsto 0).comp ht
  simpa only [Function.comp_def, v, R, ContinuousLinearEquiv.coe_coe,
    T.apply_symm_apply, map_zero] using hm

/-- Only countably many coordinate images can meet the principal band
of one fixed vector. -/
theorem detect (T : Arrays c ≃L[ℝ] StrongDual ℝ Y) (i : K) (x : D.E) :
    {j : K | ∃ y : D.E, ¬DisjointVec (T (Arrays.insert c i x))
      (T (Arrays.insert c j y))}.Countable := by
  let z := |T (Arrays.insert c i x)|
  have hz : 0 ≤ z := abs_nonneg _
  obtain ⟨w, hw, he⟩ := countable_dual_tests z hz (interval T z hz)
  have hc := Set.countable_iUnion fun n => countable_hits T.toContinuousLinearMap (w n)
  apply hc.mono
  rintro j ⟨y, hy⟩
  let h := |T (Arrays.insert c j y)|
  obtain ⟨n, hn⟩ := he (z ⊓ h) (le_inf hz (abs_nonneg _)) inf_le_left hy
  exact Set.mem_iUnion.mpr ⟨n, y, hn.trans_le
    ((show z ⊓ h ≤ h from inf_le_right) _ (hw n).1)⟩

end BL.A3
