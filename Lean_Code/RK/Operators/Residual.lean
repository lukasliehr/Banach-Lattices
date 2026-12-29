import Lean_Code.RK.Operators.Data

/-!
# Operators vanishing on U

A positive family dominated on the generators is realizable by an
operator vanishing on U. Uniform estimates on partial sums and density
give norm convergence without any assumption of order continuity.
-/

open Filter Topology Set
noncomputable section
namespace BL.RK.Op
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  {I G : Type}
variable [DecidableEq I] [DecidableEq G] (d : Data E F I G)

namespace Data

theorem partial_bound (D : E →L[ℝ] F) (hD : ∀ x ∈ d.U, D x = 0)
    (b : G → F) (hb : 0 ≤ b) (hle : ∀ i, b i ≤ D (d.gen i)) (s : Finset G) (x : E) :
    ∑ i ∈ s, d.φ i |x| • b i ≤ D |x| := by
  have hc : Continuous (fun x : E => |x|) := continuous_id.sup continuous_id.neg
  have ht : Continuous (fun x : E => ∑ i ∈ s, d.φ i |x| • b i) :=
    continuous_finsetSum s fun i _ => ((d.φ i).continuous.comp hc).smul continuous_const
  refine closure_minimal ?_ (isClosed_le ht (D.continuous.comp hc)) (d.hdense x)
  intro z hz
  change ∑ i ∈ s, d.φ i |z| • b i ≤ D |z|
  obtain ⟨u,hu,t,c,rfl⟩ := d.finite_form hz
  rw [d.abs_sum hu t c D hD]
  simp only [d.hφ,d.phi_sum hu]
  calc
    _ ≤ ∑ i ∈ s ∪ t, |if i ∈ t then c i else 0| • b i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun i _ _ => smul_nonneg (abs_nonneg _) (hb i))
    _ = ∑ i ∈ t, |if i ∈ t then c i else 0| • b i :=
      (Finset.sum_subset Finset.subset_union_right (by intro i _ hi; simp [hi])).symm
    _ ≤ _ := Finset.sum_le_sum fun i hi => by
      rw [if_pos hi]
      exact smul_le_smul_of_nonneg_left (hle i) (abs_nonneg _)

theorem residual_pos (D : E →L[ℝ] F) (hD : ∀ x ∈ d.U, D x = 0)
    (hg : ∀ i, 0 ≤ D (d.gen i)) : Pos D := by
  intro x hx
  simpa only [Finset.sum_empty,abs_of_nonneg hx] using
    d.partial_bound D hD 0 le_rfl hg ∅ x

theorem partial_norm (D : E →L[ℝ] F) (hD : ∀ x ∈ d.U, D x = 0)
    (b : G → F) (hb : 0 ≤ b) (hle : ∀ i, b i ≤ D (d.gen i)) (s : Finset G) (x : E) :
    ‖∑ i ∈ s, d.φ i x • b i‖ ≤ ‖D‖ * ‖x‖ := by
  have hh : |∑ i ∈ s, d.φ i x • b i| ≤ D |x| := by
    refine (BL.abs_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (BL.F1.Upgrade.abs_smul_le _ _).trans ?_).trans (d.partial_bound D hD b hb hle s x))
    rw [d.hφ,abs_of_nonneg (hb i)]
  have he := (norm_le_norm_of_abs_le_abs (hh.trans (le_abs_self _))).trans (D.le_opNorm _)
  rwa [norm_abs_eq_norm] at he


variable [CompleteSpace F]

theorem smaller_residual (D : E →L[ℝ] F) (hD : ∀ x ∈ d.U, D x = 0)
    (b : G → F) (hb : 0 ≤ b) (hle : ∀ i, b i ≤ D (d.gen i)) :
    ∃ B : E →L[ℝ] F, (∀ x ∈ d.U, B x = 0) ∧ ∀ i, B (d.gen i) = b i := by
  have hs (x : E) : Summable fun i => d.φ i x • b i := by
    refine summable_iff_vanishing_norm.mpr fun ε he => ?_
    obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt he ‖D‖
    obtain ⟨y,hy,hxy⟩ := d.hdense.exists_dist_lt x hd
    rw [dist_eq_norm_sub] at hxy
    obtain ⟨u,hu,t,c,rfl⟩ := d.finite_form hy
    refine ⟨t, fun s hst => ?_⟩
    have hh := (d.partial_norm D hD b hb hle s (x - (u + ∑ j ∈ t, c j • d.gen j))).trans_lt
      ((mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _)).trans_lt hδ)
    refine lt_of_eq_of_lt (congrArg norm (Finset.sum_congr rfl fun i hi => ?_)) hh
    rw [map_sub,d.phi_sum hu,if_neg (Finset.disjoint_left.mp hst hi),sub_zero]
  have hu (x) (hx : 0 ≤ x) (s) : ∑ i ∈ s, d.φ i x • b i ≤ D x := by
    simpa only [abs_of_nonneg hx] using d.partial_bound D hD b hb hle s x
  obtain ⟨B,hB⟩ := series_operator d.φ d.phiPos b hb (fun x _ => hs x) D hu
  refine ⟨B,fun x hx => (hB x).unique ?_,fun i => (hB _).unique ?_⟩
  · simp [fun i => d.hφU i _ hx]
  · simpa +contextual [d.hφg,ite_smul] using (hasSum_ite_eq i (b i))

end Data
end BL.RK.Op
