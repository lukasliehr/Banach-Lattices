import Lean_Code.Core.Band.Steps

/-! # Operators commuting with every band projection -/

open Filter Topology
noncomputable section

namespace BL
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

/-- An operator commuting with every band projection is dominated in
modulus by its operator norm times the identity. -/
theorem center_bound (hc : IsDedekindComplete X) (A : X →L[ℝ] X)
    (hA : ∀ P : X →L[ℝ] X, IsBandProjection P → ∀ x, P (A x) = A (P x))
    (x : X) : |A x| ≤ ‖A‖ • |x| := by
  have hbound (c : ℝ) (h : ‖A‖ < c) : |A x| ≤ c • |x| := by
    let y := |A x| - c • |x|
    let P := principalProj hc y⁺
    have hp : IsBandProjection P := principalProj_is _ _
    have he : |A (P x)| - c • |P x| = y⁺ := by
      have hh : P (|A x| - c • |x|) = y⁺ := principalProj_posPart hc y
      rwa [map_sub, hp.map_abs, hA _ hp, map_smul, hp.map_abs] at hh
    have hle : c • |P x| ≤ |A (P x)| := sub_nonneg.mp
      (show 0 ≤ |A (P x)| - c • |P x| from (posPart_nonneg _).trans he.ge)
    have hc' : 0 ≤ c := A.opNorm_nonneg.trans h.le
    have hnorm := norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg (smul_nonneg hc' (abs_nonneg _))).le.trans hle)
    rw [norm_smul, Real.norm_of_nonneg hc', norm_abs_eq_norm] at hnorm
    have hz : P x = 0 := by
      by_contra hn
      exact (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)).not_ge
        (hnorm.trans (A.le_opNorm _))
    rw [hz, map_zero, abs_zero, smul_zero, sub_zero] at he
    exact sub_nonpos.mp (posPart_eq_zero.mp he.symm)
  have ht := ((tendsto_const_nhds (x := ‖A‖)).add
    tendsto_one_div_add_atTop_nhds_zero_nat).smul (tendsto_const_nhds (x := |x|))
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun n => hbound _ (lt_add_of_pos_right _
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)))

/-- If truncations by e converge in norm, the linear span of the band
components of e is dense. -/
theorem dense_band_parts (hc : IsDedekindComplete X) (e : X) (he : 0 ≤ e)
    (ht : ∀ x : X, 0 ≤ x → Tendsto (fun n : ℕ => x ⊓ n • e) atTop (𝓝 x)) :
    Dense (Submodule.span ℝ {y : X | ∃ P : X →L[ℝ] X, IsBandProjection P ∧ P e = y} :
      Set X) := by
  let G := {y : X | ∃ P : X →L[ℝ] X, IsBandProjection P ∧ P e = y}
  let S := (Submodule.span ℝ G).topologicalClosure
  have hs : IsClosed (S : Set X) := (Submodule.span ℝ G).isClosed_topologicalClosure
  have hg (x : X) (hx : x ∈ G) : x ∈ S :=
    (Submodule.span ℝ G).le_topologicalClosure (Submodule.subset_span hx)
  have hi : IsLatticeIdeal S := by
    apply ideal_of_invariant hc hs
    intro P hp z hz
    have hsub : Submodule.span ℝ G ≤ S.comap P.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨Q, hq, rfl⟩
      exact hg _ ⟨P.comp Q, hp.comp hq, rfl⟩
    exact (Submodule.span ℝ G).topologicalClosure_minimal hsub (hs.preimage P.continuous) hz
  have hmem : e ∈ S := hg _ ⟨_, IsBandProjection.id, rfl⟩
  have hpos (x : X) (hx : 0 ≤ x) : x ∈ S := by
    apply hs.mem_of_tendsto (ht x hx)
    exact Eventually.of_forall fun n =>
      hi.nonneg_mem (S.nsmul_mem hmem n) (le_inf hx (nsmul_nonneg he n)) inf_le_right
  intro x
  change x ∈ S
  rw [← posPart_sub_negPart x]
  exact S.sub_mem (hpos _ (posPart_nonneg _)) (hpos _ (negPart_nonneg _))

end BL
