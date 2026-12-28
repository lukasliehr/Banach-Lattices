import Lean_Code.AM.Blocks.Tail

/-! # The trace of a vector along a fixed pattern -/

open Filter Topology Finset Classical
noncomputable section

namespace BL.Q1
variable {N : ℕ} (P : Patterns N)

private theorem trace_core (ξ : BL.Q5.Branch) (x : X P) (hx : x ∈ core P) :
    ∃ t : Plane, ∀ᶠ n in atTop, n ∈ P.B ξ → x.val n = A (P.s ξ n) (P.k ξ n) t := by
  obtain ⟨s,hs⟩ := hasTail P x hx
  obtain ⟨c,_,he⟩ := HasTail.mono P hs (subset_insert ξ _)
  have hξ : ξ ∈ insert ξ s := mem_insert_self _ _
  refine ⟨c ξ, ?_⟩
  filter_upwards [he, disjoint_tails P (insert ξ s)] with n hn hu
  intro hB
  rw [hn, sum_eq_single_of_mem ξ hξ]
  · exact basisPattern_of_mem P ξ _ hB
  · intro η hη hne
    exact basisPattern_of_notMem P η _ (fun h => hne (hu η hη ξ hξ h hB))

private theorem trace_bound (ξ : BL.Q5.Branch) (x y : X P) (a b : Plane)
    (hx : ∀ᶠ n in atTop, n ∈ P.B ξ → x.val n = A (P.s ξ n) (P.k ξ n) a)
    (hy : ∀ᶠ n in atTop, n ∈ P.B ξ → y.val n = A (P.s ξ n) (P.k ξ n) b) :
    dist a b ≤ dist x y := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hx.and hy)
  obtain ⟨n,⟨hB,hzero⟩,hn⟩ := (P.recur ξ 0).exists_gt M
  obtain ⟨hx',hy'⟩ := hM n hn.le
  rw [dist_eq_norm a b]
  apply le_trans _ (dist_eq_norm x y).symm.le
  have h := apply_le_norm P (x-y) n
  change ‖x.val n - y.val n‖ ≤ ‖x-y‖ at h
  rw [hx' hB, hy' hB, hzero, ← map_sub] at h
  exact (le_norm_A_zero _ _).trans h

/-- On each fixed support, every vector is asymptotic to one pattern.
The direction with index zero recurs arbitrarily far along the support,
so the parameters of approximating vectors form a Cauchy sequence. -/
theorem trace (z : X P) (ξ : BL.Q5.Branch) :
    ∃ t : Plane, ∀ ε : ℝ, 0 < ε →
      {n | n ∈ P.B ξ ∧ ε ≤ ‖z.val n - A (P.s ξ n) (P.k ξ n) t‖}.Finite := by
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp (generator_dense P z)
  choose a ha using fun i => trace_core P ξ (x i) (hx i)
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    exact ⟨m,fun i hi j hj =>
      (trace_bound P ξ _ _ _ _ (ha i) (ha j)).trans_lt (hm i hi j hj)⟩
  obtain ⟨t,ht⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨t, ?_⟩
  intro ε hε
  have hl : Tendsto (fun i => ‖z-x i‖) atTop (𝓝 0) := by
    have h := hlim.dist (tendsto_const_nhds (x := z))
    rw [dist_self] at h
    exact h.congr' (Eventually.of_forall fun i => (dist_comm _ _).trans (dist_eq_norm z (x i)))
  have he : Tendsto (fun i => ‖z-x i‖ + Real.sqrt 2 * ‖a i - t‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero,add_zero] using
      hl.add (((ht.sub_const t).norm).const_mul (Real.sqrt 2))
  obtain ⟨i,hi⟩ := (he.eventually_lt_const hε).exists
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ha i)
  refine (Set.finite_Iio M).subset ?_
  rintro n ⟨hn,hle⟩
  exact lt_of_not_ge fun hmn => hle.not_gt (lt_of_le_of_lt (by
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((x i).val n) _).trans
    apply add_le_add
    · exact apply_le_norm P (z - x i) n
    · rw [hM n hmn hn, ← map_sub]
      exact norm_A_le _ _ _) hi)

end BL.Q1
end
