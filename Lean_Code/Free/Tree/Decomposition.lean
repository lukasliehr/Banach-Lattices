import Lean_Code.Free.Tree.Coordinates

/-! # Unconditional Hilbert blocks and their scalar multipliers -/

open Filter Topology Finset Classical
open scoped ENNReal
noncomputable section

namespace BL.F1.Tree

/-- Every Hilbert block is separable, with dense span of the coordinate axes. -/
instance blockSeparable : TopologicalSpace.SeparableSpace Block := by
  let e (i : ℕ) : Block := lp.single 2 i 1
  let S := Submodule.span ℝ (Set.range e)
  have hd : Dense (S : Set Block) := by
    intro x
    have hs := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x
    refine isClosed_closure.mem_of_tendsto hs (Eventually.of_forall ?_)
    intro s
    apply subset_closure
    refine S.sum_mem ?_
    intro i _
    have hi : e i ∈ S := Submodule.subset_span (Set.mem_range_self _)
    simpa [e, ← lp.single_smul] using S.smul_mem (x i) hi
  apply TopologicalSpace.isSeparable_univ_iff.mp
  rw [← hd.closure_eq]
  exact (Set.countable_range e).isSeparable.span.closure

theorem J_closed (γ : Branch) : IsClosed (Set.range (J γ)) := by
  have h : AntilipschitzWith 1 (J γ) :=
    (J γ).antilipschitz_of_bound (fun v => by simpa using J_lower γ v)
  exact h.isClosed_range (J γ).uniformContinuous

theorem coord_norm (γ : Branch) : ‖coord γ‖ ≤ 1 :=
  (coord γ).opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact ev_bound _ _

theorem coord_leftInverse (γ : Branch) : Function.LeftInverse (coord γ) (J γ) :=
  fun v => by rw [coord_J, if_pos rfl]

/-- Coordinatewise contraction by scalars contracts the tree norm. -/
theorem norm_le_of_coord {x y : E}
    (h : ∀ γ, ∃ t : ℝ, |t| ≤ 1 ∧ coord γ x = t • coord γ y) :
    ‖x‖ ≤ ‖y‖ := by
  apply norm_le (norm_nonneg _)
  rintro (γ | c)
  · obtain ⟨t, ht, he⟩ := h γ
    change ‖coord γ x‖ ≤ ‖y‖
    rw [he, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (ev_bound _ _)
  · rw [cut_eval, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 ^ c.k : ℝ)⁻¹),
        inv_mul_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
      (cut_bound c.k c.s c.same c.sep y))
    intro γ _
    obtain ⟨t, ht, he⟩ := h γ
    rw [abs_mul, he, map_smul, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (c.he γ)).trans
      (mul_le_of_le_one_left (abs_nonneg _) ht)

private def projection (s : Finset Branch) : E →L[ℝ] E :=
  ∑ γ ∈ s, (J γ).comp (coord γ)

private lemma projection_apply (s : Finset Branch) (x : E) :
    projection s x = ∑ γ ∈ s, J γ (coord γ x) := by
  simp [projection]

private lemma coord_projection (s : Finset Branch) (x : E) (γ : Branch) :
    coord γ (projection s x) = if γ ∈ s then coord γ x else 0 := by
  rw [projection_apply, map_sum]
  simp only [coord_J, sum_ite_eq']

private lemma projection_residue (s : Finset Branch) (x : E) :
    ‖x - projection s x‖ ≤ ‖x‖ := by
  apply norm_le_of_coord
  intro γ
  rw [map_sub, coord_projection]
  split
  · exact ⟨0, by norm_num, by simp⟩
  · exact ⟨1, by norm_num, by simp⟩

private lemma projection_eventually (x : E)
    (hx : x ∈ Submodule.span ℝ {x : E | ∃ γ v, J γ v = x}) :
    ∀ᶠ s in (atTop : Filter (Finset Branch)), projection s x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ,v,rfl⟩ := hx
    filter_upwards [eventually_ge_atTop ({γ} : Finset Branch)] with s hs
    have hγ : γ ∈ s := hs (mem_singleton_self _)
    rw [projection_apply]
    simp [coord_J, apply_ite, hγ]
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with s h₁ h₂
    rw [map_add, h₁, h₂]
  | smul a x _ hx =>
    filter_upwards [hx] with s h
    rw [map_smul, h]

/-- Every vector is the unconditional sum of its block projections. -/
theorem hasSum_blocks (x : E) : HasSum (fun γ => J γ (coord γ x)) x := by
  change Tendsto (fun s : Finset Branch => ∑ γ ∈ s, J γ (coord γ x)) atTop (𝓝 x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v,hv,hspan⟩ := Metric.dense_iff.mp J_dense x ε hε
  filter_upwards [projection_eventually v hspan] with s hs
  have h := projection_residue s (x-v)
  rw [map_sub, hs, sub_sub_sub_cancel_right] at h
  rw [← projection_apply, dist_comm, dist_eq_norm]
  exact h.trans_lt (by rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hv)

/-- Unconditional decomposition and uniform two-sided estimates for each
copy of the separable Hilbert space. -/
theorem blocks :
    (∀ x : E, HasSum (fun γ => J γ (coord γ x)) x) ∧
    (∀ γ (v : Block), ‖v‖ ≤ ‖J γ v‖ ∧ ‖J γ v‖ ≤ 2 * ‖v‖) :=
  ⟨hasSum_blocks, fun γ v => ⟨J_lower γ v, J_bound γ v⟩⟩


/-- The order-independent expansion determines all block coordinates. -/
theorem coord_of_hasSum (x : E) (v : Branch → Block)
    (h : HasSum (fun γ => J γ (v γ)) x) (γ : Branch) : coord γ x = v γ := by
  apply HasSum.unique ((coord γ).hasSum h)
  convert hasSum_ite_eq γ (v γ) using 1
  funext η
  rw [coord_J]
  split <;> simp_all only

/-- Block evaluations separate the vectors in the completion. -/
theorem ext_coord {x y : E} (h : ∀ γ, coord γ x = coord γ y) : x = y := by
  apply HasSum.unique (hasSum_blocks x)
  simp_rw [h]
  exact hasSum_blocks y

private lemma finite_multiplier_bound (s : Finset Branch) (a : Branch → ℝ)
    (ha : ∀ γ, |a γ| ≤ 1) (v : Branch → Block) :
    ‖∑ γ ∈ s, a γ • J γ (v γ)‖ ≤ ‖∑ γ ∈ s, J γ (v γ)‖ := by
  apply norm_le_of_coord
  intro γ
  refine ⟨a γ, ha γ, ?_⟩
  rw [map_sum, map_sum, Finset.smul_sum]
  refine sum_congr rfl ?_
  intro η _
  rw [map_smul, coord_J]
  split
  · next h => rw [h]
  · simp

theorem summable_multiplier (x : E) (a : Branch → ℝ) (ha : ∀ γ, |a γ| ≤ 1) :
    Summable fun γ => a γ • J γ (coord γ x) := by
  apply summable_iff_vanishing.mpr
  intro U hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp (hasSum_blocks x).summable
    (Metric.ball 0 ε) (Metric.ball_mem_nhds _ hε)
  refine ⟨s, ?_⟩
  intro t ht
  apply hball
  rw [mem_ball_zero_iff]
  exact (finite_multiplier_bound t a ha (fun γ => coord γ x)).trans_lt
    (mem_ball_zero_iff.mp (hs t ht))

/-- Arbitrary contractions of whole blocks operate on the completed space. -/
theorem multiplier (a : Branch → ℝ) (ha : ∀ γ, |a γ| ≤ 1) :
    ∃ T : E →L[ℝ] E, ‖T‖ ≤ 1 ∧ ∀ x γ, coord γ (T x) = a γ • coord γ x := by
  let T (x : E) := ∑' γ, a γ • J γ (coord γ x)
  have he (x : E) (γ : Branch) : coord γ (T x) = a γ • coord γ x := by
    refine coord_of_hasSum _ (fun η => a η • coord η x) ?_ γ
    simp_rw [map_smul]
    exact (summable_multiplier x a ha).hasSum
  let S : E →ₗ[ℝ] E := {
    toFun := T
    map_add' x y := by
      apply ext_coord
      intro γ
      simp only [map_add, he, smul_add]
    map_smul' c x := by
      apply ext_coord
      intro γ
      simp only [he, map_smul, RingHom.id_apply, smul_comm c] }
  have hb (x : E) : ‖S x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact norm_le_of_coord fun γ => ⟨a γ, ha γ, he x γ⟩
  exact ⟨S.mkContinuous 1 hb, S.mkContinuous_norm_le zero_le_one hb, he⟩

/-- Every change of signs of whole blocks is isometric. -/
theorem change_signs (a : Branch → ℝ) (ha : ∀ γ, |a γ| = 1) :
    ∃ T : E →L[ℝ] E, (∀ x γ, coord γ (T x) = a γ • coord γ x) ∧
      (∀ x, T (T x) = x) ∧ (∀ x, ‖T x‖ = ‖x‖) := by
  obtain ⟨T, hb, he⟩ := multiplier a (fun γ => (ha γ).le)
  have hinv (x : E) : T (T x) = x := by
    apply ext_coord
    intro γ
    have hs : a γ * a γ = 1 := by rw [← sq, ← sq_abs, ha, one_pow]
    rw [he, he, smul_smul, hs, one_smul]
  have hnorm (x : E) : ‖T x‖ ≤ ‖x‖ := by
    simpa using (T.le_of_opNorm_le hb x)
  exact ⟨T, he, hinv, fun x => le_antisymm (hnorm x) (by simpa [hinv] using hnorm (T x))⟩

end BL.F1.Tree
end
