import Lean_Code.Dyadic.Reflexive.Basics

/-!
# Order convergence in reflexive real Banach lattices

The bidual embedding is an order embedding. A bounded increasing net
has a weak-star cluster point in its image, and geometric Hahn–Banach
separation upgrades the convergence to norm convergence.
-/

open Filter Topology Set
open scoped BL
noncomputable section

namespace BL.Q8
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]

theorem Reflexive.dedekind (hr : Reflexive X) : IsDedekindComplete X := by
  intro s hn hb
  obtain ⟨b, hb⟩ := hb
  have hu : incl X b ∈ upperBounds (incl X '' s) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (incl_le_iff _ _).mpr (hb hu)
  obtain ⟨w, hw⟩ := dual_complete (incl X '' s) (hn.image _) ⟨_, hu⟩
  obtain ⟨y, hy⟩ := hr w
  subst w
  refine ⟨y, fun u hu => (incl_le_iff _ _).mp (hw.1 (mem_image_of_mem _ hu)), ?_⟩
  intro u hu
  apply (incl_le_iff y u).mp
  apply hw.2
  rintro _ ⟨v, hv, rfl⟩
  exact (incl_le_iff _ _).mpr (hu hv)

/-- A norm-bounded increasing net, even without an a priori order bound,
converges to its supremum in every reflexive normed lattice. -/
theorem Reflexive.increasing {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (hr : Reflexive X) (v : ι → X) (hm : Monotone v) (M : ℝ) (hb : ∀ i, ‖v i‖ ≤ M) :
    ∃ x, IsLUB (Set.range v) x ∧ Tendsto v atTop (𝓝 x) := by
  let F (i : ι) := (incl X (v i)).toWeakDual
  have hK := WeakDual.isCompact_closedBall (0 : Bidual X) M
  have hu : map F atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : Bidual X) M) := by
    apply le_principal_iff.mpr
    rw [mem_map]
    apply Eventually.of_forall
    intro i
    change incl X (v i) ∈ Metric.closedBall 0 M
    rw [Metric.mem_closedBall]
    exact (dist_zero_right (incl X (v i))).le.trans ((incl_norm _).le.trans (hb i))
  obtain ⟨w, _, hw⟩ := hK.exists_clusterPt hu
  obtain ⟨x, hx⟩ := hr w.toStrongDual
  have he (f : Dual X) (c : ℝ) (h : ∀ᶠ i in atTop, c ≤ f (v i)) : c ≤ f x := by
    change c ≤ incl X x f
    rw [hx, WeakDual.toStrongDual_apply]
    by_contra! hlt
    have hc : MapClusterPt w atTop F := hw
    have hfreq : ∃ᶠ i in atTop, F i f < c :=
      hc.frequently ((WeakDual.eval_continuous f).continuousAt.eventually (gt_mem_nhds hlt))
    obtain ⟨i, hi, hhi⟩ := (hfreq.and_eventually h).exists
    exact hi.not_ge hhi
  have hup (i : ι) : v i ≤ x := by
    apply (incl_le_iff _ _).mp
    intro f hf
    apply he
    filter_upwards [eventually_ge_atTop i] with j hj
    exact dual_mono_iff.mpr hf (hm hj)
  let S := {y : X | ∃ i, y ≤ v i}
  have hconv : Convex ℝ S := by
    rintro y ⟨i, hi⟩ z ⟨j, hj⟩ a b ha hb' hab
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, convex_Iic (𝕜 := ℝ) (v k) (hi.trans (hm hik)) (hj.trans (hm hjk)) ha hb' hab⟩
  have hmem : x ∈ closure S := by
    by_contra hn
    obtain ⟨f, c, hlt, hge⟩ := geometric_hahn_banach_point_closed hconv.closure isClosed_closure hn
    exact hlt.not_ge (he f c (Eventually.of_forall fun i =>
      (hge _ (subset_closure (show v i ∈ S from ⟨i, le_rfl⟩))).le))
  have ht : Tendsto v atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨y, ⟨i, hi⟩, hy⟩ := Metric.mem_closure_iff.mp hmem ε hε
    filter_upwards [eventually_ge_atTop i] with j hj
    rw [dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at hy
    refine lt_of_le_of_lt (norm_le_norm_of_abs_le_abs ?_) hy
    rw [abs_of_nonneg (sub_nonneg.mpr (hup j))]
    exact (sub_le_sub_left (hi.trans (hm hj)) x).trans (le_abs_self _)
  exact ⟨x, isLUB_of_tendsto_atTop hm ht, ht⟩

/-- Truncations converge in norm to their principal projections. -/
theorem Reflexive.truncations (hr : Reflexive X) {u x : X} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => x ⊓ n • u) atTop (𝓝 (principalProj hr.dedekind u x)) := by
  obtain ⟨y, hy, ht⟩ := hr.increasing (fun n : ℕ => x ⊓ n • u)
    (fun _ _ h => inf_le_inf_left _ (nsmul_le_nsmul_left hu h)) ‖x‖
    (fun n => norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg (le_inf hx (nsmul_nonneg hu n))).le.trans (inf_le_left.trans (le_abs_self _))))
  rw [← hy.unique (principalProj_isLUB _ hx hu)]
  exact ht

end BL.Q8
