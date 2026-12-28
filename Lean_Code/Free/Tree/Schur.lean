import Lean_Code.Free.WCG

/-!
# A uniform diagonal estimate on weakly compact sets

A family of coordinate functionals with uniformly bounded absolute sums
cannot have a large diagonal along a sequence in a weakly compact set.
We work with scalar series directly, without constructing a separate
operator into the summable sequences.
-/

open Filter Topology Finset
noncomputable section
namespace BL.F1

private abbrev tailFilter : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

private theorem tailFilter_le : tailFilter ≤ atTop := Ultrafilter.of_le _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem weak_limit {K : Set X} (hK : IsCompact (toWeakSpace ℝ X '' K))
    (x : ℕ → X) (hx : ∀ n, x n ∈ K) :
    ∃ z : X, ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) tailFilter (𝓝 (f z)) := by
  let u := fun n => toWeakSpace ℝ X (x n)
  have hu : toWeakSpace ℝ X '' K ∈ (Ultrafilter.of (atTop : Filter ℕ)).map u := by
    apply Ultrafilter.mem_map.mpr
    change {n | u n ∈ toWeakSpace ℝ X '' K} ∈ tailFilter
    exact Eventually.of_forall fun n => ⟨x n, hx n, rfl⟩
  obtain ⟨_, ⟨z,_,rfl⟩, hz⟩ := hK.ultrafilter_le_nhds' _ hu
  rw [Ultrafilter.coe_map] at hz
  have ht : Tendsto u tailFilter (𝓝 (toWeakSpace ℝ X z)) := hz
  refine ⟨z, ?_⟩
  intro f
  have hcont : Continuous (fun w : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ X).flip f
  exact hcont.continuousAt.tendsto.comp ht

/-- Thin a matrix null along each line to one with very small off-diagonal
entries. The diagonal must remain inside a prescribed large set. -/
private theorem thin_matrix (a : ℕ → ℕ → ℝ)
    (hr : ∀ i, Tendsto (a i) tailFilter (𝓝 0))
    (hc : ∀ j, Tendsto (fun n => a n j) tailFilter (𝓝 0))
    (r : ℕ → ℝ) (hpos : ∀ i, 0 < r i) (P : ℕ → Prop) (hP : ∀ᶠ i in tailFilter, P i) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, P (g i)) ∧
      ∀ i j, j < i → |a (g i) (g j)| < r i ∧ |a (g j) (g i)| < r i := by
  have step (i : ℕ) (b : Fin i → ℕ) : ∃ n : ℕ, P n ∧
      ∀ j : Fin i, b j < n ∧ |a n (b j)| < r i ∧ |a (b j) n| < r i := by
    apply Eventually.exists (f := tailFilter)
    apply hP.and
    apply eventually_all.mpr
    intro j
    have hε : |(0 : ℝ)| < r i := by simpa using hpos i
    exact ((eventually_gt_atTop (b j)).filter_mono tailFilter_le).and
      (((hc (b j)).abs.eventually_lt_const hε).and ((hr (b j)).abs.eventually_lt_const hε))
  choose next hnext using step
  let recStep (i : ℕ) (b : ∀ j, j < i → ℕ) := next i (fun j => b j.val j.isLt)
  let g (i : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) i recStep
  have hg (i : ℕ) : P (g i) ∧ ∀ j : Fin i, g j < g i ∧
      |a (g i) (g j)| < r i ∧ |a (g j) (g i)| < r i := by
    have heq : g i = next i (fun j => g j) := Nat.strongRecOn_eq recStep i
    rw [heq]
    exact hnext i _
  exact ⟨g, fun j i h => ((hg i).2 ⟨j,h⟩).1, fun i => (hg i).1,
    fun i j h => ((hg i).2 ⟨j,h⟩).2⟩


private def budget (ε : ℝ) (i : ℕ) := ε / 16 * (1/2 : ℝ) ^ i

private lemma budget_antitone {ε : ℝ} (hε : 0 < ε) : Antitone (budget ε) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) h) (by positivity)

private lemma budget_small {ε : ℝ} (hε : 0 < ε) (s : Finset ℕ) :
    ∑ i ∈ s, budget ε i ≤ ε / 8 := by
  have hs : Summable (budget ε) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  refine (hs.sum_le_tsum s (fun i _ => by unfold budget; positivity)).trans ?_
  unfold budget
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  linarith

private lemma large_total {a : ℕ → ℝ} (ha : Summable a)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) (hj : ε / 2 ≤ |a j|)
    (hsmall : ∀ i, i ≠ j → |a i| ≤ budget ε i) :
    ε / 4 ≤ |∑' i, a i| := by
  apply ge_of_tendsto ha.hasSum.abs
  filter_upwards [eventually_ge_atTop ({j} : Finset ℕ)] with s hs
  have hjs : j ∈ s := hs (mem_singleton_self j)
  have he : |∑ i ∈ s.erase j, a i| ≤ ε / 8 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (budget_small hε _))
    exact fun i hi => hsmall i (mem_erase.mp hi).1
  have ht := abs_sub (∑ i ∈ s, a i) (∑ i ∈ s.erase j, a i)
  have heq : ∑ i ∈ s, a i - ∑ i ∈ s.erase j, a i = a j :=
    sub_eq_iff_eq_add.mpr (add_sum_erase _ _ hjs).symm
  rw [heq] at ht
  change ε / 4 ≤ |∑ i ∈ s, a i|
  linarith

private lemma sum_functional (f : ℕ → X →L[ℝ] ℝ) (C : ℝ)
    (hb : ∀ (s : Finset ℕ) (x : X), ∑ j ∈ s, |f j x| ≤ C * ‖x‖)
    (g : ℕ → ℕ) (hg : Function.Injective g) :
    ∃ F : X →L[ℝ] ℝ, ∀ x, F x = ∑' i, f (g i) x := by
  have hsum (x : X) : Summable (fun i => f (g i) x) :=
    (summable_of_sum_le (f := fun i => |f i x|) (fun _ => abs_nonneg _)
      (fun s => hb s x)).of_abs.comp_injective hg
  let T : X →ₗ[ℝ] ℝ := {
    toFun x := ∑' i, f (g i) x
    map_add' x y := by simpa only [map_add] using (hsum x).tsum_add (hsum y)
    map_smul' c x := by simp [tsum_mul_left] }
  have hT (x : X) : ‖T x‖ ≤ C * ‖x‖ := by
    change ‖∑' i, f (g i) x‖ ≤ C * ‖x‖
    have hsn := (hsum x).norm
    refine (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_of_sum_le ?_)
    intro s
    have h := hb (s.image g) x
    rw [sum_image hg.injOn] at h
    simpa only [Real.norm_eq_abs] using h
  exact ⟨T.mkContinuous C hT, fun _ => rfl⟩


/-- A weakly compact set cannot witness a uniformly large diagonal for
functionals whose finite absolute sums admit a common bound. -/
theorem uniformL1Tails {K : Set X} (hK : IsCompact (toWeakSpace ℝ X '' K))
    (f : ℕ → X →L[ℝ] ℝ) (C : ℝ)
    (hb : ∀ (s : Finset ℕ) (x : X), ∑ j ∈ s, |f j x| ≤ C * ‖x‖)
    (x : ℕ → X) (hx : ∀ n, x n ∈ K) {ε : ℝ} (hε : 0 < ε)
    (hdiag : ∀ n, ε ≤ |f n (x n)|) : False := by
  obtain ⟨z, hz⟩ := weak_limit hK x hx
  have hsum (y : X) : Summable (fun i => f i y) :=
    (summable_of_sum_le (f := fun i => |f i y|) (fun _ => abs_nonneg _)
      (fun s => hb s y)).of_abs
  let a (i j : ℕ) := f i (x j - z)
  have hr (i : ℕ) : Tendsto (a i) tailFilter (𝓝 0) := by
    simpa [a, map_sub] using (hz (f i)).sub_const (f i z)
  have hc (j : ℕ) : Tendsto (fun n => a n j) tailFilter (𝓝 0) :=
    (hsum _).tendsto_atTop_zero.mono_left tailFilter_le
  have hd : ∀ᶠ n in tailFilter, ε / 2 ≤ |a n n| := by
    have hu := (hsum z).tendsto_atTop_zero.abs.eventually_lt_const
      (show |(0 : ℝ)| < ε / 2 by simp [hε])
    filter_upwards [hu.filter_mono tailFilter_le] with n hn
    have hu' := abs_add_le (f n (x n - z)) (f n z)
    rw [← map_add, sub_add_cancel] at hu'
    unfold a
    linarith [hdiag n]
  obtain ⟨g, hg, hdiag', hsmall⟩ := thin_matrix a hr hc (budget ε)
    (fun i => by unfold budget; positivity) (fun i => ε / 2 ≤ |a i i|) hd
  obtain ⟨F, hF⟩ := sum_functional f C hb g hg.injective
  obtain ⟨w, hw⟩ := weak_limit hK (x ∘ g) (fun i => hx _)
  have hw' (G : X →L[ℝ] ℝ) :
      Tendsto (fun n => G (x (g n) - z)) tailFilter (𝓝 (G (w - z))) := by
    simpa only [Function.comp_apply, map_sub] using (hw G).sub_const (G z)
  have hzero (i : ℕ) : f (g i) (w - z) = 0 := by
    have ht : Tendsto (fun n => f (g i) (x (g n) - z)) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        ((show Summable (budget ε) from
          (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
            (by norm_num)).mul_left _).tendsto_atTop_zero)
      filter_upwards [eventually_gt_atTop i] with n hn
      rw [sub_zero, Real.norm_eq_abs]
      exact (hsmall n i hn).2.le
    exact tendsto_nhds_unique (hw' (f (g i))) (ht.mono_left tailFilter_le)
  have hFzero : F (w-z) = 0 := by rw [hF]; simp [hzero]
  have hlarge (j : ℕ) : ε / 4 ≤ |F (x (g j) - z)| := by
    rw [hF]
    apply large_total ((hsum _).comp_injective hg.injective) hε j (hdiag' j)
    intro i hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hsmall j i h).2.le.trans (budget_antitone hε h.le)
    · exact (hsmall i j h).1.le
  have hfinal := ge_of_tendsto (hw' F).abs (Eventually.of_forall hlarge)
  rw [hFzero, abs_zero] at hfinal
  linarith

end BL.F1
end
