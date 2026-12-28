import Lean_Code.Free.Represent.Cut

/-!
# Extension from an ideal and gluing additive families

We use the seminorm x ↦ f |x| directly. Thus no normed quotient or
completion of the source needs to be identified with an abstract AL-space.
-/

open Filter Topology

namespace BL.F8.Rep

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma gauge_add {f : Form X} (hf : Monotone f) (x y : X) :
    f |x+y| ≤ f |x| + f |y| :=
  (hf (abs_add_le x y)).trans_eq (map_add f _ _)

private lemma gauge_sub {f : Form X} (hf : Monotone f) (x y : X) :
    f |x-y| ≤ f |x| + f |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using gauge_add hf x (-y)

private lemma gauge_dist {f : Form X} (hf : Monotone f) (x y : X) :
    abs (f |x| - f |y|) ≤ f |x-y| := by
  rw [abs_sub_le_iff]
  constructor
  · have h := gauge_add hf (x-y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := gauge_add hf (y-x) x
    rw [sub_add_cancel, abs_sub_comm y x] at h
    linarith

private lemma gauge_triple {f : Form X} (hf : Monotone f)
    (x y z a b c : X) :
    abs (f |a+b-c| - f |x+y-z|) ≤ f |x-a| + f |y-b| + f |z-c| := by
  refine (gauge_dist hf _ _).trans ?_
  rw [abs_sub_comm (a+b-c), show x+y-z-(a+b-c) = (x-a)+(y-b)-(z-c) by abel]
  exact (gauge_sub hf _ _).trans (add_le_add (gauge_add hf _ _) le_rfl)

variable [HasSolidNorm X]

/-- It suffices to realize the norms of triples with coefficients 1,1,-1
on the ideal. This includes the distance and all the additive relations. -/
theorem extend_chart {f : Form X} (hf : Monotone f) {u : X} (hl : Local u f)
    (H : X → Y) (hH : ∀ x y z, BoundedBy u x → BoundedBy u y → BoundedBy u z →
      ‖H x + H y - H z‖ = f |x+y-z|) :
    ∃ (T : X →L[ℝ] Y) (a : X → ℕ → X), (∀ x, ‖T x‖ = f |x|) ∧
      ∀ x, Tendsto (fun n => H (a x n)) atTop (𝓝 (T x)) := by
  choose a ha using fun x (n : ℕ) =>
    hl x (1 / (n + 1 : ℝ)) (by positivity)
  have he (x : X) : Tendsto (fun n => f |x - a x n|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => mono_pos hf (abs_nonneg _))
      (fun n => (ha x n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : H 0 = 0 := by
    apply norm_eq_zero.mp
    simpa using hH 0 0 0 (.zero u) (.zero u) (.zero u)
  have hseq (x : X) : CauchySeq (fun n => H (a x n)) := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((he x).eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    have hc := hH (a x m) 0 (a x n) (ha _ _).1 (.zero u) (ha _ _).1
    rw [h0, add_zero, add_zero] at hc
    rw [dist_eq_norm, hc, show a x m - a x n = (x-a x n)-(x-a x m) by abel]
    exact (gauge_sub hf _ _).trans_lt (by linarith [hN m hm, hN n hn])
  choose t ht using fun x => cauchySeq_tendsto_of_complete (hseq x)
  have h3 (x y z : X) : ‖t x + t y - t z‖ = f |x+y-z| := by
    have hc : Tendsto (fun n => f |a x n + a y n - a z n|) atTop (𝓝 (f |x+y-z|)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (g := fun n => f |x - a x n| + f |y - a y n| + f |z - a z n|)
        (fun _ => norm_nonneg _) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs]
        exact gauge_triple hf x y z (a x n) (a y n) (a z n)
      · simpa only [add_zero] using ((he x).add (he y)).add (he z)
    exact tendsto_nhds_unique_of_eventuallyEq (((ht x).add (ht y)).sub (ht z)).norm hc
      (Eventually.of_forall (fun n => hH _ _ _ (ha x n).1 (ha y n).1 (ha z n).1))
  have hn (x : X) : ‖t x‖ = f |x| := by simpa using h3 x x x
  let T : X →+ Y := {
    toFun := t
    map_zero' := norm_eq_zero.mp (by simpa using hn 0)
    map_add' := fun x y => (sub_eq_zero.mp (norm_eq_zero.mp
      (by simpa using h3 x y (x+y) : ‖t x + t y - t (x+y)‖ = 0))).symm }
  have hcont : Continuous T :=
    AddMonoidHomClass.continuous_of_bound T ‖f‖ (fun x => (hn x).trans_le (form_bound f x))
  exact ⟨T.toRealLinearMap hcont, a, hn, ht⟩

theorem glue {ι : Type*} (f : Form X) (T : ι → X →L[ℝ] Y)
    (hfinite : ∀ (s : Finset ι) (x : X), ‖∑ i ∈ s, T i x‖ = ∑ i ∈ s, ‖T i x‖)
    (hseries : ∀ x, HasSum (fun i => ‖T i x‖) (f |x|)) :
    ∃ Q : X →L[ℝ] Y, ∀ x, ‖Q x‖ = f |x| := by
  let q (x : X) := ∑' i, T i x
  have hs (x : X) : HasSum (fun i => T i x) (q x) := (hseries x).summable.of_norm.hasSum
  have hn (x : X) : ‖q x‖ = f |x| :=
    tendsto_nhds_unique_of_eventuallyEq (hs x).norm (hseries x)
      (Eventually.of_forall (fun s => hfinite s x))
  let A : X →+ Y := {
    toFun := q
    map_zero' := norm_eq_zero.mp (by simpa using hn 0)
    map_add' := fun x y => (hs (x+y)).unique (by simpa only [map_add] using (hs x).add (hs y)) }
  have hc : Continuous A :=
    AddMonoidHomClass.continuous_of_bound A ‖f‖ (fun x => (hn x).trans_le (form_bound f x))
  exact ⟨A.toRealLinearMap hc, hn⟩

end BL.F8.Rep
