import Lean_Code.FX.Insert

/-! # The order continuous dual of the countable Baire cube

The test is imposed on arbitrary decreasing families of positive elements
with infimum zero. Only one small value in each such family is needed.
Neither boundedness nor positivity of the functional is assumed.
-/

open Filter Topology Set
noncomputable section
namespace BL.FX

def DecreasingTest {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    (φ : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ s : Set E, s.Nonempty → DirectedOn (· ≥ ·) s → IsGLB s 0 →
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ s, ∀ b ∈ s, b ≤ a → |φ b| < ε

private theorem DecreasingTest.small {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] {φ : E →ₗ[ℝ] ℝ} (h : DecreasingTest φ)
    {I : Type} [Nonempty I] [Preorder I] [IsDirectedOrder I] (x : I → E)
    (hx : Antitone x) (h0 : IsGLB (range x) 0) {ε : ℝ} (he : 0 < ε) :
    ∃ i, |φ (x i)| < ε := by
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := h _ (range_nonempty x) (directedOn_range.mpr
    (fun i j => by
      obtain ⟨k,hk,hk'⟩ := exists_ge_ge i j
      exact ⟨k,hx hk,hx hk'⟩)) h0 ε he
  exact ⟨i,hi _ (mem_range_self _) le_rfl⟩

namespace X
open Borel

private def high (n k : ℕ) (x : X) : X :=
  ofG (mk (fun t => if k ≤ (t n).1 then x.rep t else 0)) (by
    refine ⟨⟨_,Measurable.ite (measurableSet_le measurable_const
      (measurable_pi_apply n).fst) x.meas_rep measurable_const,rfl⟩, ‖x‖,?_⟩
    rw [mk_abs]
    apply mk_le.mpr
    filter_upwards [norm_rep.mp (le_refl ‖x‖)] with t ht
    split
    · exact ht
    · exact (abs_zero (α := ℝ)).le.trans (norm_nonneg _))

private theorem rep_nonneg {x : X} (hx : 0 ≤ x) : ∀ᶠ t in res, 0 ≤ x.rep t := by
  rw [le_iff,val_zero,← mk_rep x] at hx
  exact Germ.coe_nonneg.mp hx

private theorem high_nonneg (n k) {x : X} (hx : 0 ≤ x) : 0 ≤ high n k x := by
  apply le_iff.mpr
  change mk (fun _ => 0) ≤ mk (fun t => if k ≤ (t n).1 then x.rep t else 0)
  apply mk_le.mpr
  filter_upwards [rep_nonneg hx] with t ht
  split <;> first | exact ht | exact le_rfl

private theorem high_le (n k) {x : X} (hx : 0 ≤ x) : high n k x ≤ x := by
  rw [le_iff,← mk_rep x]
  change mk (fun t => if k ≤ (t n).1 then x.rep t else 0) ≤ mk x.rep
  apply mk_le.mpr
  filter_upwards [rep_nonneg hx] with t ht
  split <;> first | exact ht | exact le_rfl

private theorem high_anti (n) {x : X} (hx : 0 ≤ x) :
    Antitone (fun k => high n k x) := by
  intro i j hij
  apply le_iff.mpr
  change mk (fun t => if j ≤ (t n).1 then x.rep t else 0) ≤
    mk (fun t => if i ≤ (t n).1 then x.rep t else 0)
  apply mk_le.mpr
  filter_upwards [rep_nonneg hx] with t ht
  split_ifs with h h' <;> first | exact ht | exact le_rfl | omega

private theorem high_glb (n) {x : X} (hx : 0 ≤ x) :
    IsGLB (range fun k => high n k x) 0 := by
  constructor
  · rintro _ ⟨k,rfl⟩
    exact high_nonneg _ _ hx
  intro y hy
  have H (k) : ∀ᶠ t in res, y.rep t ≤ if k ≤ (t n).1 then x.rep t else 0 := by
    have hh := le_iff.mp (hy (mem_range_self k))
    rw [← mk_rep y] at hh
    exact mk_le.mp hh
  rw [le_iff,← mk_rep y]
  change mk y.rep ≤ mk (fun _ => 0)
  apply mk_le.mpr
  filter_upwards [eventually_countable_forall.mpr H] with t h
  simpa using h ((t n).1 + 1)

private theorem escape (k : ℕ → ℕ) : ∀ᶠ t in res, ∃ n, k n ≤ (t n).1 := by
  let U := {t : Ω | ∃ n, k n ≤ (t n).1}
  have ho : IsOpen U := by
    rw [show U = ⋃ n : ℕ, {t : Ω | k n ≤ (t n).1} by ext; simp [U]]
    exact isOpen_iUnion fun n => (isOpen_discrete {d : D | k n ≤ d.1}).preimage
      (show Continuous (fun t : Ω => t n) from continuous_apply n)
  apply residual_of_dense_open ho
  intro t
  let a (n : ℕ) : Ω := Function.update t n (k n,0)
  have ht : Tendsto a atTop (𝓝 t) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ne_atTop i] with n hn
    exact Function.update_of_ne (Ne.symm hn) _ _
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun n => ⟨n, by simp [a]⟩

private theorem recursive_glb (y : ℕ → X) (k : ℕ → ℕ)
    (hp : ∀ i, 0 ≤ y i) (hs : ∀ i, y (i+1) = y i - high i (k i) (y i)) :
    IsGLB (range y) 0 := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact hp i
  intro z hz
  have H (i) : ∀ᶠ t in res, z.rep t ≤
      (y i).rep t - (if k i ≤ (t i).1 then (y i).rep t else 0) := by
    have hh : z ≤ y (i+1) := hz (mem_range_self _)
    rw [hs,le_iff,val_sub,← mk_rep z,← mk_rep (y i)] at hh
    exact mk_le.mp hh
  rw [le_iff,← mk_rep z]
  change mk z.rep ≤ mk (fun _ => 0)
  apply mk_le.mpr
  filter_upwards [eventually_countable_forall.mpr H,escape k] with t h he
  obtain ⟨i,hi⟩ := he
  simpa only [if_pos hi,sub_self] using h i

theorem test_zero {φ : X →ₗ[ℝ] ℝ} (h : DecreasingTest φ) (x : X) (hx : 0 ≤ x) :
    φ x = 0 := by
  by_contra hn
  let δ := |φ x| / 3
  have hp : 0 < δ := div_pos (abs_pos.mpr hn) (by norm_num)
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have H (n : ℕ) (y : X) (hy : 0 ≤ y) :
      ∃ k, |φ (high n k y)| < δ * r^(n+1) :=
    h.small _ (high_anti n hy) (high_glb n hy) (by positivity)
  choose! k hk using H
  let y (n : ℕ) : X := Nat.rec (motive := fun _ => X) x
    (fun i z => z - high i (k i z) z) n
  have hs (i : ℕ) : y (i+1) = y i - high i (k i (y i)) (y i) := rfl
  have hy (i) : 0 ≤ y i := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [hs]; exact sub_nonneg.mpr (high_le _ _ ih)
  have hm : Antitone y := antitone_nat_of_succ_le fun i => by
    rw [hs]
    exact sub_le_self _ (high_nonneg _ _ (hy i))
  have hb (i : ℕ) : |φ x - φ (y i)| ≤ δ * (1 - r^i) := by
    induction i with
    | zero => simp [show y 0 = x from rfl]
    | succ i ih =>
      rw [hs,map_sub,← sub_add]
      refine (abs_add_le ..).trans ((add_le_add ih (hk i (y i) (hy i)).le).trans ?_)
      rw [pow_succ]
      unfold r
      exact le_of_eq (by ring)
  obtain ⟨i,hi⟩ := h.small y hm (recursive_glb y (fun i => k i (y i)) hy hs) hp
  have hu : |φ x - φ (y i)| ≤ δ := (hb i).trans
    (mul_le_of_le_one_right hp.le (sub_le_self _ (pow_nonneg hr.le _)))
  have ht := abs_sub_le (φ x) (φ (y i)) 0
  rw [sub_zero,sub_zero] at ht
  unfold δ at hi hu
  linarith [abs_pos.mpr hn]

end X

namespace Rows.Space

variable {I : Type} [Fintype I] [Nonempty I] {R : Rows I}

private theorem ins_mono (v : R.G.V) : Monotone (ins R v) := by
  intro x y he
  apply le_iff.mpr
  intro w
  by_cases h : w = v
  · simpa only [h,co_ins] using he
  rw [co_ins_ne _ _ _ h,co_ins_ne _ _ _ h]

private theorem restricted_test {φ : R.Space →ₗ[ℝ] ℝ} (h : DecreasingTest φ)
    (v : R.G.V) : DecreasingTest (φ.comp (ins R v).toLinearMap) := by
  intro s hs hd hl ε he
  let T := ins R v '' s
  have ht : DirectedOn (· ≥ ·) T := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hxz,hyz⟩ := hd _ hx _ hy
    exact ⟨_,⟨z,hz,rfl⟩,ins_mono v hxz,ins_mono v hyz⟩
  have hu : IsGLB T 0 := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      simpa only [map_zero] using ins_mono (R := R) v (hl.1 hx)
    intro z hz
    apply le_iff.mpr
    intro w
    rw [co_zero]
    by_cases hw : w = v
    · subst w
      apply hl.2
      intro x hx
      have hh := le_iff.mp (hz (show ins R v x ∈ T from ⟨x,hx,rfl⟩)) v
      rwa [co_ins] at hh
    obtain ⟨x,hx⟩ := hs
    have hh := le_iff.mp (hz (show ins R v x ∈ T from ⟨x,hx,rfl⟩)) w
    rwa [co_ins_ne _ _ _ hw] at hh
  obtain ⟨_,⟨x,hx,rfl⟩,hk⟩ := h T (hs.image _) ht hu ε he
  exact ⟨x,hx,fun y hy hyx => hk _ ⟨y,hy,rfl⟩ (ins_mono v hyx)⟩

private theorem null_positive {φ : R.Space →ₗ[ℝ] ℝ} (h : DecreasingTest φ)
    (x : R.Space) (hx : 0 ≤ x) : φ x = 0 := by
  classical
  let y (s : Finset R.G.V) := x - ∑ v ∈ s, ins R v (x.co v)
  have he (s : Finset R.G.V) (v) : (y s).co v = if v ∈ s then 0 else x.co v := by
    unfold y
    rw [co_sub,co_sum]
    by_cases hv : v ∈ s
    · rw [if_pos hv,Finset.sum_eq_single v,co_ins,sub_self]
      · exact fun w _ hw => co_ins_ne _ _ _ (Ne.symm hw)
      exact fun ha => (ha hv).elim
    rw [if_neg hv,Finset.sum_eq_zero (fun w hw =>
      co_ins_ne _ _ _ (show v ≠ w from fun he => hv (he.symm ▸ hw))),sub_zero]
  have hp (s) : 0 ≤ y s := by
    apply le_iff.mpr
    intro v
    rw [he,co_zero]
    split
    · exact le_rfl
    exact le_iff.mp hx _
  have hm : Antitone y := by
    intro s t hst
    apply le_iff.mpr
    intro v
    by_cases hs : v ∈ s
    · rw [he,he,if_pos hs,if_pos (hst hs)]
    rw [he,he,if_neg hs]
    split
    · exact le_iff.mp hx v
    exact le_rfl
  have hg : IsGLB (range y) 0 := by
    constructor
    · rintro _ ⟨s,rfl⟩
      exact hp s
    intro z hz
    apply le_iff.mpr
    intro v
    have hu := le_iff.mp (hz (mem_range_self ({v} : Finset R.G.V))) v
    simpa only [he,Finset.mem_singleton,if_true,co_zero] using hu
  have hv (v) : φ (ins R v (x.co v)) = 0 :=
    X.test_zero (restricted_test h v) _ (le_iff.mp hx v)
  by_contra hn
  obtain ⟨s,hs⟩ := h.small y hm hg (abs_pos.mpr hn)
  simp only [y,map_sub,map_sum,hv,Finset.sum_const_zero,sub_zero] at hs
  exact (lt_irrefl _ hs)

theorem no_dual (φ : R.Space →ₗ[ℝ] ℝ) (h : DecreasingTest φ) : φ = 0 := by
  apply LinearMap.ext
  intro x
  rw [← posPart_sub_negPart x,map_sub,null_positive h _ (posPart_nonneg _),
    null_positive h _ (negPart_nonneg _),sub_zero]
  rfl

end Rows.Space

end BL.FX
