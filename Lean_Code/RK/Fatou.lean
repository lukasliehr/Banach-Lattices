import Lean_Code.RK.Properties

/-! # The Fatou seminorm obstruction

A positive lifted table is the supremum of finite lifts of its shifted
entries. The shift contracts the norm of the table by a factor of four.
-/

open Filter Topology Set Finset
noncomputable section
namespace BL.RK

variable {C I : Type}

namespace Y

theorem pointwise_mask (x : Y C) (t : Vertex C) :
    Tendsto (fun s : Finset (Vertex C) => mask (s : Set (Vertex C)) x t) atTop (𝓝 (x t)) := by
  classical
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({t} : Finset (Vertex C))] with s hs
  exact (mask_of_mem (show t ∈ (s : Set (Vertex C)) from hs (mem_singleton_self _)) x).symm

theorem shift_lift (x : Y C) : shift (lift x) = lift (shift x) := by
  rw [lift_shift,eq_sub_iff_add_eq,add_comm]
  exact (lift_eq x).symm

end Y
open Y
namespace Family

variable (A : Family C I)

def partialLift (x : Y C) (s : Finset (Vertex C)) : A.X :=
  A.sample (shift x) s s.finite_toSet

theorem partial_mono {x : Y C} (h : 0 ≤ x) : Monotone (A.partialLift x) :=
  fun _ _ he => A.sample_mono (shift_pos h) _ _ he

theorem partial_pos {x : Y C} (h : 0 ≤ x) (s : Finset (Vertex C)) :
    0 ≤ A.partialLift x s := A.sample_pos (shift_pos h) _ _

theorem partial_lub {x : Y C} (h : 0 ≤ x) (hx : lift x ∈ A.space) :
    IsLUB (Set.range (A.partialLift x)) (⟨lift x,hx⟩ : A.X) := by
  constructor
  · rintro _ ⟨s,rfl⟩
    change lift (mask _ (shift x)) ≤ lift x
    exact (lift_mono (mask_le _ (shift_pos h))).trans
      ((lift_shift x).le.trans (sub_le_self _ h))
  · intro y hy
    refine (A.good y.property).of_shift_le (y := lift x) ?_
    rw [shift_lift,Y.le_def]
    intro t
    exact le_of_tendsto (lift_pointwise (pointwise_mask (shift x)) t)
      (Eventually.of_forall fun s => Y.le_def.mp
        (show (A.partialLift x s).val ≤ y.val from hy (mem_range_self s)) t)

def IsFatou (p : Seminorm ℝ A.X) :=
  ∀ (D : Set A.X) (x : A.X), D.Nonempty → DirectedOn (· ≤ ·) D →
    (∀ a ∈ D, 0 ≤ a) → IsLUB D x → IsLUB (p '' D) (p x)

theorem fatou_bound (p : Seminorm ℝ A.X) (hf : A.IsFatou p)
    {ε δ : ℝ} (hd : ∀ z : A.X, ‖z‖ < δ → p z ≤ ε) (n : ℕ)
    (x : Y C) (hp : 0 ≤ x) (hx : lift x ∈ A.space)
    (hb : 2 * ((1/4:ℝ)^n * ‖x‖) < δ) : p ⟨lift x,hx⟩ ≤ ε := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at hb
    exact hd _ ((lift_norm x).trans_lt hb)
  | succ n ih =>
    have hu := hf _ _ (Set.range_nonempty (A.partialLift x))
      (A.partial_mono hp).directed_le.directedOn_range
      (by rintro _ ⟨s,rfl⟩; exact A.partial_pos hp s) (A.partial_lub hp hx)
    apply hu.2
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    apply ih (mask (s : Set (Vertex C)) (shift x)) (mask_nonneg _ (shift_pos hp))
      (A.partialLift x s).property
    rw [pow_succ,mul_assoc ((1/4:ℝ)^n)] at hb
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((mask_norm _ _).trans (shift_norm x)) (by positivity)) (by norm_num)).trans_lt hb

theorem fatou_lift (p : Seminorm ℝ A.X) (hc : Continuous p) (hf : A.IsFatou p)
    (x : Y C) (hp : 0 ≤ x) (hx : lift x ∈ A.space) : p ⟨lift x,hx⟩ = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add ?_) (apply_nonneg p _)
  intro ε he
  rw [zero_add]
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε he
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_const ‖x‖).const_mul 2
  rw [zero_mul,mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hd)).exists
  apply A.fatou_bound p hf _ n x hp hx hn
  intro z hz
  have hh := hδ (x := z) (by simpa using hz)
  rw [map_zero,Real.dist_eq,sub_zero,abs_of_nonneg (apply_nonneg _ _)] at hh
  exact hh.le

theorem vanishes (p : Seminorm ℝ A.X) (hc : Continuous p)
    (hm : ∀ x y : A.X, |x| ≤ |y| → p x ≤ p y) (hf : A.IsFatou p) : p = 0 := by
  ext x
  have h := (A.good x.property).abs_delta
  have he := A.U_space (lift_mem_U h)
  rw [map_sub,lift_delta] at he
  have hx : lift |delta x.val| ∈ A.space := by
    simpa using A.space.sub_mem (A.space_abs x.property) he
  have hp := lift_pos (abs_nonneg (delta x.val))
  have hl : |x.val| ≤ lift |delta x.val| := by
    rw [abs_le']
    constructor
    · simpa using lift_mono (le_abs_self (delta x.val))
    · simpa using lift_mono (neg_le_abs (delta x.val))
  have hh := hm x ⟨lift |delta x.val|,hx⟩ (hl.trans (le_abs_self _))
  rw [A.fatou_lift p hc hf _ (abs_nonneg _) hx] at hh
  exact le_antisymm hh (apply_nonneg p _)

end Family
end BL.RK
