import Lean_Code.Approximation.Weighted.Norm
import Lean_Code.Approximation.Growth.Estimates
import Lean_Code.Approximation.Product.Defs

/-!
# Scalar upper bounds for the future coordinates

The scalar majorant of the weighted diagonal belongs to the defining
ℓp space. Its tail after a finite level therefore tends to zero.
-/

open Filter Topology MeasureTheory Finset Classical
open scoped ENNReal
noncomputable section

namespace BL.A1
namespace Aggregate

abbrev Seq (D : Weighted μ RectIndex) := ↥(lp (fun _ : Option RectIndex => ℝ) D.exponent)

def atLevel (n : ℕ) (j : Rect n) : Option RectIndex := some ⟨n,j⟩

theorem atLevel_injective (n : ℕ) : Function.Injective (atLevel n) := by
  intro i j h
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

def firstLevels (n : ℕ) : Finset (Option RectIndex) :=
  insert none ((range (n+1)).biUnion fun m => univ.image (atLevel m))

theorem mem_firstLevels (n m : ℕ) (j : Rect m) :
    some (⟨m,j⟩ : RectIndex) ∈ firstLevels n ↔ m ≤ n := by
  rw [firstLevels, mem_insert, mem_biUnion]
  constructor
  · rintro (h | ⟨k,hk,h⟩)
    · contradiction
    · obtain ⟨i,_,he⟩ := mem_image.mp h
      have hkm : k = m := (Sigma.mk.inj (Option.some.inj he)).1
      exact hkm ▸ Nat.le_of_lt_succ (mem_range.mp hk)
  · intro hm
    exact Or.inr ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),mem_image_of_mem _ (mem_univ j)⟩

theorem firstLevels_atTop : Tendsto firstLevels atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  change ∀ᶠ n in atTop, ∀ i ∈ s, i ∈ firstLevels n
  apply (eventually_all_finset s).mpr
  rintro (_|⟨m,j⟩) _
  · exact Eventually.of_forall fun _ => mem_insert_self _ _
  · filter_upwards [eventually_ge_atTop m] with n hn
    exact (mem_firstLevels _ _ _).mpr hn

variable (D : Weighted μ RectIndex)

/-- A finite truncation of a scalar sequence. -/
def truncate (s : Finset (Option RectIndex)) (a : Option RectIndex → ℝ) : Seq D :=
  ∑ i ∈ s, lp.single D.exponent i (a i)

theorem truncate_apply (s : Finset (Option RectIndex)) (a : Option RectIndex → ℝ)
    (i : Option RectIndex) : truncate D s a i = if i ∈ s then a i else 0 := by
  simp only [truncate, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Finset.sum_pi_single]

def future (n : ℕ) : Seq D := D.majorant - truncate D (firstLevels n) D.majorant

theorem future_none (n : ℕ) : future D n none = 0 := by
  change D.majorant none - truncate D (firstLevels n) D.majorant none = 0
  rw [truncate_apply, if_pos (show none ∈ firstLevels n from mem_insert_self _ _), sub_self]

theorem future_some (n m : ℕ) (j : Rect m) :
    future D n (some ⟨m,j⟩) =
      if m ≤ n then 0 else D.w ⟨m,j⟩ * Real.sqrt (μ.real (D.B ⟨m,j⟩)) := by
  change D.majorant (some ⟨m,j⟩) - truncate D (firstLevels n) D.majorant (some ⟨m,j⟩) = _
  simp only [truncate_apply, mem_firstLevels]
  split
  · rw [sub_self]
  · rw [sub_zero]
    rfl

theorem future_tendsto : Tendsto (future D) atTop (𝓝 0) := by
  have ht := lp.hasSum_single (ENNReal.toReal_pos_iff.mp D.exponent_pos).2.ne D.majorant
  have ht' : Tendsto (fun s => truncate D s D.majorant) atTop (𝓝 D.majorant) := ht
  have h := (tendsto_const_nhds (x := D.majorant)).sub (ht'.comp firstLevels_atTop)
  rw [sub_self] at h
  exact h

/-- Total contribution of the current level per unit input norm. -/
def cost (n : ℕ) : ℝ :=
  Real.sqrt (d (n+1)) * (2 * (d (n+1) : ℝ)) ^ (1 / D.p) * (64 / (d (n+1) : ℝ))

theorem cost_nonneg (n : ℕ) : 0 ≤ cost D n := by unfold cost; positivity

end Aggregate

open BL.A1.Aggregate

/-- A common normalization for the finite-rank operators. -/
def scale (D : Weighted μ RectIndex) (n : ℕ) : ℝ := 1 + cost D n + ‖future D n‖

theorem one_le_scale (D : Weighted μ RectIndex) (n : ℕ) : 1 ≤ scale D n :=
  le_trans (le_add_of_nonneg_right (cost_nonneg D n)) (le_add_of_nonneg_right (norm_nonneg _))

theorem scale_tendsto (D : Weighted μ RectIndex) : Tendsto (scale D) atTop (𝓝 1) := by
  have ht : Tendsto (cost D) atTop (𝓝 0) := error_tendsto D.p D.hp
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add ht).add (future_tendsto D).norm
  rw [norm_zero, add_zero, add_zero] at h
  exact h

end BL.A1
end
