import Lean_Code.Dyadic.Space.Profile
import Lean_Code.Dyadic.Transfer
import Lean_Code.Dyadic.Reflexive.Defs

/-! # Vanishing coordinates and norm convergence on order intervals -/

open Filter Topology MeasureTheory Finset
open scoped BL Classical
noncomputable section
namespace BL.Q8.Spec

/-- Bounded sequences null in L¹ are null at each fixed coordinate. -/
def Regular (P : Spec) : Prop :=
  ∀ x : ℕ → P.Space, (∃ M, ∀ n, ‖x n‖ ≤ M) →
    Tendsto (fun n => ‖(x n).val‖) atTop (𝓝 0) → CoordNull P.profile x

namespace Space
variable {P : Spec}

def φ (P : Spec) : StrongDual ℝ P.Space := (BL.F8.integral μI).comp (toL1 P)

theorem φ_mono (P : Spec) : Monotone (φ P) :=
  fun _ _ h => F8.integral_mono μI h

theorem φ_pos (P : Spec) : 0 ≤ φ P := dual_mono_iff.mp (φ_mono P)

theorem φ_abs (x : P.Space) : φ P |x| = ‖x.val‖ :=
  F8.integral_abs _

theorem φ_eq (x : P.Space) (hx : 0 ≤ x) : φ P x = ‖x.val‖ := by
  simpa only [abs_of_nonneg hx] using φ_abs x

theorem coord_dominated (x : ℕ → P.Space) (y : P.Space)
    (hxy : ∀ i, |x i| ≤ |y|) (hx : CoordNull P.profile x) :
    Tendsto (fun i => ‖x i‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := P.profile.tail y (ε/3) (by positivity)
  have he := (hx.test (cells (range N))).eventually_lt_const
    (show (0:ℝ) < ε / 3 by positivity)
  filter_upwards [he] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (b := ε/3 + ε/3) (norm_le_of_test fun s => ?_) (by linarith)
  refine (test_split s (fun c => c.1 < N) _).trans (add_le_add ?_ ?_)
  · exact (test_subset (fun c h => mem_cells.mpr (mem_range.mpr (mem_filter.mp h).2))
      _).trans hi.le
  · have hs := hN (s.filter (fun c => ¬c.1 < N)) fun c h => le_of_not_gt (mem_filter.mp h).2
    exact (test_mono Finset.Subset.rfl fun c _ => by
      change |(x i).b c| ≤ |y.b c|
      rw [abs_of_nonneg (b_nn _ _), abs_of_nonneg (b_nn _ _)]
      exact b_mono (hxy i) _).trans hs

theorem dominated (hp : P.Regular) (x : ℕ → P.Space) (y : P.Space)
    (hxy : ∀ i, |x i| ≤ |y|) (hx : Tendsto (fun i => ‖(x i).val‖) atTop (𝓝 0)) :
    Tendsto (fun i => ‖x i‖) atTop (𝓝 0) :=
  coord_dominated x y hxy (hp x ⟨_, fun i => norm_le_norm_of_abs_le_abs (hxy i)⟩ hx)


theorem subsum (hp : P.Regular) : SubsumNull P.Space := by
  rintro x hx ⟨C,hC⟩
  have hb (i : ℕ) : ‖x i‖ ≤ C := by simpa using hC {i}
  have hs : Summable (fun i => ‖(x i).val‖) := by
    refine summable_of_sum_le (c := 2*C) (fun i => norm_nonneg _) fun s => ?_
    have he := φ_eq (∑ i ∈ s, x i) (sum_nonneg fun i _ => hx i)
    rw [map_sum] at he
    simp only [φ_eq _ (hx _)] at he
    exact he.le.trans ((val_le _).trans (mul_le_mul_of_nonneg_left (hC s) (by norm_num)))
  have ht := hp x ⟨C,hb⟩ hs.tendsto_atTop_zero
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  push Not at hn
  obtain ⟨ε,hε,h⟩ := hn
  obtain ⟨g,hg,hge⟩ := extraction_of_frequently_atTop h
  have hsemi : Semi (x ∘ g) := by
    refine ⟨ε,C,hε,fun i => ⟨?_,hb _⟩⟩
    simpa [Real.dist_eq] using hge i
  have hnull : CoordNull P.profile (x ∘ g) := fun c => (ht c).comp hg.tendsto_atTop
  obtain ⟨f,_,hf,_,_,hl⟩ := disjointSums _ _ hsemi hnull
  obtain ⟨n,hn⟩ := (hl.eventually (eventually_gt_atTop C)).exists
  have h' := hC ((range n).image (g ∘ f))
  rw [sum_image (hg.injective.comp hf.injective).injOn] at h'
  exact hn.not_ge h'

theorem val_injective (P : Spec) : Function.Injective (toL1 P) :=
  fun _ _ h => ext h

theorem val_ideal (P : Spec) : IsLatticeIdeal (toL1 P).range := by
  rintro x _ ⟨y,rfl⟩ h
  exact ⟨mk P x (P.mem_mono y.member h),rfl⟩

end Space
end BL.Q8.Spec

