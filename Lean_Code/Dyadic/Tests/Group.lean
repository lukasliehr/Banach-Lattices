import Lean_Code.Dyadic.Weights.Pack
import Lean_Code.Dyadic.Tests.Defs

/-! # Concentration in one group suffices for the long-average test -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q3
open BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The window of levels may move with the sequence index. Only the
ordinary sums of squares must be controlled, not the norming rows. -/
theorem TestSeq.of_group (P : Profile X) (x : ℕ → X)
    (hb : ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) (hn : CoordNull P x)
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (C : ℝ) (hC : 0 < C)
    (hmain : ∀ᶠ i in atTop, ∀ s : Finset Cell, (∀ c ∈ s, group c.1 = g i) →
      ∑ c ∈ s, P.b (x i) c ^ 2 ≤ C)
    (hout : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ s : Finset Cell,
      (∀ c ∈ s, group c.1 ≠ g i) → ∑ c ∈ s, P.b (x i) c ^ 2 ≤ ε) :
    TestSeq P x := by
  refine ⟨hb,hn,2*C,by positivity,?_⟩
  intro k ε hε
  filter_upwards [hg.eventually (eventually_ge_atTop k),hmain,hout ε hε] with i hi h₁ h₂
  intro s
  let p (c : Cell) := group c.1 = g i
  let t := s.filter p
  let u := s.filter (fun c => ¬p c)
  have he : ∀ c ∈ t, group c.1 = g i := fun c h => (mem_filter.mp h).2
  have hc : k ≤ BL.Q8.count (g i) := hi.trans
    ((start_strict.id_le _).trans (le_max_right ..))
  refine ⟨_,W t (P.b (x i)),hc,W_average_group t (g i) he _ hC (h₁ t he),?_⟩
  have hsplit : W s (P.b (x i)) - W t (P.b (x i)) = W u (P.b (x i)) := by
    exact sub_eq_iff_eq_add'.mpr
      (sum_filter_add_sum_filter_not s p (fun c => P.b (x i) c ^ 2 • weight c)).symm
  rw [hsplit]
  exact (W_upper ..).trans (h₂ u (fun c h => (mem_filter.mp h).2))

end BL.Q3
end
