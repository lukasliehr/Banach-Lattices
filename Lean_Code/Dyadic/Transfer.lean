import Lean_Code.Dyadic.Transfer.Compare

/-! # Subsequence estimates for the dyadic norms -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Tracks.upper_two {x : ℕ → X} {v : ℕ → Vec} (h : Tracks x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ‖∑ i ∈ s, c i • x i‖ ≤ C * Real.sqrt (∑ i ∈ s, c i ^ 2) := by
  obtain ⟨B,hB⟩ := h.upper
  have hb : 0 ≤ B := (gauge_nonneg _).trans (hB 0)
  refine ⟨Real.sqrt (4*(B+1)), by positivity, ?_⟩
  intro s c
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_assoc]
  refine (h.le s c).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (gauge_sum ..).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [gauge_smul,abs_of_nonneg (sq_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB i).trans (by linarith)) (sq_nonneg _)

theorem Tracks.grow {x : ℕ → X} {v : ℕ → Vec} (h : Tracks x v) :
    Tendsto (fun n => ‖∑ i ∈ range n, x i‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  have ht := blocks_grow h.blocks h.positive h.lower
  filter_upwards [ht.eventually (eventually_ge_atTop (4*C^2))] with n hn
  have he := h.ge (range n) (fun _ => 1)
  simp only [one_pow,one_smul] at he
  change 4*C^2 ≤ gauge (∑ i ∈ range n, v i) at hn
  change C ≤ ‖∑ i ∈ range n, x i‖
  nlinarith [norm_nonneg (∑ i ∈ range n, x i)]

/-- In particular, for a disjoint sequence only coordinatewise convergence
to zero and the two norm bounds have to be checked. -/
theorem disjointSums (P : Profile X) (x : ℕ → X) (hx : Semi x) (hn : CoordNull P x) :
    ∃ (g : ℕ → ℕ) (C : ℝ), StrictMono g ∧ 0 < C ∧
      (∀ (s : Finset ℕ) (c : ℕ → ℝ),
        ‖∑ i ∈ s, c i • x (g i)‖ ≤ C * Real.sqrt (∑ i ∈ s, c i ^ 2)) ∧
      Tendsto (fun n => ‖∑ i ∈ range n, x (g i)‖) atTop atTop := by
  obtain ⟨g,hg,v,hv⟩ := transfer P x hx hn
  obtain ⟨C,hC,hc⟩ := hv.upper_two
  exact ⟨g,C,hg,hC,hc,hv.grow⟩

end BL.Q8
end
