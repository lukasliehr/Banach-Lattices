import Lean_Code.Dyadic.Transfer.Defs
import Lean_Code.Dyadic.Test

/-! # Finite coordinate estimates for a profile -/

open Filter Topology Finset Classical
noncomputable section
namespace BL.Q8

theorem test_split (s : Finset Cell) (p : Cell → Prop) [DecidablePred p] (a : Cell → ℝ) :
    test s a ≤ test (s.filter p) a + test (s.filter (fun c => ¬p c)) a := by
  apply (sq_le_sq₀ (test_nonneg ..) (add_nonneg (test_nonneg ..) (test_nonneg ..))).mp
  have he : W s a = W (s.filter p) a + W (s.filter (fun c => ¬p c)) a :=
    (sum_filter_add_sum_filter_not s p (fun c => a c ^ 2 • weight c)).symm
  rw [test_sq,he]
  refine (gauge_add ..).trans ?_
  rw [← test_sq,← test_sq]
  nlinarith [test_nonneg (s.filter p) a,test_nonneg (s.filter (fun c => ¬p c)) a]

def removed (s : Finset Cell) (a : Cell → ℝ) (c : Cell) :=
  if c ∈ s then 0 else a c

theorem test_removed (s t : Finset Cell) (a : Cell → ℝ) :
    test t (removed s a) = test (t.filter (fun c => c ∉ s)) a := by
  rw [test,test,W,W,sum_filter]
  refine congrArg (fun z => Real.sqrt (gauge z)) (sum_congr rfl ?_)
  intro c _
  by_cases hc : c ∈ s <;> simp [removed,hc]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Profile

variable (P : Profile X)

theorem test_le (x : X) (s : Finset Cell) : test s (P.b x) ≤ ‖x‖ :=
  (P.norm x).1 (Set.mem_range_self s)

theorem norm_le {x : X} {r : ℝ} (h : ∀ s : Finset Cell, test s (P.b x) ≤ r) :
    ‖x‖ ≤ r := (P.norm x).2 (by rintro _ ⟨s,rfl⟩; exact h s)

@[simp] theorem zero (c : Cell) : P.b 0 c = 0 := by
  simpa using P.smul 0 0 c

@[simp] theorem neg (x : X) (c : Cell) : P.b (-x) c = P.b x c := by
  simpa using P.smul (-1) x c

theorem bound_sum {ι : Type*} (x : ι → X) (s : Finset ι) (c : Cell) :
    P.b (∑ i ∈ s, x i) c ≤ ∑ i ∈ s, P.b (x i) c :=
  Finset.le_sum_of_subadditive (fun z => P.b z c) (P.zero c).le
    (fun z w => P.add z w c) s x

theorem abs_sub (x y : X) (c : Cell) :
    |P.b x c - P.b y c| ≤ P.b (x-y) c := by
  have hx := P.add (x-y) y c
  have hy := P.add (-(x-y)) x c
  rw [sub_add_cancel] at hx
  rw [P.neg, neg_sub, sub_add_cancel] at hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem test_sub (x y : X) (s : Finset Cell) :
    test s (P.b x - P.b y) ≤ ‖x-y‖ := by
  refine le_trans (test_mono Subset.rfl ?_) (P.test_le (x-y) s)
  exact fun c _ => (P.abs_sub x y c).trans (le_abs_self _)

theorem W_lip (x y : X) (s : Finset Cell) :
    gauge (W s (P.b x) - W s (P.b y)) ≤ (‖x‖ + ‖y‖) * ‖x-y‖ := by
  exact (BL.Q8.W_lip s _ _).trans (mul_le_mul
    (add_le_add (P.test_le x s) (P.test_le y s)) (P.test_sub x y s)
    (test_nonneg _ _) (by positivity))

theorem window (x : X) (m : ℕ) (s : Finset Cell)
    (hs : ∀ c ∈ s, m ≤ c.1 ∧ c.1 < 2*m) :
    ∑ c ∈ s, P.b x c ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
  refine (BL.Q8.window m s hs _).trans ?_
  rw [← test_sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (test_nonneg _ _) (P.test_le _ _) 2)
    (by norm_num)

end Profile


theorem CoordNull.test {P : Profile X} {x : ℕ → X} (h : CoordNull P x) (s : Finset Cell) :
    Tendsto (fun n => test s (P.b (x n))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => P.b (x n)) atTop (𝓝 0) := tendsto_pi_nhds.mpr h
  have hu := ((continuous_test s).tendsto 0).comp ht
  rw [test_zero] at hu
  exact hu

/-- All finite subsets disjoint from the retained cells have small norm. -/
def Omitted (P : Profile X) (x : X) (s : Finset Cell) (ε : ℝ) : Prop :=
  ∀ t : Finset Cell, (∀ c ∈ t, c ∉ s) → test t (P.b x) ≤ ε

theorem Omitted.norm_le {P : Profile X} {x : X} {s : Finset Cell} {ε : ℝ}
    (h : Omitted P x s ε) : ‖x‖ ≤ test s (P.b x) + ε := by
  apply P.norm_le
  intro t
  refine (test_split t (fun c => c ∈ s) (P.b x)).trans (add_le_add ?_ ?_)
  · exact test_subset (fun c hc => (mem_filter.mp hc).2) _
  · exact h _ (fun c hc => (mem_filter.mp hc).2)

theorem Omitted.removed_le {P : Profile X} {x : X} {s : Finset Cell} {ε : ℝ}
    (h : Omitted P x s ε) (t : Finset Cell) :
    test t (removed s (P.b x)) ≤ ε := by
  rw [test_removed]
  exact h _ (fun c hc => (mem_filter.mp hc).2)

end BL.Q8
end
