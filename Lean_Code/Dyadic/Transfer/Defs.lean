import Lean_Code.Dyadic.Quadratic

/-! # The common coordinate data for the dyadic norms -/

open Filter Topology Finset
noncomputable section
namespace BL.Q8

structure Profile (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  b : X → Cell → ℝ
  nonneg : ∀ x c, 0 ≤ b x c
  add : ∀ x y c, b (x+y) c ≤ b x c + b y c
  smul : ∀ (a : ℝ) x c, b (a • x) c = |a| * b x c
  norm : ∀ x, IsLUB (Set.range (fun s : Finset Cell => test s (b x))) ‖x‖
  tail : ∀ x ε, 0 < ε → ∃ N : ℕ, ∀ s : Finset Cell, (∀ i ∈ s, N ≤ i.1) → test s (b x) ≤ ε

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Semi (x : ℕ → X) : Prop :=
  ∃ a B : ℝ, 0 < a ∧ ∀ i, a ≤ ‖x i‖ ∧ ‖x i‖ ≤ B

def CoordNull (P : Profile X) (x : ℕ → X) : Prop :=
  ∀ c : Cell, Tendsto (fun i => P.b (x i) c) atTop (𝓝 0)

def SmallOutside (P : Profile X) (x : ℕ → X) (A : ℕ → Set Cell) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ s : Finset Cell, (∀ c ∈ s, c ∉ A i) → test s (P.b (x i)) ≤ ε

def Compare (x y : ℕ → X) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℕ) (c : ℕ → ℝ),
    ‖∑ i ∈ s, c i • x i‖ ≤ K * ‖∑ i ∈ s, c i • y i‖

structure Tracks (x : ℕ → X) (v : ℕ → Vec) : Prop where
  positive : Positive v
  blocks : Blocks v
  lower : Lower v
  upper : ∃ B, ∀ i, gauge (v i) ≤ B
  le : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
    ‖∑ i ∈ s, c i • x i‖ ^ 2 ≤ 4 * gauge (∑ i ∈ s, c i ^ 2 • v i)
  ge : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
    gauge (∑ i ∈ s, c i ^ 2 • v i) ≤ 4 * ‖∑ i ∈ s, c i • x i‖ ^ 2

end BL.Q8
end
