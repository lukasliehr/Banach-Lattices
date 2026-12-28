import Lean_Code.Free.Upgrade.Majorant

/-!
# Rational lattice terms

A term has finite support, admits a lattice Lipschitz bound in each variable,
and can be evaluated after arbitrary substitutions of terms for variables.
-/

namespace BL.F1.Upgrade

open Set
noncomputable section

inductive Term where
  | zero
  | var (i : ℕ)
  | add (p q : Term)
  | scale (a : ℚ) (p : Term)
  | modulus (p : Term)
  deriving Countable, Inhabited

namespace Term

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]

def eval (x : ℕ → X) : Term → X
  | zero => 0
  | var i => x i
  | add p q => eval x p + eval x q
  | scale a p => (a : ℝ) • eval x p
  | modulus p => |eval x p|

def bind (σ : ℕ → Term) : Term → Term
  | zero => zero
  | var i => σ i
  | add p q => add (bind σ p) (bind σ q)
  | scale a p => scale a (bind σ p)
  | modulus p => modulus (bind σ p)

theorem eval_bind (p : Term) (σ : ℕ → Term) (x : ℕ → X) :
    (p.bind σ).eval x = p.eval (fun i => (σ i).eval x) := by
  induction p <;> simp_all only [bind, eval]

def erase (p : Term) (i : ℕ) := p.bind (fun j => if j = i then zero else var j)

theorem eval_erase (p : Term) (i : ℕ) (x : ℕ → X) :
    (p.erase i).eval x = p.eval (Function.update x i 0) := by
  rw [erase, eval_bind]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h, eval]
  · simp [h, eval, Function.update_of_ne]

def diff (p : Term) (i : ℕ) := add p (scale (-1) (p.erase i))

theorem eval_diff (p : Term) (i : ℕ) (x : ℕ → X) :
    (p.diff i).eval x = p.eval x - p.eval (Function.update x i 0) := by
  simp [diff, eval, eval_erase, sub_eq_add_neg]

/-- Variables outside the specified finite set cannot affect this value. -/
def Uses (p : Term) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    (s : Finset ℕ) : Prop :=
  ∀ (x y : ℕ → X), (∀ i ∈ s, x i = y i) → p.eval x = p.eval y

/-- Setting any one of the indicated variables to zero gives zero. -/
def Vanishes (p : Term) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    (s : Finset ℕ) : Prop :=
  ∀ (x : ℕ → X), ∀ i ∈ s, x i = 0 → p.eval x = 0

theorem finite_support (p : Term) : ∃ s, p.Uses X s := by
  induction p with
  | zero => exact ⟨∅, fun _ _ _ => rfl⟩
  | var i => exact ⟨{i}, fun _ _ h => h i (by simp)⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    refine ⟨s ∪ t, fun x y h => ?_⟩
    rw [eval, eval, hs x y (fun i hi => h i (Finset.mem_union_left _ hi)),
      ht x y (fun i hi => h i (Finset.mem_union_right _ hi))]
  | scale a p hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨s, fun x y h => by rw [eval, eval, hs x y h]⟩
  | modulus p hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨s, fun x y h => by rw [eval, eval, hs x y h]⟩

/-- A common order Lipschitz constant for changes in a single variable. -/
theorem coordinate_bound [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (p : Term) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (x y : ℕ → X), (∀ j, j ≠ i → x j = y j) →
      |p.eval x - p.eval y| ≤ C • |x i - y i| := by
  induction p with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ => by simp [eval]⟩
  | var j =>
    refine ⟨1, zero_le_one, ?_⟩
    intro i x y h
    by_cases hj : j = i
    · simp [eval, hj]
    · simp [eval, h j hj, abs_nonneg]
  | add p q hp hq =>
    obtain ⟨A, hA, hp⟩ := hp
    obtain ⟨B, hB, hq⟩ := hq
    refine ⟨A + B, add_nonneg hA hB, ?_⟩
    intro i x y h
    rw [eval, eval, add_sub_add_comm, add_smul]
    exact (abs_add_le _ _).trans (add_le_add (hp _ _ _ h) (hq _ _ _ h))
  | scale a p hp =>
    obtain ⟨C, hC, hp⟩ := hp
    refine ⟨|(a : ℝ)| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
    intro i x y h
    rw [eval, eval, ← smul_sub, ← smul_smul]
    exact (abs_smul_le _ _).trans (smul_le_smul_of_nonneg_left (hp _ _ _ h) (abs_nonneg _))
  | modulus p hp =>
    obtain ⟨C, hC, hp⟩ := hp
    refine ⟨C, hC, ?_⟩
    intro i x y h
    rw [eval, eval]
    exact (abs_abs_sub_abs_le _ _).trans (hp _ _ _ h)

def values (H : Set X) : Set X :=
  {z | ∃ (p : Term) (x : ℕ → X), (∀ i, x i ∈ H) ∧ p.eval x = z}

theorem mem_values {H : Set X} {x : X} (hx : x ∈ H) : x ∈ values H :=
  ⟨var 0, fun _ => x, fun _ => hx, rfl⟩

/-- In a sum, separate the variables of the two terms by parity. -/
theorem add_mem_values {H : Set X} {a b : X} (ha : a ∈ values H) (hb : b ∈ values H) :
    a + b ∈ values H := by
  obtain ⟨p, x, hx, rfl⟩ := ha
  obtain ⟨q, y, hy, rfl⟩ := hb
  let z (n : ℕ) := if n % 2 = 0 then x (n / 2) else y (n / 2)
  let σ (i : ℕ) := var (2 * i)
  let τ (i : ℕ) := var (2 * i + 1)
  have he : (fun i => (σ i).eval z) = x := by
    funext i
    change z (2 * i) = x i
    unfold z
    rw [if_pos (by omega), show 2 * i / 2 = i by omega]
  have ho : (fun i => (τ i).eval z) = y := by
    funext i
    change z (2 * i + 1) = y i
    unfold z
    rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  refine ⟨add (p.bind σ) (q.bind τ), z, ?_, ?_⟩
  · intro n
    unfold z
    split
    · exact hx _
    · exact hy _
  · rw [eval, eval_bind, eval_bind, he, ho]

/-- Real scalars enter by density after forming the rational terms. -/
def closedSpan (H : Set X) (h0 : 0 ∈ H) : Submodule ℝ X where
  carrier := closure (values H)
  zero_mem' := subset_closure (mem_values h0)
  add_mem' ha hb := map_mem_closure₂ continuous_add ha hb
    (fun _ hx _ hy => add_mem_values hx hy)
  smul_mem' a _ hx := by
    refine map_mem_closure₂ (f := fun (t : ℝ) (x : X) => t • x)
      continuous_smul (Rat.denseRange_cast a) hx ?_
    rintro _ ⟨q, rfl⟩ _ ⟨p, x, h, rfl⟩
    exact ⟨scale q p, x, h, rfl⟩

theorem modulus_closed [IsOrderedAddMonoid X] [HasSolidNorm X] {H : Set X} {x : X}
    (hx : x ∈ closure (values H)) : |x| ∈ closure (values H) := by
  refine map_mem_closure (f := fun x : X => |x|) (continuous_id.sup continuous_id.neg) hx ?_
  rintro _ ⟨p, y, h, rfl⟩
  exact ⟨modulus p, y, h, rfl⟩

end Term
end
end BL.F1.Upgrade
