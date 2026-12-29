import Lean_Code.CM.Model.Space

/-! # Adding a sequence of auxiliary coordinates with a prescribed uniform limit -/

open Filter Topology Set
noncomputable section
namespace BL.CM.Enlargement

variable {Ω Γ : Type}

def Uniform (a : Γ → ℝ) (u : ℕ × Γ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j, |u (n,j) - a j| ≤ ε

namespace Uniform
variable {a b : Γ → ℝ} {u v : ℕ × Γ → ℝ}

theorem const (a : Γ → ℝ) : Uniform a (fun p => a p.2) :=
  fun _ h => Eventually.of_forall fun _ _ => by simpa using h.le

theorem add (h : Uniform a u) (k : Uniform b v) :
    Uniform (fun j => a j + b j) (fun p => u p + v p) := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with n hn hm
  intro j
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (hn j) (hm j)).trans_eq (add_halves _))

theorem mul (c : ℝ) (h : Uniform a u) :
    Uniform (fun j => c * a j) (fun p => c * u p) := by
  intro ε hε
  filter_upwards [h (ε/(|c|+1)) (by positivity)] with n hn
  intro j
  rw [← mul_sub,abs_mul]
  have H := (le_div_iff₀ (show 0 < |c|+1 by positivity)).mp (hn j)
  nlinarith [abs_nonneg (u (n,j) - a j)]

theorem sup (h : Uniform a u) (k : Uniform b v) :
    Uniform (fun j => max (a j) (b j)) (fun p => max (u p) (v p)) := by
  intro ε hε
  filter_upwards [h ε hε,k ε hε] with n hn hm
  exact fun j => (abs_max_sub_max_le_max ..).trans (max_le (hn j) (hm j))

theorem inf (h : Uniform a u) (k : Uniform b v) :
    Uniform (fun j => min (a j) (b j)) (fun p => min (u p) (v p)) := by
  intro ε hε
  filter_upwards [h ε hε,k ε hε] with n hn hm
  exact fun j => (abs_min_sub_min_le_max ..).trans (max_le (hn j) (hm j))

theorem closed (h : ∀ δ : ℝ, 0 < δ → ∃ b v, Uniform b v ∧
    (∀ i, |a i - b i| ≤ δ) ∧ (∀ p, |u p - v p| ≤ δ)) : Uniform a u := by
  intro ε hε
  obtain ⟨b,v,hv,ha,hu⟩ := h (ε/3) (by positivity)
  filter_upwards [hv (ε/3) (by positivity)] with n hn
  intro j
  have H := abs_sub_le (u (n,j)) (v (n,j)) (a j)
  have H' := abs_sub_le (v (n,j)) (b j) (a j)
  rw [abs_sub_comm (b j)] at H'
  linarith [hu (n,j), hn j, ha j]

end Uniform

def nullSpec (Γ : Type) : Spec (ℕ × Γ) where
  ok := Uniform 0
  zero := Uniform.const 0
  add := by
    intro f g hf hg
    simpa only [Pi.zero_apply,zero_add] using! Uniform.add hf hg
  mul := by
    intro c f hf
    simpa only [Pi.zero_apply,mul_zero] using! Uniform.mul c hf
  sup := by
    intro f g hf hg
    simpa only [Pi.zero_apply,max_self] using! Uniform.sup hf hg
  inf := by
    intro f g hf hg
    simpa only [Pi.zero_apply,min_self] using! Uniform.inf hf hg
  closed := by
    intro f _ h
    apply Uniform.closed
    intro δ hδ
    obtain ⟨g,hg,hfg⟩ := h δ hδ
    exact ⟨0,g,hg,fun _ => by simpa using hδ.le,hfg⟩

abbrev D (Γ : Type) := El (nullSpec Γ)
abbrev Index (Ω Γ : Type) := (Ω ⊕ Γ) ⊕ (ℕ × Γ)

def enlarged (S : Spec (Ω ⊕ Γ)) : Spec (Index Ω Γ) where
  ok f := S.ok (fun i => f (.inl i)) ∧
    Uniform (fun j => f (.inl (.inr j))) (fun p => f (.inr p))
  zero := ⟨S.zero, Uniform.const 0⟩
  add := fun hf hg => ⟨S.add hf.1 hg.1, Uniform.add hf.2 hg.2⟩
  mul := fun c _ hf => ⟨S.mul c hf.1, Uniform.mul c hf.2⟩
  sup := fun hf hg => ⟨S.sup hf.1 hg.1, Uniform.sup hf.2 hg.2⟩
  inf := fun hf hg => ⟨S.inf hf.1 hg.1, Uniform.inf hf.2 hg.2⟩
  closed := by
    rintro f ⟨C,hC,hb⟩ h
    constructor
    · apply S.closed _ ⟨C,hC,fun i => hb (.inl i)⟩
      intro δ hδ
      obtain ⟨g,hg,hfg⟩ := h δ hδ
      exact ⟨_,hg.1,fun i => hfg (.inl i)⟩
    · apply Uniform.closed
      intro δ hδ
      obtain ⟨g,hg,hfg⟩ := h δ hδ
      exact ⟨_,_,hg.2,fun j => hfg (.inl (.inr j)),fun p => hfg (.inr p)⟩

abbrev Y (S : Spec (Ω ⊕ Γ)) := El (enlarged S)
variable (S : Spec (Ω ⊕ Γ))

def proj : Y S →L[ℝ] El S :=
  El.op S 1 zero_le_one (fun y i => El.val y (.inl i))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun y => (El.ok y).1)
    (fun y i => by rw [one_mul]; exact El.le _ _)

def fill (x : El S) : Index Ω Γ → ℝ :=
  Sum.elim (El.val x) (fun p => El.val x (.inr p.2))

def lift : El S →L[ℝ] Y S :=
  El.op (enlarged S) 1 zero_le_one (fill S)
    (fun _ _ i => by cases i <;> rfl) (fun _ _ i => by cases i <;> rfl)
    (fun x => ⟨El.ok x,Uniform.const (fun j => El.val x (.inr j))⟩)
    (fun x i => by rw [one_mul]; cases i <;> exact El.le _ _)

def aux : D Γ →L[ℝ] Y S :=
  El.op (enlarged S) 1 zero_le_one
    (fun d => Sum.elim 0 (El.val d))
    (by intro x y i; cases i <;> simp)
    (by intro c x i; cases i <;> simp)
    (fun d => ⟨S.zero,El.ok d⟩)
    (by
      intro x i
      rw [one_mul]
      cases i with
      | inl i => simp
      | inr i => exact El.le _ _)

variable {S}

@[simp] theorem proj_val (x : Y S) (i) : El.val (proj S x) i = El.val x (.inl i) := rfl
@[simp] theorem lift_left (x : El S) (i) : El.val (lift S x) (.inl i) = El.val x i := rfl
@[simp] theorem lift_right (x : El S) (p) :
    El.val (lift S x) (.inr p) = El.val x (.inr p.2) := rfl
@[simp] theorem aux_left (d : D Γ) (i) : El.val (aux S d) (.inl i) = 0 := rfl
@[simp] theorem aux_right (d : D Γ) (p) : El.val (aux S d) (.inr p) = El.val d p := rfl

@[simp] theorem proj_lift (x : El S) : proj S (lift S x) = x := El.ext fun _ => rfl
@[simp] theorem proj_aux (d : D Γ) : proj S (aux S d) = 0 := El.ext fun _ => rfl

theorem proj_bound (x : Y S) : ‖proj S x‖ ≤ ‖x‖ :=
  El.bound _ (norm_nonneg _) (fun i => El.le x (.inl i))

theorem lift_bound (x : El S) : ‖lift S x‖ ≤ ‖x‖ := by
  apply El.bound _ (norm_nonneg _)
  intro i
  cases i <;> simp only [lift_left,lift_right] <;> exact El.le x _

theorem aux_bound (d : D Γ) : ‖aux S d‖ ≤ ‖d‖ := by
  apply El.bound _ (norm_nonneg _)
  rintro (i|p)
  · simp
  exact El.le d p

/-- Subtracting the constant lift leaves a uniformly null auxiliary sequence. -/
theorem split (x : Y S) : ∃ d : D Γ, x = lift S (proj S x) + aux S d := by
  let f (p : ℕ × Γ) := El.val x (.inr p) - El.val x (.inl (.inr p.2))
  have hf : (nullSpec Γ).ok f := by
    intro ε hε
    filter_upwards [(El.ok x).2 ε hε] with n h
    intro j
    simpa [f] using h j
  have hb : Bounded f := by
    refine ⟨‖x‖ + ‖x‖,by positivity,fun p => ?_⟩
    exact (abs_sub ..).trans (add_le_add (El.le x _) (El.le x _))
  refine ⟨El.make (nullSpec Γ) f hf hb,?_⟩
  apply El.ext
  rintro (i|p)
  · simp
  simp [f]

end BL.CM.Enlargement
