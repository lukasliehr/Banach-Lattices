import Lean_Code.CM.Base.Weights
import Lean_Code.CM.Basic
import Lean_Code.Core.Band.Defs

/-! The two base endpoints and the weighted scalar inclusion. -/
open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base

def space : Spec (Ω ⊕ Aux) :=
  traceSpec (J := Sel × Orbit) (fun j n => .inl (n,j.1 n)) (fun j u => .inr (j.1,j.2,u))
    (fun j => point j.2) (fun j => wt (rowOf j.1) j.2) (fun _ => wt_nn _ _) (fun _ => wt_le _ _)

abbrev X := B Ω
abbrev Y := El space

def sc (x : Y) (n l : ℕ) := El.val x (.inl (n,l))
def ax (x : Y) (h : Sel) (q : Orbit) (u : Pt) := El.val x (.inr (h,q,u))

def pair (a : ℕ → ℕ → ℝ) (z : Sel → Orbit → Pt → ℝ) : Ω ⊕ Aux → ℝ
  | .inl (n,l) => a n l
  | .inr (h,q,u) => z h q u

theorem trace (x : Y) (h : Sel) (q) :
    Trace (point q) (fun n => wt (rowOf h) q * sc x n (h n)) (ax x h q) :=
  El.ok x (h,q)

theorem ext {x y : Y} (h : ∀ n l, sc x n l = sc y n l)
    (k : ∀ g q t, ax x g q t = ax y g q t) : x = y := by
  apply El.ext
  rintro (⟨n,l⟩|⟨g,q,t⟩)
  · exact h _ _
  · exact k _ _ _

theorem bounds (x : Y) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n l, |sc x n l| ≤ C)
    (k : ∀ g q u, |ax x g q u| ≤ C) : ‖x‖ ≤ C := by
  apply El.bound x hC
  rintro (⟨n,l⟩|⟨g,q,t⟩)
  · exact h _ _
  · exact k _ _ _

theorem sc_le (x : Y) (n l) : |sc x n l| ≤ ‖x‖ := El.le _ _
theorem ax_le (x : Y) (h q t) : |ax x h q t| ≤ ‖x‖ := El.le _ _

@[simp] theorem sc_add (x y : Y) (n l) : sc (x+y) n l = sc x n l + sc y n l := rfl
@[simp] theorem sc_sub (x y : Y) (n l) : sc (x-y) n l = sc x n l - sc y n l := rfl
@[simp] theorem ax_add (x y : Y) (h q t) : ax (x+y) h q t = ax x h q t + ax y h q t := rfl
@[simp] theorem ax_sub (x y : Y) (h q t) : ax (x-y) h q t = ax x h q t - ax y h q t := rfl

theorem ok_scalar {a : ℕ → ℕ → ℝ} (h : ∀ g : Sel, Tendsto (fun n => a n (g n)) atTop (𝓝 0)) :
    space.ok (pair a 0) := by
  rintro ⟨g,q⟩
  apply Trace.null
  simpa only [pair,mul_zero] using (h g).const_mul (wt (rowOf g) q)

def inc : X →L[ℝ] Y :=
  El.op space 1 zero_le_one (fun x => pair (fun n l => El.val x (n,l) / weight n) 0)
    (by rintro x y (⟨n,l⟩|⟨g,q,t⟩) <;> simp [pair, add_div])
    (by rintro c x (⟨n,l⟩|⟨g,q,t⟩) <;> simp [pair, mul_div_assoc])
    (fun x => ok_scalar (fun g => decay (C := ‖x‖) fun n => by
      rw [abs_div,abs_of_pos (weight_pos _)]
      exact div_le_div_of_nonneg_right (El.le _ _) (weight_pos _).le))
    (by
      rintro x (⟨n,l⟩|⟨g,q,t⟩)
      · rw [pair,abs_div,abs_of_pos (weight_pos _),one_mul]
        exact (div_le_self (abs_nonneg _) (weight_one _)).trans (El.le _ _)
      · simp [pair])

@[simp] theorem inc_sc (x : X) (n l) : sc (inc x) n l = El.val x (n,l) / weight n := rfl
@[simp] theorem inc_ax (x : X) (h q t) : ax (inc x) h q t = 0 := rfl

theorem inc_scaled (x : X) (n l) : weight n * |sc (inc x) n l| ≤ ‖x‖ := by
  rw [inc_sc,abs_div,abs_of_pos (weight_pos _),mul_div_cancel₀ _ (weight_pos n).ne']
  exact El.le _ _

theorem injective : Function.Injective inc := by
  intro x y he
  refine El.ext ?_
  rintro ⟨n,l⟩
  have hh := congrArg (fun z => sc z n l) he
  simp only [inc_sc] at hh
  exact (div_left_inj' (weight_pos n).ne').mp hh

theorem contractive : ‖inc‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply bounds _ (norm_nonneg _)
  · intro n l
    rw [inc_sc,abs_div,abs_of_pos (weight_pos _)]
    exact (div_le_self (abs_nonneg _) (weight_one _)).trans (El.le _ _)
  · simp

theorem inc_abs (x : X) : inc |x| = |inc x| := by
  apply ext
  · intro n l
    change _ = |sc (inc x) n l|
    rw [inc_sc,inc_sc,El.modulus,abs_div,abs_of_pos (weight_pos _)]
  · intro h q u
    change _ = |ax (inc x) h q u|
    simp

def Scalar (x : Y) := ∀ h q u, ax x h q u = 0

def source (f : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n l, weight n * |f n l| ≤ C) : X :=
  El.make _ (fun i => weight i.1 * f i.1 i.2) trivial
    ⟨C,hC,fun i => by rw [abs_mul,abs_of_pos (weight_pos _)]; exact h _ _⟩

@[simp] theorem inc_source (f : ℕ → ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n l, weight n * |f n l| ≤ C) (n l) :
    sc (inc (source f hc h)) n l = f n l := by
  rw [inc_sc]
  exact mul_div_cancel_left₀ _ (weight_pos n).ne'

theorem source_bound (f : ℕ → ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n l, weight n * |f n l| ≤ C) : ‖source f hc h‖ ≤ C := by
  apply El.bound _ hc
  rintro ⟨n,l⟩
  change |weight n * _| ≤ C
  rw [abs_mul,abs_of_pos (weight_pos _)]
  exact h _ _

theorem in_range {x : Y} (hs : Scalar x) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n l, weight n * |sc x n l| ≤ C) : x ∈ range inc :=
  ⟨source _ hc h,ext (fun n l => inc_source _ hc h n l)
    (fun h q u => (hs h q u).symm)⟩

theorem ideal : BL.IsLatticeIdeal inc.range := by
  rintro x _ ⟨y,rfl⟩ h
  apply in_range _ (norm_nonneg y)
  · intro n l
    exact (mul_le_mul_of_nonneg_left (show |sc x n l| ≤ |sc (inc y) n l| from
      h (.inl (n,l))) (weight_pos _).le).trans (inc_scaled y n l)
  · intro g q t
    have hh : |ax x g q t| ≤ |ax (inc y) g q t| := h (.inr (g,q,t))
    simpa using hh

theorem all_pos : ∃ x : X, ∀ i, 0 < El.val (inc x) (.inl i) := by
  let x : X := El.make _ (fun _ => 1) trivial ⟨1,zero_le_one,by simp⟩
  refine ⟨x,?_⟩
  rintro ⟨n,l⟩
  exact div_pos zero_lt_one (weight_pos n)

end BL.CM.Base
