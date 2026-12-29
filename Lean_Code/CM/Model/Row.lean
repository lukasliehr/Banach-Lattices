import Lean_Code.CM.Model.Extension

/-! Row spaces. The distinguished entries are stored after division by m+1.
Thus parameter m=0 is the unweighted space. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM
open El

def traceSpec {I J : Type} (src : J → ℕ → I) (dst : J → Pt → I)
    (q : J → Free) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (ha' : ∀ j, a j ≤ 1) : Spec I where
  ok x := ∀ j, Trace (q j) (fun n => a j * x (src j n)) (fun t => x (dst j t))
  zero j := (Trace.zero _).congr (by simp) (by simp)
  add := by
    intro x y hx hy j
    exact ((hx j).add (hy j)).congr (fun _ => mul_add ..) (fun _ => rfl)
  mul := by
    intro c x hx j
    exact ((hx j).scale c).congr (fun _ => mul_left_comm ..) (fun _ => rfl)
  sup := by
    intro x y hx hy j
    exact ((hx j).sup (hy j)).congr (fun _ => mul_max_of_nonneg _ _ (ha j)) (fun _ => rfl)
  inf := by
    intro x y hx hy j
    exact ((hx j).inf (hy j)).congr (fun _ => mul_min_of_nonneg _ _ (ha j)) (fun _ => rfl)
  closed := by
    intro x hb hc j
    apply Trace.closed
    · obtain ⟨C,hC,hb⟩ := hb
      refine ⟨C,hC,fun i => ?_⟩
      rw [abs_mul,abs_of_nonneg (ha j)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha' j)).trans (hb _)
    · intro ε hε
      obtain ⟨g,hg,h⟩ := hc ε hε
      refine ⟨_,_,hg j,fun i => ?_,fun u => h _⟩
      rw [← mul_sub,abs_mul,abs_of_nonneg (ha j)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha' j)).trans (h _)

def wt (m : ℕ) : Orbit → ℝ
  | none => ((m : ℝ) + 1)⁻¹
  | some _ => 1

@[simp] theorem wt_none (m : ℕ) : wt m none = ((m : ℝ)+1)⁻¹ := rfl
@[simp] theorem wt_some (m : ℕ) (a : Off) : wt m (some a) = 1 := rfl
@[simp] theorem wt_zero (q : Orbit) : wt 0 q = 1 := by cases q <;> simp
theorem wt_pos (m : ℕ) (q : Orbit) : 0 < wt m q := by
  cases q <;> simp only [wt_none,wt_some] <;> positivity
theorem wt_nn (m : ℕ) (q : Orbit) : 0 ≤ wt m q := (wt_pos m q).le
theorem wt_le (m : ℕ) (q : Orbit) : wt m q ≤ 1 := by
  cases q
  · rw [wt_none, inv_le_one₀ (by positivity)]
    simp
  · exact le_rfl

theorem wt_inv_le (m : ℕ) (q : Orbit) : (wt m q)⁻¹ ≤ (m : ℝ)+1 := by cases q <;> simp

abbrev RowIdx := ℕ ⊕ Orbit × Pt

def rowSpec (m : ℕ) : Spec RowIdx :=
  traceSpec (fun _ n => .inl n) (fun q t => .inr (q,t)) point (wt m) (wt_nn m) (wt_le m)

abbrev Row (m : ℕ) := El (rowSpec m)

namespace Row

variable {m : ℕ}

def fst (x : Row m) (i : ℕ) : ℝ := val x (.inl i)
def aux (x : Row m) (q : Orbit) (u : Pt) : ℝ := val x (.inr (q,u))

theorem fst_le (x : Row m) (i : ℕ) : |fst x i| ≤ ‖x‖ := El.le x _
theorem aux_le (x : Row m) (q : Orbit) (u : Pt) : |aux x q u| ≤ ‖x‖ := El.le x _

theorem fst_bdd (x : Row m) : Bounded (fst x) := ⟨_,norm_nonneg _,fst_le x⟩

theorem trace (x : Row m) (q : Orbit) :
    Trace (point q) (fun n => wt m q * fst x n) (aux x q) := El.ok x q

theorem trace_one (x : Row 0) (q : Orbit) :
    Trace (point q) (fst x) (aux x q) := by simpa only [wt_zero, one_mul] using trace x q

theorem order_bound (x : Row m) {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, |fst x n| ≤ C)
    (k : ∀ q t, |aux x q t| ≤ C) : ‖x‖ ≤ C :=
  El.bound x hC (by rintro (n|⟨q,t⟩); exact h n; exact k q t)

theorem eq {x y : Row m} (h : ∀ n, fst x n = fst y n)
    (k : ∀ q t, aux x q t = aux y q t) : x = y :=
  El.ext (by rintro (n|⟨q,t⟩); exact h n; exact k q t)

def pair (f : ℕ → ℝ) (z : Orbit → Pt → ℝ) : RowIdx → ℝ
  | .inl i => f i
  | .inr (q,t) => z q t

def make (m : ℕ) (f : ℕ → ℝ) (z : Orbit → Pt → ℝ)
    (h : ∀ q, Trace (point q) (fun n => wt m q * f n) (z q))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, |f n| ≤ C) (hz : ∀ q t, |z q t| ≤ C) : Row m :=
  El.make _ (pair f z) h ⟨C,hC,by rintro (n|⟨q,t⟩); exact hf n; exact hz q t⟩

def J (m : ℕ) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) : Row m :=
  make m b (fun _ _ => 0)
    (fun q => Trace.null _ (by simpa only [mul_zero] using hb.const_mul (wt m q)))
    (C := max 0 (sSup (range fun i => |b i|))) (le_max_left ..)
    (fun i => le_max_of_le_right (le_csSup
      (by simpa only [Real.norm_eq_abs] using hb.norm.isBoundedUnder_le.bddAbove_range)
      (mem_range_self i))) (by intro _ _; simp)

@[simp] theorem fst_J (m b hb i) : fst (J m b hb) i = b i := rfl
@[simp] theorem aux_J (m b hb q t) : aux (J m b hb) q t = 0 := rfl
@[simp] theorem fst_add (x y : Row m) (i) : fst (x+y) i = fst x i + fst y i := rfl
@[simp] theorem aux_add (x y : Row m) (q t) : aux (x+y) q t = aux x q t + aux y q t := rfl
@[simp] theorem fst_sub (x y : Row m) (i) : fst (x-y) i = fst x i - fst y i := rfl
@[simp] theorem aux_sub (x y : Row m) (q t) : aux (x-y) q t = aux x q t - aux y q t := rfl
@[simp] theorem fst_smul (x : Row m) (i) (r : ℝ) : fst (r • x) i = r * fst x i := rfl
@[simp] theorem aux_smul (x : Row m) (q t) (r : ℝ) : aux (r • x) q t = r * aux x q t := rfl
@[simp] theorem fst_sum {A : Type} (s : Finset A) (f : A → Row m) (i : ℕ) :
    fst (∑ a ∈ s, f a) i = ∑ a ∈ s, fst (f a) i := El.sum s f _
@[simp] theorem aux_sum {A : Type} (s : Finset A) (f : A → Row m) (q t) :
    aux (∑ a ∈ s, f a) q t = ∑ a ∈ s, aux (f a) q t := El.sum s f _

def Single (i n : ℕ) : ℝ := if n = i then 1 else 0
theorem null_single (i : ℕ) : Tendsto (Single i) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun _ h => (if_neg h.ne').symm)

def basis (m i : ℕ) := J m (Single i) (null_single i)
@[simp] theorem fst_basis (m i n) : fst (basis m i) n = if n = i then 1 else 0 := rfl
@[simp] theorem aux_basis (m i q t) : aux (basis m i) q t = 0 := rfl

theorem basis_le (m i) : ‖basis m i‖ ≤ 1 := by
  refine order_bound _ zero_le_one (fun n => ?_) (by simp)
  rw [fst_basis]
  split <;> simp

end Row

end BL.CM
