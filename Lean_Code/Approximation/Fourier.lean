import Lean_Code.Approximation.Grid
import Lean_Code.Approximation.Flat
import Lean_Code.Approximation.Product.Partition

/-! # The finite-rank operators on the unweighted L² space -/

open Filter MeasureTheory Finset
open scoped Classical
noncomputable section
namespace BL.A1.Fourier

local notation "L" => Weighted.H μ

def grid (n : ℕ) : Grid μ (Prefix n) where
  read := pref n
  meas := measurableSet_cell n
  mass := measureReal_cell n

theorem sum_append (n : ℕ) (g : Prefix (n+1) → ℝ) :
    ∑ i, g i = ∑ p : Prefix n, ∑ y : G (n+1), g (append p y) :=
  ((Equiv.sum_comp (appendEquiv n) g).symm.trans (Fintype.sum_prod_type _))

def row {n : ℕ} (f : Prefix (n+1) → ℝ) (p : Prefix n) (y : G (n+1)) : ℝ :=
  f (append p y)

variable (C : ∀ n, Codes n)

def table (n : ℕ) : (Prefix (n+1) → ℝ) →ₗ[ℝ] (Prefix (n+1) → ℝ) where
  toFun f i := Walsh.transform (C (n+1)) (row f (parent i)) (last i)
  map_add' f g := by
    funext i
    exact congrFun (Walsh.transform_add _ (row f (parent i)) (row g (parent i))) (last i)
  map_smul' t f := by
    funext i
    exact congrFun (Walsh.transform_smul _ t (row f (parent i))) (last i)

theorem table_append {n : ℕ} (f : Prefix (n+1) → ℝ) (p : Prefix n) (y : G (n+1)) :
    table C n f (append p y) = Walsh.transform (C (n+1)) (row f p) y := by
  change Walsh.transform _ (row f (parent (append p y))) (last (append p y)) = _
  rw [parent_append, last_append]

theorem table_contract (n : ℕ) (f : Prefix (n+1) → ℝ) :
    ‖(grid (n+1)).step (table C n f)‖ ≤ ‖(grid (n+1)).step f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Grid.norm_step_sq, Grid.norm_step_sq, sum_append, sum_append n (fun i => f i ^ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  simp_rw [table_append]
  exact Walsh.contract (C (n+1)) (row f i)

def operator (n : ℕ) : L →ₗ[ℝ] L :=
  (grid (n+1)).step.comp ((table C n).comp (grid (n+1)).mean)

theorem contract (n : ℕ) (x : L) : ‖operator C n x‖ ≤ ‖x‖ :=
  (table_contract C n _).trans ((grid (n+1)).contract x)

/-- A table at level n+1 with entries independent of the last coordinate
is unchanged by the multiplier. -/
theorem fixes (n : ℕ) (f : Prefix n → ℝ) (x : L)
    (hx : ⇑x =ᵐ[μ] fun ω => f (pref n ω)) : operator C n x = x := by
  let g : Prefix (n+1) → ℝ := fun i => f (parent i)
  have he : x = (grid (n+1)).step g :=
    Lp.ext (hx.trans ((grid (n+1)).step_ae g).symm)
  have hg : table C n g = g := by
    funext i
    change Walsh.transform _ (row g (parent i)) (last i) = _
    have hr : row g (parent i) = fun _ => f (parent i) := by
      ext y
      simp [row, g]
    rw [hr, Walsh.transform_const]
  rw [he, operator, LinearMap.comp_apply, LinearMap.comp_apply, Grid.mean_step, hg]

def earlier (m n : ℕ) (h : m ≤ n) (p : Prefix n) : Prefix m :=
  fun i => p ⟨i.val, by omega⟩

theorem fixes_earlier {n m : ℕ} (hm : m ≤ n) (f : Prefix m → ℝ) (x : L)
    (hx : ⇑x =ᵐ[μ] fun ω => f (pref m ω)) : operator C n x = x :=
  fixes C n (fun p => f (earlier m n hm p)) x hx

/-- Left multiplication by a mask constant along each row commutes with
the operator. -/
theorem row_cut {n : ℕ} (s : Set (Prefix n)) {B' : Set Ω} (hs : MeasurableSet B')
    (hm : ∀ ω, ω ∈ B' ↔ pref n ω ∈ s) (x : L) :
    Weighted.cut μ hs (operator C n x) = operator C n (Weighted.cut μ hs x) := by
  let S : Set (Prefix (n+1)) := parent ⁻¹' s
  have he : ∀ ω, ω ∈ B' ↔ (grid (n+1)).read ω ∈ S := hm
  let f := (grid (n+1)).mean x
  have ht : S.indicator (table C n f) = table C n (S.indicator f) := by
    funext i
    have hr : row (S.indicator f) (parent i) =
        if parent i ∈ s then row f (parent i) else 0 := by
      funext y
      simp only [row, S, Set.indicator, Set.mem_preimage, parent_append]
      split <;> rfl
    change S.indicator (table C n f) i =
      Walsh.transform _ (row (S.indicator f) (parent i)) (last i)
    rw [hr]
    split
    next hi => exact Set.indicator_of_mem (show i ∈ S from hi) _
    next hi =>
      rw [Set.indicator_of_notMem (show i ∉ S from hi), Walsh.transform_zero]
      rfl
  change Weighted.cut μ hs ((grid (n+1)).step (table C n f)) =
    (grid (n+1)).step (table C n ((grid (n+1)).mean (Weighted.cut μ hs x)))
  rw [Grid.cut_step _ hs he, Grid.mean_cut _ hs he, ht]

theorem previous {n m : ℕ} (hm : m < n) (j : Rect m) (x : L) :
    ‖Weighted.cut μ (measurableSet_B C m j) (operator C n x)‖ ≤
      ‖Weighted.cut μ (measurableSet_B C m j) x‖ := by
  let s := {p : Prefix n | rightAt C m j (earlier (m+1) n hm p)}
  rw [row_cut C s (measurableSet_B C m j) (fun _ => Iff.rfl)]
  exact contract C n _

end BL.A1.Fourier

