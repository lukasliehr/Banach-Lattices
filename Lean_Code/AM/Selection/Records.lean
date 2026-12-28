import Lean_Code.AM.Selection.Rows
import Lean_Code.AM.Selection.Tree

/-!
# Tests, branches and colors

For a fixed matrix of beta coefficients only countably many columns
can be nonzero. We record a countable array of scalar observations
instead of attaching names to these columns. The system itself is
indexed by every binary branch.
-/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

structure Test where
  a : ℕ → Row
  b : ℕ → ℕ → ℝ
  M : ℝ
  δ : ℝ
  rows : Bounded a M
  obs : ∀ n k, |b n k| ≤ M
  pos : 0 < δ
  diag : ∀ n, δ ≤ |a n n 0|

instance : Nonempty Test :=
  ⟨{ a := fun n l => if l = n then 1 else 0
     b := 0
     M := 1
     δ := 1
     rows := by
       have he (n : ℕ) :
           (fun l : ℕ => ‖if l = n then (1 : V) else 0‖) = fun l => if l = n then 1 else 0 := by
         funext l
         split <;> simp
       constructor
       · intro n
         rw [he]
         exact (hasSum_ite_eq n (1 : ℝ)).summable
       · intro n
         rw [he, tsum_ite_eq]
     obs := by simp
     pos := zero_lt_one
     diag := by simp }⟩

def HasLimit (f : ℕ → ℝ) : Prop := ∃ x, Tendsto f atTop (𝓝 x)

theorem HasLimit.subseq {f : ℕ → ℝ} (h : HasLimit f) {r : ℕ → ℕ} (hr : StrictMono r) :
    HasLimit (fun n => f (r n)) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.comp hr.tendsto_atTop⟩

theorem HasLimit.add {f g : ℕ → ℝ} (h : HasLimit f) (hg : HasLimit g) :
    HasLimit (fun n => f n + g n) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := hg
  exact ⟨x + y, hx.add hy⟩

structure Entry where
  label : Branch
  bad : Set Branch
  count : bad.Countable
  r : ℕ → ℕ
  inc : StrictMono r
  sub : ∀ n, r n ∈ path label

def stride (i : S) (n : ℕ) := 5 * n + i.val

theorem stride_inc (i : S) : StrictMono (stride i) := by
  intro m n h
  unfold stride
  omega

namespace Entry

variable (e : Entry)

def color (l : ℕ) : S := ⟨Function.invFun e.r l % 5, Nat.mod_lt _ (by decide)⟩

def vector (v : S → V) : Row := (range e.r).indicator (fun l => v (e.color l))

theorem color_stride (i : S) (n : ℕ) : e.color (e.r (stride i n)) = i := by
  apply Fin.ext
  change Function.invFun e.r (e.r (stride i n)) % 5 = i.val
  rw [Function.leftInverse_invFun e.inc.injective]
  unfold stride
  omega

theorem recurring (i : S) : {l | l ∈ range e.r ∧ e.color l = i}.Infinite := by
  refine (infinite_range_of_injective (e.inc.comp (stride_inc i)).injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨mem_range_self _, e.color_stride _ _⟩

theorem path_subset : range e.r ⊆ path e.label := by
  rintro _ ⟨n, rfl⟩
  exact e.sub n

theorem vector_bound {v : S → V} (hv : ∀ i, ‖v i‖ ≤ 1) (l : ℕ) :
    ‖e.vector v l‖ ≤ 1 := by
  by_cases h : l ∈ range e.r
  · rw [vector, indicator_of_mem h]; exact hv _
  · simp [vector, h]

theorem vector_vanish (v : S → V) (l : ℕ) (hl : l ∉ path e.label) :
    e.vector v l = 0 := indicator_of_notMem (mt (fun h => e.path_subset h) hl) _

/-- All five repeated colors are read along explicit subsequences. -/
theorem vector_stride (v : S → V) (i : S) (n : ℕ) :
    e.vector v (e.r (stride i n)) = v i := by
  rw [vector, indicator_of_mem (mem_range_self _), color_stride]

end Entry

/-- The selected sequence has common limits on the observations, c₀
and every future pattern avoiding the countable exceptional set. -/
structure Fits (t : Test) (v : S → V) (e : Entry) : Prop where
  obs : ∀ k, HasLimit fun n => t.b (e.r n) k
  c0 : ∀ y : Row, Tendsto y atTop (𝓝 0) → HasLimit fun n => pairing (t.a (e.r n)) y
  future : ∀ η ∉ e.bad, ∀ y : Row, (∀ l, ‖y l‖ ≤ 1) → (∀ l ∉ path η, y l = 0) →
    HasLimit fun n => pairing (t.a (e.r n)) y
  own : ∃ (z : V) (c : ℝ), z ≠ 0 ∧ ∀ i,
    Tendsto (fun n => pairing (t.a (e.r (stride i n))) (e.vector v))
      atTop (𝓝 (c + z ⬝ᵥ v i))

end BL.Q5.Select
