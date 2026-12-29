import Lean_Code.RK.Forest

/-! # Masks, coordinate vectors and row insertion -/

open Filter Topology Set Finset
noncomputable section

namespace BL.RK

variable {C : Type}

def rows (t : Vertex C) (S : Set ℕ) : Set (Vertex C) :=
  {p | ∃ n ∈ S, ∃ i, p = child t n i}

@[simp] theorem child_rows {t s : Vertex C} {S : Set ℕ} {n : ℕ} {i : K n} :
    child s n i ∈ rows t S ↔ s = t ∧ n ∈ S := by
  constructor
  · rintro ⟨m,hm,j,e⟩
    exact ⟨(child_inj e).1, (child_inj e).2.1.symm ▸ hm⟩
  · rintro ⟨rfl,h⟩
    exact ⟨n,h,i,rfl⟩

@[simp] theorem root_off_rows (c : C) (t : Vertex C) (S : Set ℕ) :
    (c,[]) ∉ rows t S := by
  rintro ⟨n,_,i,h⟩
  simp [child] at h

theorem finite_rows (t : Vertex C) {S : Set ℕ} (h : S.Finite) :
    (rows t S).Finite := by
  exact (h.biUnion (fun n _ => Set.finite_range (child t n))).subset (by
    rintro p ⟨n,hn,i,rfl⟩
    exact mem_iUnion₂.mpr ⟨n,hn,mem_range_self i⟩)

theorem rowSum_nn (x : Vertex C → ℝ) (t : Vertex C) (n : ℕ) : 0 ≤ rowSum x t n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem child_le_row (x : Vertex C → ℝ) (t : Vertex C) (n : ℕ) (i : K n) :
    |x (child t n i)| ≤ rowSum x t n :=
  single_le_sum (f := fun i => |x (child t n i)|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem bound_of_row {x : Vertex C → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hr : ∀ c, |x (c,[])| ≤ a) (hc : ∀ t n, rowSum x t n ≤ a) : Bound x a := by
  refine ⟨ha,fun p => ?_,hc⟩
  rcases vertex_cases p with ⟨c,rfl⟩|⟨t,n,i,rfl⟩
  · exact hr c
  · exact (child_le_row x t n i).trans (hc _ _)

namespace Y

def mask (S : Set (Vertex C)) (x : Y C) : Y C :=
  mk (S.indicator x.val) (x.bounded.mono (by
    intro t
    by_cases h : t ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]))

theorem mask_apply (S : Set (Vertex C)) (x : Y C) (t : Vertex C) [Decidable (t ∈ S)] :
    mask S x t = if t ∈ S then x t else 0 := Set.indicator_apply _ _ _

theorem mask_of_mem {S : Set (Vertex C)} {t : Vertex C} (h : t ∈ S) (x : Y C) :
    mask S x t = x t := Set.indicator_of_mem h _

theorem mask_of_notMem {S : Set (Vertex C)} {t : Vertex C} (h : t ∉ S) (x : Y C) :
    mask S x t = 0 := Set.indicator_of_notMem h _

theorem mask_nonneg (S : Set (Vertex C)) {x : Y C} (h : 0 ≤ x) : 0 ≤ mask S x := by
  classical
  rw [le_def]
  intro t
  rw [zero_apply,mask_apply]
  split
  · exact h t
  · exact le_rfl

theorem mask_le (S : Set (Vertex C)) {x : Y C} (h : 0 ≤ x) : mask S x ≤ x := by
  classical
  rw [le_def]
  intro t
  rw [mask_apply]
  split
  · exact le_rfl
  · exact h t

theorem mask_abs_le (S : Set (Vertex C)) (x : Y C) : |mask S x| ≤ |x| := by
  classical
  rw [le_def]
  intro t
  rw [abs_apply,abs_apply,mask_apply]
  split <;> simp

theorem mask_norm (S : Set (Vertex C)) (x : Y C) : ‖mask S x‖ ≤ ‖x‖ :=
  norm_le_norm_of_abs_le_abs (mask_abs_le _ _)

theorem mask_sub (S : Set (Vertex C)) (x y : Y C) :
    mask S (x - y) = mask S x - mask S y := by
  classical
  ext t
  simp only [mask_apply,sub_apply]
  split <;> simp

theorem mask_add_compl (S : Set (Vertex C)) (x : Y C) :
    mask S x + mask Sᶜ x = x := by
  classical
  ext t
  by_cases h : t ∈ S <;> simp [mask_apply,h]

open scoped Classical in
def atom (p : Vertex C) : Y C :=
  mk (fun t => if t = p then 1 else 0) (a := 1) (by
    apply bound_of_row zero_le_one
    · intro c; split <;> simp
    · intro t n
      by_cases h : ∃ i, child t n i = p
      · obtain ⟨i,rfl⟩ := h
        simp [rowSum, apply_ite (abs : ℝ → ℝ)]
      · push Not at h
        simp [rowSum,h])

@[simp] theorem atom_apply (p t : Vertex C) [Decidable (t = p)] :
    atom p t = if t = p then 1 else 0 := by
  classical
  unfold atom
  rw [mk_apply]
  by_cases h : t = p <;> simp [h]

theorem atom_nonneg (p : Vertex C) : 0 ≤ atom p := by
  classical
  rw [le_def]
  intro t
  rw [atom_apply,zero_apply]
  split <;> simp

theorem atom_norm (p : Vertex C) : ‖atom p‖ = 1 := by
  classical
  refine le_antisymm ?_ (by simpa using (atom p).apply_le p)
  apply norm_le
  unfold atom
  exact (by
    apply bound_of_row zero_le_one
    · intro c; simp only [mk_apply]; split <;> simp
    · intro t n
      by_cases h : ∃ i, child t n i = p
      · obtain ⟨i,rfl⟩ := h
        simp [rowSum, apply_ite (abs : ℝ → ℝ)]
      · push Not at h
        simp [rowSum,h])

theorem mask_finset (s : Finset (Vertex C)) (x : Y C) :
    mask (s : Set (Vertex C)) x = ∑ p ∈ s, x p • atom p := by
  classical
  ext t
  simp [mask_apply,mul_ite]

end Y
end BL.RK
