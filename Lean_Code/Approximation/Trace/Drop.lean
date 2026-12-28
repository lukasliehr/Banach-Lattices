import Lean_Code.Approximation.Trace.Levels

/-!
# Coverage of ordered sibling pairs

The reduction to a finite matrix uses the same positive operator for all
entries. The diagonal terms are removed exactly, and coverage is only needed
for the remaining ordered pairs with common parent.
-/

namespace BL.A1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A scalar incidence coefficient for membership in a specified cell. -/
noncomputable def hit {α : Type*} (i k : α) : ℝ := by
  classical
  exact if k = i then 1 else 0

private theorem hit_self {α : Type*} (i : α) : hit i i = 1 := by simp [hit]

private theorem hit_sum {α : Type*} [Fintype α] (i j : α) :
    ∑ k, hit i k * hit j k = hit j i := by
  classical
  simp [hit, eq_comm]

/-- The factor 16/d converts the rectangle multiplicity into unit coverage. -/
theorem weighted_cover_of_card {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (d : ℝ) (hd : 0 < d)
    (hcount : d / 16 ≤ ((A ∩ B).card : ℝ)) :
    1 ≤ ∑ j, (if j ∈ A then (1 : ℝ) else 0) * (if j ∈ B then 16 / d else 0) := by
  have he : (∑ j, (if j ∈ A then (1 : ℝ) else 0) *
      (if j ∈ B then 16 / d else 0)) = ∑ j ∈ A ∩ B, 16 / d := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun j => j ∈ A ∩ B)]
    · rw [show (Finset.univ.filter fun j => j ∈ A ∩ B) = A ∩ B by ext j; simp]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hj
      simp only [if_pos ha, if_pos hb, one_mul]
    · intro j _ hj
      by_cases ha : j ∈ A
      · have hb : j ∈ B := by by_contra hb; simp [hb] at hj
        exact Finset.mem_inter.mpr ⟨ha, hb⟩
      · simp [ha] at hj
  rw [he, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ hd]
  linarith

private theorem expand_matrix {α β : Type*} [Fintype α] [Fintype β]
    (x : α → X) (f : α → X →L[ℝ] ℝ) (S : X →L[ℝ] X) (a b : β → α → ℝ) :
    (∑ j, (∑ k, b j k • f k) (S (∑ i, a j i • x i))) =
      ∑ i, ∑ k, (∑ j, a j i * b j k) * f k (S (x i)) := by
  calc
    _ = ∑ j, ∑ i, ∑ k, a j i * b j k * f k (S (x i)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, map_smul, smul_eq_mul, sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_apply, smul_eq_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]

namespace Levels

variable [PartialOrder X] {I J : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    (D : Levels X I J)

/-- Incidence data at a single step. The weights on right-hand integrals
are included in b. The coefficients a and b may be any nonnegative reals. -/
structure Cover (n : ℕ) where
  parent : I (n+1) → I n
  a : J n → I (n+1) → ℝ
  b : J n → I (n+1) → ℝ
  ha : ∀ r i, 0 ≤ a r i
  hb : ∀ r i, 0 ≤ b r i
  cell_pos : ∀ i, 0 ≤ D.cell (n+1) i
  int_pos : ∀ i, Monotone (D.integral (n+1) i)
  split_cell : ∀ j, D.cell n j = ∑ i, hit (parent i) j • D.cell (n+1) i
  split_int : ∀ j, D.integral n j = ∑ i, hit (parent i) j • D.integral (n+1) i
  split_left : ∀ r, D.left n r = ∑ i, a r i • D.cell (n+1) i
  split_right : ∀ r, D.right n r = ∑ i, b r i • D.integral (n+1) i
  cover : ∀ i k, i ≠ k → parent i = parent k → 1 ≤ ∑ r, a r i * b r k

/-- Both sides of the positive drop estimate from scalar incidence bounds. -/
theorem drop_of_cover {n : ℕ} (C : D.Cover n)
    (S : X →L[ℝ] X) (hp : Monotone S) :
    0 ≤ D.diagonal n S - D.diagonal (n+1) S ∧
      D.diagonal n S - D.diagonal (n+1) S ≤ D.bill n S := by
  classical
  let F (i k : I (n+1)) := D.integral (n+1) k (S (D.cell (n+1) i))
  have hF (i k) : 0 ≤ F i k := by
    have hu : 0 ≤ S (D.cell (n+1) i) := by simpa using hp (C.cell_pos i)
    simpa [F] using C.int_pos k hu
  have old : D.diagonal n S = ∑ i, ∑ k, hit (C.parent k) (C.parent i) * F i k := by
    simp only [diagonal, C.split_cell, C.split_int]
    have h := expand_matrix (D.cell (n+1)) (D.integral (n+1)) S
      (fun j i => hit (C.parent i) j) (fun j i => hit (C.parent i) j)
    simp only [hit_sum] at h
    exact h
  have new : D.diagonal (n+1) S = ∑ i, ∑ k, hit i k * F i k := by
    simp [diagonal, hit, F]
  have pay : D.bill n S = ∑ i, ∑ k, (∑ r, C.a r i * C.b r k) * F i k := by
    simp only [bill, C.split_left, C.split_right]
    exact expand_matrix _ _ _ C.a C.b
  rw [old, new, pay]
  simp only [← Finset.sum_sub_distrib]
  have hcoeff (i k : I (n+1)) :
      0 ≤ hit (C.parent k) (C.parent i) * F i k - hit i k * F i k ∧
      hit (C.parent k) (C.parent i) * F i k - hit i k * F i k ≤
        (∑ r, C.a r i * C.b r k) * F i k := by
    rw [← sub_mul]
    have h0 := Finset.sum_nonneg (s := Finset.univ)
      (fun r _ => mul_nonneg (C.ha r i) (C.hb r k))
    have hc : 0 ≤ hit (C.parent k) (C.parent i) - hit i k ∧
        hit (C.parent k) (C.parent i) - hit i k ≤ ∑ r, C.a r i * C.b r k := by
      by_cases he : i = k
      · simpa [he, hit_self] using h0
      · by_cases hf : C.parent i = C.parent k
        · simpa [hit, Ne.symm he, hf] using C.cover i k he hf
        · simpa [hit, Ne.symm he, hf] using h0
    exact ⟨mul_nonneg hc.1 (hF i k), mul_le_mul_of_nonneg_right hc.2 (hF i k)⟩
  exact ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => (hcoeff i k).1)),
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => (hcoeff i k).2))⟩

theorem drop (C : ∀ n, D.Cover n) : D.Drop :=
  fun S hp n => (D.drop_of_cover (C n) S hp).2

end Levels
end BL.A1
