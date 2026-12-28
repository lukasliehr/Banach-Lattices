import Lean_Code.AM.Factor.Bounds
import Lean_Code.AM.Directions.Basic

/-!
# The frames as symmetries of a regular octagon

Use the even vertices of the sixteen-gon. This reuses the already proved
reflection and rotation identities on the bigger circle.
-/

noncomputable section

namespace BL.Q1.Model

abbrev Oct := ZMod 8

private def twice (r : Oct) : Q5.G := 2 * r.val

private theorem twice_add : ∀ r t, twice (r+t) = twice r + twice t := by decide
private theorem twice_neg : ∀ r, twice (-r) = -twice r := by decide

def vertex (r : Oct) : Plane := Q5.u (twice r)

theorem vertex_zero : vertex 0 = ![1,0] := by
  rw [vertex, show twice 0 = 0 by decide]
  ext i
  fin_cases i <;> simp [Q5.u, AddChar.map_zero_eq_one]

theorem vertex_neg_zero (r : Oct) : vertex (-r) 0 = vertex r 0 := by
  rw [vertex, twice_neg, Q5.u_neg_zero]
  rfl

theorem vertex_neg_one (r : Oct) : vertex (-r) 1 = -(vertex r 1) := by
  rw [vertex, twice_neg, Q5.u_neg_one]
  rfl

theorem vertex_turn (r : Oct) : vertex (r+2) 1 = vertex r 0 := by
  rw [vertex, twice_add, show twice 2 = 4 by decide, Q5.u_turn_one]
  rfl

private theorem vertex_middle : vertex 1 = ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  have he : vertex 1 1 = vertex 1 0 := by
    calc
      _ = vertex (-1 + 2) 1 := by rw [show (-1 + 2 : Oct) = 1 by decide]
      _ = vertex 1 0 := by rw [vertex_turn, vertex_neg_zero]
  have hp : 0 ≤ vertex 1 0 := by
    change 0 ≤ Q5.u (twice 1) 0
    rw [show twice 1 = ((2 : Fin 5).val : Q5.G) by decide]
    exact Q5.v_nonneg 2 0
  have h : (vertex 1 0)^2 + (vertex 1 1)^2 = 1 := Q5.u_sq _
  rw [he] at h
  have heq : vertex 1 0 = 1 / Real.sqrt 2 :=
    (sq_eq_sq₀ hp (by positivity)).mp (by linarith [half_sq])
  ext i
  fin_cases i
  · exact heq
  · exact he.trans heq

private theorem vertex_color (s : Fin 3) : vertex (s.val : Oct) = u s := by
  fin_cases s
  · exact vertex_zero
  · exact vertex_middle
  · have h : vertex 2 = ![0,1] := by
      have h₂ : Q5.u 4 0 = 0 := by
        simpa [Q5.u_im, AddChar.map_zero_eq_one] using Q5.u_turn_zero 0
      have h₃ : Q5.u 4 1 = 1 := by
        simpa [Q5.u_re, AddChar.map_zero_eq_one] using Q5.u_turn_one 0
      rw [vertex, show twice 2 = 4 by decide]
      ext i
      fin_cases i
      · exact h₂
      · exact h₃
    exact h

theorem v_zero (s : Fin 3) : v s 0 = -u s 1 := by fin_cases s <;> simp [u, v]
theorem v_one (s : Fin 3) : v s 1 = u s 0 := by fin_cases s <;> simp [u, v]

/-- Rotate a vertex back into the frame. -/
theorem project_u (s : Fin 3) (r : Oct) :
    u s 0 * vertex (r+s.val) 0 + u s 1 * vertex (r+s.val) 1 = vertex r 0 := by
  rw [← vertex_color s]
  have h : vertex (r+s.val + -(s.val : Oct)) 0 = vertex r 0 := by
    rw [add_neg_cancel_right]
  unfold vertex at h ⊢
  rw [twice_add, twice_neg, Q5.u_add_zero, Q5.u_neg_zero, Q5.u_neg_one] at h
  linear_combination h

theorem project_v (s : Fin 3) (r : Oct) :
    v s 0 * vertex (r+s.val) 0 + v s 1 * vertex (r+s.val) 1 = vertex r 1 := by
  rw [v_zero, v_one, ← vertex_color s]
  have h : vertex (r+s.val + -(s.val : Oct)) 1 = vertex r 1 := by
    rw [add_neg_cancel_right]
  unfold vertex at h ⊢
  rw [twice_add, twice_neg, Q5.u_add_one, Q5.u_neg_zero, Q5.u_neg_one] at h
  linear_combination h

theorem frame_decomposition (s : Fin 3) (t : Plane) :
    (t ⬝ᵥ u s) • u s + (t ⬝ᵥ v s) • v s = t := by
  have h : (u s 0)^2 + (u s 1)^2 = 1 := by
    rw [← vertex_color s]
    exact Q5.u_sq _
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · change (t 0 * u s 0 + t 1 * u s 1) * u s 0 +
      (t 0 * v s 0 + t 1 * v s 1) * v s 0 = t 0
    rw [v_zero, v_one]
    linear_combination t 0 * h
  · change (t 0 * u s 0 + t 1 * u s 1) * u s 1 +
      (t 0 * v s 0 + t 1 * v s 1) * v s 1 = t 1
    rw [v_zero, v_one]
    linear_combination t 1 * h

end BL.Q1.Model
