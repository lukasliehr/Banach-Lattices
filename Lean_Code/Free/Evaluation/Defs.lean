import Lean_Code.Free.Universal

/-! # Evaluation of elements of the ordinary free lattice -/

noncomputable section
namespace BL.F1
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def evalAt (f : E →L[ℝ] ℝ) : Free.{u,u} E →L[ℝ] ℝ :=
  ((free E).2 ℝ f).choose

@[simp] theorem evalAt_abs (f : E →L[ℝ] ℝ) (z : Free.{u,u} E) :
    evalAt f |z| = |evalAt f z| :=
  ((free E).2 ℝ f).choose_spec.1 z

@[simp] theorem evalAt_delta (f : E →L[ℝ] ℝ) (x : E) :
    evalAt f (delta E x) = f x :=
  ((free E).2 ℝ f).choose_spec.2.1 x

@[simp] theorem norm_evalAt (f : E →L[ℝ] ℝ) : ‖evalAt f‖ = ‖f‖ :=
  ((free E).2 ℝ f).choose_spec.2.2.1

theorem evalAt_scale (f : E →L[ℝ] ℝ) {r : ℝ} (hr : 0 ≤ r) :
    evalAt (r • f) = r • evalAt f := by
  apply (free.{u,0} E).1.hom_ext (evalAt_abs _)
  · intro x
    simp [abs_of_nonneg hr]
  · intro z
    simp

end BL.F1

