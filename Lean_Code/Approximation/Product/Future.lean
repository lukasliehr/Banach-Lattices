import Lean_Code.Approximation.Product.Masses

/-! # Integrals over events involving later coordinates -/

open MeasureTheory ProbabilityTheory
noncomputable section

namespace BL.A1

private abbrev Fields (s : Finset ℕ) := ∀ i : s, G i.val

/-- An event read on finitely many coordinates strictly after a prefix
can be integrated independently of the values of any table on that prefix. -/
private theorem integral_later {n : ℕ} (f : Prefix n → ℝ)
    (s : Finset ℕ) (hs : ∀ i ∈ s, n < i)
    (D : Set Ω) (hD : MeasurableSet D)
    (P : Fields s → Prop) (hP : ∀ x : Ω, P (fun i => x i.val) ↔ x ∈ D) :
    (∫ x, D.indicator (fun z => f (pref n z)) x ∂μ) =
      μ.real D * ∫ x, f (pref n x) ∂μ := by
  classical
  let t := Finset.range (n+1)
  have hdis : Disjoint s t :=
    Finset.disjoint_left.mpr fun i hi ht => (not_lt.mpr (hs i hi)) (Finset.mem_range.mp ht)
  let X (x : Ω) : Fields s := fun i => x i.val
  let Y (x : Ω) : Fields t := fun i => x i.val
  let a' (z : Fields s) : ℝ := if P z then 1 else 0
  let b' (z : Fields t) := f (fun i => z ⟨i.val, Finset.mem_range.mpr i.isLt⟩)
  have hX : Measurable X := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have hY : Measurable Y := measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have hi : iIndepFun (fun i (x : Ω) => x i) μ :=
    iIndepFun_infinitePi (P := law) (X := fun i => (id : G i → G i)) (fun _ => measurable_id)
  have hXY : IndepFun X Y μ :=
    hi.indepFun_finset s t hdis (fun i => measurable_pi_apply i)
  have hm := hXY.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
    (measurable_of_countable a').aestronglyMeasurable
    (measurable_of_countable b').aestronglyMeasurable
  have hval (x : Ω) : a' (X x) = D.indicator (1 : Ω → ℝ) x := by
    change (if P (fun i => x i.val) then (1:ℝ) else 0) = _
    simp [hP x, Set.indicator]
  have hprod (x : Ω) : a' (X x) * b' (Y x) = D.indicator (fun z => f (pref n z)) x := by
    rw [hval]
    change D.indicator (1 : Ω → ℝ) x * f (pref n x) = _
    by_cases h : x ∈ D <;> simp [h]
  simp_rw [hprod, hval] at hm
  rw [integral_indicator_one hD] at hm
  exact hm

variable (C : ∀ n, Codes n)

theorem integral_future {n m : ℕ} (hm : n < m) (j : Rect m) (f : Prefix n → ℝ) :
    (∫ x, (B C m j).indicator (fun z => f (pref n z)) x ∂μ) =
      μ.real (B C m j) * ∫ x, f (pref n x) ∂μ := by
  let P (v : Fields {m, m+1}) : Prop :=
    (C m).π j.1 (v ⟨m, by simp⟩) = j.2 ∧ σ C m j.1 (v ⟨m+1, by simp⟩) = -1
  refine integral_later f {m, m+1} ?_ _ (measurableSet_B C m j) P (fun _ => Iff.rfl)
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega

theorem integral_sign (n : ℕ) (t : Label n) (f : Prefix n → ℝ) :
    (∫ x, {w : Ω | σ C n t (w (n+1)) = -1}.indicator (fun z => f (pref n z)) x ∂μ) =
      (1 / 2 : ℝ) * ∫ x, f (pref n x) ∂μ := by
  let P (v : Fields {n+1}) : Prop := σ C n t (v ⟨n+1, by simp⟩) = -1
  rw [← measureReal_sign C n t (Or.inr (rfl : (-1:ℝ) = -1))]
  refine integral_later f {n+1} ?_ _ (measurableSet_sign C n t (-1)) P (fun _ => Iff.rfl)
  simp

end BL.A1
