import Mathlib

/-!
# Weighted diagonal realization for A1

`D.X` is the submodule of an ℓᵖ sum of real L² spaces cut out by the
weighted coordinate identities. `D.ι` returns the unweighted component.
`D.pack f hf` realizes any L² vector whose tuple has finite ℓᵖ norm.
The index type need only be countable when proving separability.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BL.A1

/-- A family of measurable restrictions with summable weighted masses. -/
structure Weighted {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (I : Type) where
  p : ℝ
  hp : 2 < p
  B : I → Set Ω
  meas : ∀ i, MeasurableSet (B i)
  w : I → ℝ
  pos : ∀ i, 0 < w i
  summable : Summable fun i => (w i * Real.sqrt (μ.real (B i))) ^ p

namespace Weighted

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}

abbrev H (μ : Measure Ω) := ↥(Lp ℝ 2 μ)

variable {s : Set Ω}

private def cutFn (μ : Measure Ω) (hs : MeasurableSet s) (f : H μ) : H μ :=
  ((Lp.memLp f).indicator hs).toLp _

private theorem cutFn_ae (hs : MeasurableSet s) (f : H μ) :
    ⇑(cutFn μ hs f) =ᵐ[μ] s.indicator (⇑f) :=
  by unfold cutFn; exact MemLp.coeFn_toLp _

private theorem cutFn_add (hs : MeasurableSet s) (f g : H μ) :
    cutFn μ hs (f + g) = cutFn μ hs f + cutFn μ hs g := by
  apply Lp.ext
  filter_upwards [cutFn_ae hs (f + g), Lp.coeFn_add (cutFn μ hs f) (cutFn μ hs g),
    Lp.coeFn_add f g, cutFn_ae hs f, cutFn_ae hs g] with x h₁ h₂ h₃ hf hg
  rw [h₁, h₂, Pi.add_apply, hf, hg]
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, h₃]
    rfl
  · simp [h]

private theorem cutFn_smul (hs : MeasurableSet s) (c : ℝ) (f : H μ) :
    cutFn μ hs (c • f) = c • cutFn μ hs f := by
  apply Lp.ext
  filter_upwards [cutFn_ae hs (c • f), Lp.coeFn_smul c (cutFn μ hs f),
    Lp.coeFn_smul c f, cutFn_ae hs f] with x h₁ h₂ h₃ hf
  rw [h₁, h₂, Pi.smul_apply, hf]
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, h₃]
    rfl
  · simp [h]

private theorem cutFn_norm_le (hs : MeasurableSet s) (f : H μ) : ‖cutFn μ hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutFn_ae hs f] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

/-- Multiplication by the indicator of a measurable set. -/
def cut (μ : Measure Ω) (hs : MeasurableSet s) : H μ →L[ℝ] H μ :=
  LinearMap.mkContinuous
    ({ toFun := cutFn μ hs
       map_add' := cutFn_add hs
       map_smul' := cutFn_smul hs } : H μ →ₗ[ℝ] H μ) 1
    (fun f => by rw [one_mul]; exact cutFn_norm_le hs f)

theorem cut_ae (hs : MeasurableSet s) (f : H μ) :
    ⇑(cut μ hs f) =ᵐ[μ] s.indicator (⇑f) := cutFn_ae hs f

theorem cut_norm_le (hs : MeasurableSet s) (f : H μ) : ‖cut μ hs f‖ ≤ ‖f‖ :=
  cutFn_norm_le hs f

variable (D : Weighted μ I)

def exponent : ℝ≥0∞ := ENNReal.ofReal D.p

theorem p_pos : 0 < D.p := lt_trans (by norm_num) D.hp

@[simp] theorem exponent_real : D.exponent.toReal = D.p :=
  ENNReal.toReal_ofReal D.p_pos.le

theorem exponent_pos : 0 < D.exponent.toReal := by rw [D.exponent_real]; exact D.p_pos

theorem exponent_ne_zero : D.exponent ≠ 0 := (ENNReal.toReal_pos_iff.mp D.exponent_pos).1.ne'

instance exponentFact : Fact (1 ≤ D.exponent) :=
  ⟨by rw [exponent, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [D.hp])⟩

abbrev Ambient := ↥(lp (fun _ : Option I => H μ) D.exponent)

def tuple (f : H μ) : Option I → H μ
  | none => f
  | some i => D.w i • cut μ (D.meas i) f

def graph : Submodule ℝ D.Ambient where
  carrier := {x | ∀ i : I, x (some i) = D.w i • cut μ (D.meas i) (x none)}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    change x (some i) + y (some i) = D.w i • cut μ (D.meas i) (x none + y none)
    rw [hx i, hy i, map_add, smul_add]
  smul_mem' := by
    intro c x hx i
    change c • x (some i) = D.w i • cut μ (D.meas i) (c • x none)
    rw [hx i, map_smul, smul_comm]

abbrev X := ↥D.graph

def ι : D.X →L[ℝ] H μ :=
  (lp.evalCLM ℝ (fun _ : Option I => H μ) D.exponent none).comp D.graph.subtypeL

def pack (f : H μ) (hf : Memℓp (D.tuple f) D.exponent) : D.X :=
  ⟨⟨D.tuple f, hf⟩, fun _ => rfl⟩

@[simp] theorem ι_pack (f : H μ) (hf : Memℓp (D.tuple f) D.exponent) :
    D.ι (D.pack f hf) = f := rfl

theorem coord (x : D.X) (i : I) : x.val (some i) = D.w i • cut μ (D.meas i) (D.ι x) :=
  x.property i

theorem norm_ι_le (x : D.X) : ‖D.ι x‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm D.exponent_ne_zero x.val none

theorem ι_injective : Function.Injective D.ι := by
  intro x y h
  apply Subtype.ext
  apply lp.ext
  funext i
  cases i with
  | none => exact h
  | some i => rw [D.coord, D.coord, h]

end Weighted
end BL.A1
