import Lean_Code.CM.Obstruction.Legal

/-! Charges induced by restriction to auxiliary coordinate sets. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Probe

variable {m : ℕ}

def inside (A : Set Off) : Orbit → Prop
  | none => False
  | some a => a ∈ A

def ZeroScalar (x : Row m) := ∀ n, Row.fst x n = 0

def band (m : ℕ) (A : Set Off) : Submodule ℝ (Row m) where
  carrier := {x | ZeroScalar x ∧ ∀ q, ¬ inside A q → ∀ u, Row.aux x q u = 0}
  zero_mem' := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i => by rw [Row.fst_add,hx.1 i,hy.1 i,zero_add],
      fun q hq u => by rw [Row.aux_add,hx.2 q hq u,hy.2 q hq u,zero_add]⟩
  smul_mem' := by
    intro c x h
    exact ⟨fun i => by rw [Row.fst_smul,h.1 i,mul_zero],
      fun q hq u => by rw [Row.aux_smul,h.2 q hq u,mul_zero]⟩

theorem mem_band {A : Set Off} {x : Row m} :
    x ∈ band m A ↔ ZeroScalar x ∧ ∀ q, ¬ inside A q → ∀ u, Row.aux x q u = 0 := Iff.rfl

theorem trace_zero {x : Row m} (hx : ZeroScalar x) (q : Orbit) :
    Trace (point q) 0 (Row.aux x q) :=
  (Row.trace x q).congr (by intro i; simp [hx i]) (fun _ => rfl)

def cut (A : Set Off) {x : Row m} (hx : ZeroScalar x) : Row m :=
  Row.make m 0 (fun q u => if inside A q then Row.aux x q u else 0)
    (fun q => by
      by_cases h : inside A q
      · simpa only [if_pos h,Pi.zero_apply,mul_zero] using! trace_zero hx q
      · simpa only [if_neg h,Pi.zero_apply,mul_zero] using! Trace.zero (point q))
    (norm_nonneg x) (by simp) (by
      intro q u
      split
      · exact Row.aux_le _ _ _
      · simp)

@[simp] theorem cut_fst (A) {x : Row m} (hx : ZeroScalar x) (n) :
    Row.fst (cut A hx) n = 0 := rfl
@[simp] theorem cut_aux (A) {x : Row m} (hx : ZeroScalar x) (q u) :
    Row.aux (cut A hx) q u = if inside A q then Row.aux x q u else 0 := rfl

theorem cut_mem (A) {x : Row m} (hx : ZeroScalar x) : cut A hx ∈ band m A :=
  mem_band.mpr ⟨fun _ => rfl,fun _ h _ => if_neg h⟩

theorem cut_le {A : Set Off} {x : Row m} (hx : ZeroScalar x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ A, ∀ u, |Row.aux x (some a) u| ≤ C) : ‖cut A hx‖ ≤ C := by
  apply Row.order_bound _ hC
  · simpa
  · rintro (_|a) u
    · simpa [inside]
    rw [cut_aux]
    split
    next ht => exact h a ht u
    · simpa

theorem cut_norm (A) {x : Row m} (hx : ZeroScalar x) : ‖cut A hx‖ ≤ ‖x‖ :=
  cut_le hx (norm_nonneg _) fun _ _ _ => Row.aux_le _ _ _

theorem split_band {A B : Set Off} {x : Row m} (hx : x ∈ band m (A ∪ B))
    (hd : Disjoint A B) :
    x = cut A (mem_band.mp hx).1 + cut B (mem_band.mp hx).1 := by
  obtain ⟨hs,h⟩ := mem_band.mp hx
  refine Row.eq (fun i => by simp [hs i]) ?_
  rintro (_|a) u
  · simp [inside,h none (by simp [inside]) u]
  by_cases ha : a ∈ A
  · simp [inside,ha,Set.disjoint_left.mp hd ha]
  by_cases hb : a ∈ B
  · simp [inside,ha,hb]
  simp [inside,ha,hb,h (some a) (by simp [inside,ha,hb]) u]

def restricted (P : Row m →L[ℝ] Row 0) (t : FinPt) (A : Set Off) :
    band m A →L[ℝ] ℝ := (ν P t).comp (band m A).subtypeL

def ρ (P : Row m →L[ℝ] Row 0) (t : FinPt) (A : Set Off) := ‖restricted P t A‖

variable (P : Row m →L[ℝ] Row 0) (t : FinPt) (A : Set Off)

theorem ρ_nn : 0 ≤ ρ P t A := norm_nonneg (restricted P t A)

theorem ρ_le {C : ℝ} (h : ∀ x ∈ band m A, ‖x‖ ≤ 1 → ν P t x ≤ C) :
    ρ P t A ≤ C := by
  have hc : 0 ≤ C := by simpa using h 0 (zero_mem _) (by simp)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (E := ↥(band m A)) (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ) hc
  intro x hx
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨neg_le.mp ?_,h _ x.property hx.le⟩
  have hh := h (-x.val) ((band m A).neg_mem x.property) (by rw [norm_neg]; exact hx.le)
  rw [map_neg] at hh
  exact hh

theorem ρ_bound : ρ P t A ≤ 2*‖P‖ := by
  apply ρ_le
  intro x _ hx
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((ν P t).le_opNorm x).trans
    ((mul_le_of_le_one_right (norm_nonneg (ν P t)) hx).trans (ν_norm P t))

theorem ρ_zero : ρ P t ∅ = 0 := by
  apply le_antisymm _ (ρ_nn _ _ _)
  apply ρ_le
  intro x hx _
  obtain ⟨hs,ha⟩ := mem_band.mp hx
  have : x = 0 := Row.eq hs (fun q u => ha q (by cases q <;> simp [inside]) u)
  rw [this,map_zero]

theorem ρ_apply {x : Row m} (hx : x ∈ band m A) :
    |ν P t x| ≤ ρ P t A * ‖x‖ := by
  rw [← Real.norm_eq_abs]
  let y : band m A := ⟨x,hx⟩
  exact @ContinuousLinearMap.le_opNorm ℝ ℝ ↥(band m A) ℝ _ _ _ _ (Submodule.normedSpace (band m A)) _ (RingHom.id ℝ) _ (restricted P t A) y

theorem ρ_apply_one {x : Row m} (hx : x ∈ band m A) (hn : ‖x‖ ≤ 1) :
    ν P t x ≤ ρ P t A :=
  (le_abs_self _).trans ((ρ_apply _ _ _ hx).trans (mul_le_of_le_one_right (ρ_nn _ _ _) hn))

theorem ρ_add (B : Set Off) (hd : Disjoint A B) :
    ρ P t (A ∪ B) = ρ P t A + ρ P t B := by
  apply le_antisymm
  · apply ρ_le
    intro x hx h1
    have hs := (mem_band.mp hx).1
    conv_lhs => rw [split_band hx hd,map_add]
    exact add_le_add (ρ_apply_one _ _ _ (cut_mem A hs) ((cut_norm _ hs).trans h1))
      (ρ_apply_one _ _ _ (cut_mem B hs) ((cut_norm _ hs).trans h1))
  · rw [← le_sub_iff_add_le]
    apply ρ_le
    intro x hx h1
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ρ_le
    intro y hy h2
    rw [le_sub_iff_add_le,← map_add]
    obtain ⟨xs,xa⟩ := mem_band.mp hx
    obtain ⟨ys,ya⟩ := mem_band.mp hy
    apply ρ_apply_one
    · refine mem_band.mpr ⟨fun i => by simp [xs i,ys i],fun q hq u => ?_⟩
      have ha : ¬ inside A q := by
        cases q <;> simp [inside] at hq ⊢
        tauto
      have hb : ¬ inside B q := by
        cases q <;> simp [inside] at hq ⊢
        tauto
      rw [Row.aux_add,xa q ha,ya q hb,zero_add]
    · refine Row.order_bound _ zero_le_one (fun i => by simp [xs i,ys i]) ?_
      intro q u
      rw [Row.aux_add]
      by_cases ha : inside A q
      · have hb : ¬inside B q := by
          cases q
          · exact False.elim ha
          · exact Set.disjoint_left.mp hd ha
        rw [ya q hb,zero_add]
        exact (Row.aux_le x q u).trans h1
      · rw [xa q ha,add_zero]
        exact (Row.aux_le y q u).trans h2

end BL.CM.Probe
