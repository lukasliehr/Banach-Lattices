import Lean_Code.Core.Order

/-!
# Fatou estimates on the fixed lattice of continuous functions

The alternative norms are real functions, so all of them share the
pointwise order and the original sup norm remains available.
-/

open Filter Topology Set

noncomputable section

namespace BL.AB

abbrev X := ↥(Set.Icc (0 : ℝ) 1)
abbrev E := C(X, ℝ)
abbrev Gauge := E → ℝ
abbrev Level := {n : ℕ // 1 ≤ n}

def LatticeNorm (r : Gauge) : Prop :=
  (∀ f, 0 ≤ r f) ∧ (∀ f g, r (f + g) ≤ r f + r g) ∧
  (∀ (a : ℝ) f, r (a • f) = |a| * r f) ∧
  (∀ f g, |f| ≤ |g| → r f ≤ r g) ∧ (∀ f, r f = 0 → f = 0)

def Weak (positive : Prop) (r : Gauge) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (A : Set E) (f : E), A.Nonempty → DirectedOn (· ≤ ·) A →
    (positive → ∀ g ∈ A, 0 ≤ g) → IsLUB A f →
    ∀ M : ℝ, (∀ g ∈ A, r g ≤ M) → r f ≤ K * M

def Seq (r : Gauge) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ (u : ℕ → E) (f : E), Monotone u → (∀ i, 0 ≤ u i) →
    IsLUB (Set.range u) f → ∀ M : ℝ, (∀ i, r (u i) ≤ M) → r f ≤ K * M

def Complete (r : Gauge) : Prop :=
  ∀ u : ℕ → E, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, r (u i - u j) < ε) →
    ∃ f : E, Tendsto (fun i => r (u i - f)) atTop (𝓝 0)

namespace LatticeNorm

variable {r : Gauge} (h : LatticeNorm r)
include h

theorem nonneg (f : E) : 0 ≤ r f := h.1 f
theorem add (f g : E) : r (f + g) ≤ r f + r g := h.2.1 f g
theorem smul (a : ℝ) (f : E) : r (a • f) = |a| * r f := h.2.2.1 a f
theorem solid {f g : E} (hfg : |f| ≤ |g|) : r f ≤ r g := h.2.2.2.1 f g hfg
theorem eq_zero {f : E} (hf : r f = 0) : f = 0 := h.2.2.2.2 f hf

theorem zero : r 0 = 0 := by simpa using h.smul 0 0

theorem abs_eq (f : E) : r |f| = r f :=
  le_antisymm (h.solid (abs_abs _).le) (h.solid (abs_abs _).ge)

theorem mono {f g : E} (hf : 0 ≤ f) (hfg : f ≤ g) : r f ≤ r g :=
  h.solid (by rwa [abs_of_nonneg hf, abs_of_nonneg (hf.trans hfg)])

theorem neg_eq (f : E) : r (-f) = r f := by simpa using h.smul (-1) f

theorem le_sup (f : E) : r f ≤ r 1 * ‖f‖ := by
  have hf : |f| ≤ ‖f‖ • (1 : E) := by
    refine ContinuousMap.le_def.mpr fun x => ?_
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have ht := h.mono (abs_nonneg f) hf
  rwa [h.abs_eq, h.smul, abs_of_nonneg (norm_nonneg _), mul_comm] at ht

end LatticeNorm

theorem Weak.seq {r : Gauge} {K : ℝ} {pos : Prop} (h : Weak pos r K) : Seq r K := by
  refine ⟨h.1, fun u f hm hp hl M hb =>
    h.2 _ _ (range_nonempty u) (directedOn_range.mpr hm.directed_le) ?_ hl M ?_⟩
  · rintro _ _ ⟨i, rfl⟩
    exact hp i
  · rintro _ ⟨i, rfl⟩
    exact hb i

/-- Shift a signed family to a positive one while preserving its least
upper bound in modulus and without increasing any of its norms. -/
theorem signed {r : Gauge} {K : ℝ} (hr : LatticeNorm r) (h : Weak True r K) :
    Weak False r K := by
  refine ⟨h.1, fun A f hA hd _ hl M hM => ?_⟩
  let T (u : E) := u⁺ + f⁻
  have hm : Monotone T := fun _ _ hab => add_le_add_left (posPart_mono hab) _
  have hp (u : E) : 0 ≤ T u := add_nonneg (posPart_nonneg _) (negPart_nonneg _)
  have ht : DirectedOn (· ≤ ·) (T '' A) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hd _ ha _ hb
    exact ⟨T c, mem_image_of_mem T hc, hm hac, hm hbc⟩
  have hsup : IsLUB (T '' A) |f| := by
    rw [← posPart_add_negPart]
    constructor
    · rintro _ ⟨a, ha, rfl⟩
      exact hm (hl.1 ha)
    · intro g hg
      apply le_sub_iff_add_le.mp
      have hh (a) (ha : a ∈ A) : a⁺ ≤ g - f⁻ :=
        le_sub_iff_add_le.mpr (hg (mem_image_of_mem T ha))
      obtain ⟨a, ha⟩ := hA
      exact sup_le (hl.2 fun u hu => (le_posPart u).trans (hh u hu))
        ((posPart_nonneg a).trans (hh a ha))
  rw [← hr.abs_eq f]
  apply h.2 _ _ (hA.image T) ht (fun _ _ hg => by
    obtain ⟨a, _, rfl⟩ := hg
    exact hp a) hsup M
  rintro _ ⟨a, ha, rfl⟩
  have hle : T a ≤ |a| := by
    rw [← posPart_add_negPart]
    exact add_le_add_right (negPart_anti (hl.1 ha)) _
  exact (hr.mono (hp a) hle).trans (by rw [hr.abs_eq] ; exact hM a ha)

/-- A bound on a dense subset of an open set passes to a continuous
least upper bound. The tent function only changes the bound locally. -/
theorem localBound {A : Set E} {f : E} (hl : IsLUB A f)
    {U D : Set X} (ho : IsOpen U) (hd : U ⊆ closure D) {c : ℝ}
    (hb : ∀ a ∈ A, ∀ y ∈ U ∩ D, a y ≤ c) {x : X} (hx : x ∈ U) :
    f x ≤ c := by
  have hb' (a) (ha : a ∈ A) (y) (hy : y ∈ U) : a y ≤ c :=
    closure_minimal (show U ∩ D ⊆ {z | a z ≤ c} from fun z hz => hb a ha z hz)
      (isClosed_le a.continuous continuous_const) (ho.inter_closure ⟨hy, hd hy⟩)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let g : E := ⟨fun y => max c (f y - (ρ - dist y x)), by fun_prop⟩
  have hg : f ≤ g := by
    apply hl.2
    intro a ha
    refine ContinuousMap.le_def.mpr fun y => ?_
    change a y ≤ max c (f y - (ρ - dist y x))
    by_cases h : dist y x < ρ
    · exact le_max_of_le_left (hb' a ha y (hsub h))
    · exact le_max_of_le_right ((ContinuousMap.le_def.mp (hl.1 ha) y).trans
        (by linarith))
  have hfx := ContinuousMap.le_def.mp hg x
  change f x ≤ max c (f x - (ρ - dist x x)) at hfx
  rw [dist_self, sub_zero] at hfx
  exact (le_max_iff.mp hfx).resolve_right (not_le_of_gt (sub_lt_self _ hρ))

end BL.AB
