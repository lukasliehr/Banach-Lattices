import Lean_Code.Dyadic.X.Scales
import Lean_Code.Dyadic.Mass.Defs

/-!
# The mean and the concentration tests for the first lattice

The value at an active cell is the maximum of a normalized mean and
the supremum of normalized integrals on sets of small relative measure.
-/

open Filter Topology MeasureTheory Finset
open scoped BL Classical
noncomputable section
namespace BL.Q8

def reading (c : Cell) (r : ℝ) : StrongDual ℝ IntegrableSpace :=
  (r / Real.sqrt (mesh c.1)) • (F8.integral μI).comp (cut (region_measurable c))

theorem reading_mono (c : Cell) {r : ℝ} (hr : 0 ≤ r) : Monotone (reading c r) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (F8.integral_mono μI ((cut_band (region_measurable c)).mono h))
    (div_nonneg hr (Real.sqrt_nonneg _))

theorem reading_abs (c : Cell) (r : ℝ) (x : IntegrableSpace) :
    reading c r |x| = r * mass c x := by
  rw [reading,smul_apply,ContinuousLinearMap.comp_apply,cut_abs,F8.integral_abs,
    smul_eq_mul,mass]
  ring

theorem mass_cut {A : Set unitInterval} (hA : MeasurableSet A) (c : Cell)
    (x : IntegrableSpace) : mass c (cut hA x) ≤ mass c x := by
  unfold mass
  rw [(cut_band (region_measurable c)).commute (cut_band hA)]
  exact div_le_div_of_nonneg_right (cut_norm _ _) (Real.sqrt_nonneg _)

namespace First
open Stage Spec

def Small (k : ℕ) (c : Cell) (A : Set unitInterval) : Prop :=
  μI.real (A ∩ region c) ≤ limit k * mesh c.1

def checks (c : Cell) : Set (StrongDual ℝ IntegrableSpace) :=
  {f | f = 0 ∨ (c = root ∧ f = F8.integral μI) ∨ ∃ k, level c ∈ levels k ∧
    (f = reading c (factor k (mesh k)) ∨
      ∃ (A : Set unitInterval) (hA : MeasurableSet A), Small k c A ∧
        f = (reading c (factor k (height k))).comp (cut hA))}

def design : Spec where
  check := checks
  zero _ := Or.inl rfl
  mono := by
    rintro c _ (rfl | ⟨_,rfl⟩ | ⟨k,_,rfl | ⟨A,hA,_,rfl⟩⟩)
    · exact fun _ _ _ => le_rfl
    · exact F8.integral_mono _
    · exact reading_mono _ (factor_nn _ (mesh_pos _).le)
    · exact (reading_mono _ (factor_nn _ (height_pos _).le)).comp (cut_band hA).mono
  first := Or.inr (Or.inl ⟨rfl,rfl⟩)

abbrev X := design.Space

theorem base_le (x : X) {c : Cell} {k : ℕ} (h : level c ∈ levels k) :
    factor k (mesh k) * mass c x.val ≤ x.b c := by
  rw [← reading_abs]
  exact x.check_le_b (Or.inr (Or.inr ⟨k,h,Or.inl rfl⟩))

theorem fine_le (x : X) {c : Cell} {k : ℕ} (h : level c ∈ levels k)
    {A : Set unitInterval} (hA : MeasurableSet A) (ha : Small k c A) :
    factor k (height k) * mass c (cut hA x.val) ≤ x.b c := by
  rw [← reading_abs, ← cut_abs]
  exact x.check_le_b (f := (reading c (factor k (height k))).comp (cut hA))
    (Or.inr (Or.inr ⟨k,h,Or.inr ⟨A,hA,ha,rfl⟩⟩))


theorem cases_active {c : Cell} {k : ℕ} (h : level c ∈ levels k)
    {f : StrongDual ℝ IntegrableSpace} (hf : f ∈ design.check c) (x : IntegrableSpace) :
    f |x| = 0 ∨ f |x| = factor k (mesh k) * mass c x ∨
      ∃ (A : Set unitInterval) (hA : MeasurableSet A), Small k c A ∧
        f |x| = factor k (height k) * mass c (cut hA x) := by
  rcases hf with rfl | ⟨rfl,_⟩ | ⟨l,hl,g⟩
  · exact Or.inl rfl
  · exact ((lt_irrefl 0) (pos_of_level h)).elim
  obtain rfl := Stage.unique h hl
  rcases g with rfl | ⟨A,hA,hsmall,rfl⟩
  · exact Or.inr (Or.inl (reading_abs ..))
  · exact Or.inr (Or.inr ⟨A,hA,hsmall,by
      rw [ContinuousLinearMap.comp_apply,cut_abs,reading_abs]⟩)

theorem upper (x : X) {c : Cell} {k : ℕ} (h : level c ∈ levels k) :
    x.b c ≤ factor k (height k) * mass c x.val := by
  apply Spec.Space.b_le
  intro f hf
  rcases cases_active h hf x.val with he | he | ⟨A,hA,_,he⟩
  · rw [he]; exact mul_nonneg (factor_nn _ (height_pos _).le) (mass_nonneg ..)
  · rw [he]
    exact mul_le_mul_of_nonneg_right
      (factor_mono k ((Stage.mesh_le _).trans (height_ge _))) (mass_nonneg ..)
  · rw [he]
    exact mul_le_mul_of_nonneg_left (mass_cut hA _ _) (factor_nn _ (height_pos _).le)

theorem active (c : Cell) (f : StrongDual ℝ IntegrableSpace)
    (hf : f ∈ design.check c) (x : IntegrableSpace) (hn : f |x| ≠ 0) :
    c = root ∨ ∃ k, level c ∈ levels k := by
  rcases hf with rfl | ⟨he,_⟩ | ⟨k,hk,_⟩
  · exact (hn rfl).elim
  · exact .inl he
  · exact .inr ⟨k,hk⟩

theorem b_active {x : X} {c : Cell} (hn : x.b c ≠ 0) :
    c = root ∨ ∃ k, level c ∈ levels k := by
  by_contra he
  apply hn
  refine le_antisymm (x.b_le c fun f hf => ?_) (x.b_nn _)
  exact (by_contra fun h => he (active _ _ hf _ (ne_of_gt (not_le.mp h))))

theorem root_le {f : StrongDual ℝ IntegrableSpace} (hf : f ∈ design.check root)
    (x : IntegrableSpace) : f |x| ≤ ‖x‖ := by
  rcases hf with rfl | ⟨_,rfl⟩ | ⟨k,hk,_⟩
  · exact norm_nonneg _
  · exact (F8.integral_abs _).le
  · exact ((lt_irrefl 0) (pos_of_level hk)).elim

theorem b_root (x : X) : x.b root = ‖x.val‖ := by
  refine le_antisymm (x.b_le root fun _ hf => root_le hf _) ?_
  simpa only [F8.integral_abs] using x.check_le_b design.first


theorem local_design : design.Local := by
  intro x i hi
  by_contra hn
  rcases b_active hn with rfl | ⟨k,hk⟩
  · have he : x.val = 0 := by
      refine Eq.trans ?_ hi
      apply Lp.ext
      filter_upwards [cut_ae (region_measurable root) x.val] with t ht
      rw [ht, Set.indicator_of_mem (show t ∈ region root by simp [root])]
    exact hn (by rw [b_root,he,norm_zero])
  · have h := upper x hk
    rw [mass,hi,norm_zero,zero_div,mul_zero] at h
    exact hn (le_antisymm h (x.b_nn _))

theorem fixed_bound (c : Cell) : ∃ C : ℝ, ∀ x : X, x.b c ≤ C * ‖x.val‖ := by
  by_cases h : c = root
  · subst c
    exact ⟨1,fun x => by rw [b_root,one_mul]⟩
  by_cases he : ∃ k, level c ∈ levels k
  · obtain ⟨k,hk⟩ := he
    refine ⟨factor k (height k) / Real.sqrt (mesh c.1), fun x => (upper x hk).trans ?_⟩
    rw [mass, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cut_norm _ _) (factor_nn _ (height_pos _).le))
      (Real.sqrt_nonneg _)
  · refine ⟨0,fun x => ?_⟩
    rw [zero_mul]
    exact (by_contra fun hx => he ((b_active (ne_of_gt (not_le.mp hx))).resolve_left h))

theorem regular : design.Regular := by
  intro x _ hx c
  obtain ⟨C,hC⟩ := fixed_bound c
  have ht := hx.const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero (fun i => (x i).b_nn c) (fun i => hC (x i)) ht

end First
end BL.Q8

