import Lean_Code.Dyadic.Z.Defs

/-!
# Lᵖ balls as intersections of positive tests in L¹

The Lᵖ unit ball is closed in L¹ by convergence in measure and Fatou's
inequality. Separating a point from this ball gives a continuous functional
on L¹. Its lattice modulus is still bounded by one on the ball.
-/

open Filter Topology MeasureTheory Set
open scoped BL ENNReal
noncomputable section
namespace BL.Q6
open Q8

def ball (p : ℝ≥0∞) : Set IntegrableSpace := {x | eLpNorm (⇑x) p μI ≤ 1}

def polar (p : ℝ≥0∞) : Set (StrongDual ℝ IntegrableSpace) :=
  {f | Monotone f ∧ ∀ x ∈ ball p, f |x| ≤ 1}

variable {p : ℝ≥0∞}

theorem scaled_norm (a : ℝ) (x : IntegrableSpace) :
    eLpNorm (⇑(a • x)) p μI = ENNReal.ofReal |a| * eLpNorm (⇑x) p μI := by
  rw [eLpNorm_congr_ae (Lp.coeFn_smul a x), eLpNorm_const_smul,
    ← ofReal_norm,Real.norm_eq_abs]

theorem closed_ball (p : ℝ≥0∞) : IsClosed (ball p) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hu)
    (tendstoInMeasure_of_tendsto_Lp hx) (fun n => Lp.aestronglyMeasurable _)

theorem convex_ball (hp : 1 ≤ p) : Convex ℝ (ball p) := by
  intro x hx y hy a b ha hb he
  change eLpNorm (⇑(a • x + b • y)) p μI ≤ 1
  rw [eLpNorm_congr_ae (Lp.coeFn_add _ _)]
  refine (eLpNorm_add_le (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hp).trans ?_
  rw [scaled_norm,scaled_norm,abs_of_nonneg ha,abs_of_nonneg hb]
  refine (add_le_add (mul_le_mul_right hx _) (mul_le_mul_right hy _)).trans ?_
  rw [mul_one,mul_one,← ENNReal.ofReal_add ha hb,he,ENNReal.ofReal_one]

theorem polar_unit (hp : 1 ≤ p) (x : IntegrableSpace) :
    x ∈ ball p ↔ ∀ f ∈ polar p, f |x| ≤ 1 := by
  refine ⟨fun h f hf => hf.2 x h, fun h => ?_⟩
  by_contra hn
  obtain ⟨g,u,hg,hu⟩ := geometric_hahn_banach_closed_point (convex_ball hp) (closed_ball p) hn
  have hp0 : 0 < u := by
    have hzero : (0 : IntegrableSpace) ∈ ball p := by
      change eLpNorm (⇑(0 : IntegrableSpace)) p μI ≤ 1
      rw [eLpNorm_congr_ae (Lp.coeFn_zero ℝ 1 μI)]
      simp
    have hh := hg 0 hzero
    simpa using hh
  have hpol : u⁻¹ • |g| ∈ polar p := by
    refine ⟨fun _ _ he => mul_le_mul_of_nonneg_left
      (dual_mono_iff.mpr (abs_nonneg g) he) (by positivity),?_⟩
    intro y hy
    rw [smul_apply,smul_eq_mul,inv_mul_le_iff₀ hp0,mul_one,dual_abs_apply _ (abs_nonneg y)]
    refine csSup_le ⟨_,0,⟨neg_nonpos.mpr (abs_nonneg y),abs_nonneg y⟩,rfl⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    have hzy : |z| ≤ |y| := abs_le'.mpr ⟨hz.2,neg_le.mp hz.1⟩
    refine (hg z (le_trans (eLpNorm_mono_ae ?_) hy)).le
    filter_upwards [Lp.coeFn_abs z,Lp.coeFn_abs y,(Lp.coeFn_le _ _).mpr hzy] with t hz hy h
    simpa only [Real.norm_eq_abs,hz,hy] using h
  have he := h _ hpol
  rw [smul_apply,smul_eq_mul,inv_mul_le_iff₀ hp0,mul_one] at he
  exact hu.not_ge ((le_abs_self _).trans ((abs_eval_le g x).trans he))


theorem polar_pos (hp : 1 ≤ p) (x : IntegrableSpace) {a : ℝ} (ha : 0 < a) :
    eLpNorm (⇑x) p μI ≤ ENNReal.ofReal a ↔ ∀ f ∈ polar p, f |x| ≤ a := by
  have he : a⁻¹ • x ∈ ball p ↔ eLpNorm (⇑x) p μI ≤ ENNReal.ofReal a := by
    change eLpNorm (⇑(a⁻¹ • x)) p μI ≤ 1 ↔ _
    rw [scaled_norm,abs_of_pos (inv_pos.mpr ha), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
      mul_one]
  have hs : |a⁻¹ • x| = a⁻¹ • |x| := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_abs (a⁻¹ • x),Lp.coeFn_abs x,Lp.coeFn_smul a⁻¹ x,
      Lp.coeFn_smul a⁻¹ |x|] with t ha' hb hc hd
    rw [ha',hc,hd,Pi.smul_apply,Pi.smul_apply,hb,smul_eq_mul,smul_eq_mul,abs_mul,
      abs_of_pos (inv_pos.mpr ha)]
  rw [← he,polar_unit hp,hs]
  simp only [map_smul,smul_eq_mul,inv_mul_le_iff₀ ha,mul_one]

theorem polar_bound (hp : 1 ≤ p) (x : IntegrableSpace) {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm (⇑x) p μI ≤ ENNReal.ofReal a ↔ ∀ f ∈ polar p, f |x| ≤ a := by
  constructor
  · intro hx f hf
    apply le_of_forall_pos_le_add
    intro ε hε
    exact (polar_pos hp x (add_pos_of_nonneg_of_pos ha hε)).mp
      (hx.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le))) f hf
  · intro h
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have ht : 0 < (ε : ℝ) := by exact_mod_cast hε
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add ha ht.le]
    exact (polar_pos hp _ (by positivity)).mpr fun f hf =>
      (h f hf).trans (le_add_of_nonneg_right ht.le)

end BL.Q6
