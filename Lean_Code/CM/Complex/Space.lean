import Lean_Code.CM.Basic

/-!
# Complexification with the supremum-of-real-parts norm

A vector x + i y is represented by the real-linear map
a ↦ Re(a) x - Im(a) y on ℂ. Precomposition gives complex scalar
multiplication. For closed sublattices of real supremum products this
norm is the ordinary supremum of the complex coordinate moduli.
-/

open Filter Topology Set
noncomputable section

namespace BL.CM

def Cx (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := ℂ →L[ℝ] X

namespace Cx

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance : NormedAddCommGroup (Cx X) := inferInstanceAs (NormedAddCommGroup (ℂ →L[ℝ] X))
instance : NormedSpace ℝ (Cx X) := inferInstanceAs (NormedSpace ℝ (ℂ →L[ℝ] X))
instance [CompleteSpace X] : CompleteSpace (Cx X) := inferInstanceAs (CompleteSpace (ℂ →L[ℝ] X))

def run (z : Cx X) : ℂ →L[ℝ] X := z

@[ext] theorem ext {z w : Cx X} (h : ∀ a, run z a = run w a) : z = w :=
  ContinuousLinearMap.ext h

@[simp] theorem run_zero (a : ℂ) : run (0 : Cx X) a = 0 := rfl
@[simp] theorem run_add (z w : Cx X) (a : ℂ) : run (z+w) a = run z a + run w a := rfl
@[simp] theorem run_sub (z w : Cx X) (a : ℂ) : run (z-w) a = run z a - run w a := rfl
@[simp] theorem run_rsmul (c : ℝ) (z : Cx X) (a : ℂ) : run (c • z) a = c • run z a := rfl

instance : SMul ℂ (Cx X) where
  smul c z := (run z).comp (ContinuousLinearMap.mul ℝ ℂ c)

@[simp] theorem run_smul (c : ℂ) (z : Cx X) (a : ℂ) :
    run (c • z) a = run z (c*a) := rfl

instance : NormedSpace ℂ (Cx X) where
  mul_smul c d z := ext fun a => by simp [mul_comm c d, mul_assoc]
  one_smul z := ext fun a => by simp
  smul_zero c := ext fun a => by simp
  smul_add c z w := ext fun a => by simp
  add_smul c d z := ext fun a => by simp [add_mul]
  zero_smul z := ext fun a => by simp
  norm_smul_le c z := by
    change ‖run (c • z)‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro a
    rw [run_smul]
    have h := (run z).le_opNorm (c*a)
    rw [norm_mul, ← mul_assoc, mul_comm ‖run z‖] at h
    exact h

instance : IsScalarTower ℝ ℂ (Cx X) := IsScalarTower.of_algebraMap_smul fun r z =>
  ext fun a => by
    rw [run_smul, run_rsmul]
    change run z ((r:ℂ)*a) = _
    rw [← Complex.real_smul, map_smul]

def re (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Cx X →L[ℝ] X :=
  ContinuousLinearMap.apply ℝ X (1:ℂ)

def im (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Cx X →L[ℝ] X :=
  ContinuousLinearMap.apply ℝ X (-Complex.I)

lemma re_def (z : Cx X) : re X z = run z 1 := rfl
lemma im_def (z : Cx X) : im X z = run z (-Complex.I) := rfl

lemma re_le (z : Cx X) : ‖re X z‖ ≤ ‖z‖ := by
  simpa only [norm_one, mul_one] using! (run z).le_opNorm 1

lemma im_le (z : Cx X) : ‖im X z‖ ≤ ‖z‖ := by
  simpa only [norm_neg, Complex.norm_I, mul_one] using! (run z).le_opNorm (-Complex.I)

lemma eq_parts {z w : Cx X} (h : re X z = re X w) (k : im X z = im X w) : z = w := by
  rw [re_def, re_def] at h
  rw [im_def, im_def] at k
  apply ext
  intro a
  have he : a.re • (1:ℂ) + (-a.im) • (-Complex.I) = a := by
    simp [Complex.real_smul, Complex.re_add_im]
  rw [← he]
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h, k]

@[simp] lemma re_I (z : Cx X) : re X (Complex.I • z) = -im X z := by
  rw [re_def, run_smul, im_def, map_neg, neg_neg, mul_one]

@[simp] lemma im_I (z : Cx X) : im X (Complex.I • z) = re X z := by
  rw [im_def, run_smul, mul_neg, Complex.I_mul_I, neg_neg, re_def]

def embed (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : X →L[ℝ] Cx X :=
  LinearMap.mkContinuous
    ({toFun := fun x => Complex.reCLM.smulRight x
      map_add' := fun x y => ext fun a => smul_add (Complex.re a) x y
      map_smul' := fun r x => ext fun a => smul_comm (Complex.re a) r x} : X →ₗ[ℝ] Cx X)
    1 fun x => by
      rw [one_mul]
      change ‖Complex.reCLM.smulRight x‖ ≤ _
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro a
      change ‖a.re • x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm a) (norm_nonneg _)

@[simp] lemma run_embed (x : X) (a : ℂ) : run (embed X x) a = a.re • x := rfl

@[simp] lemma re_embed (x : X) : re X (embed X x) = x := by simp [re_def]
@[simp] lemma im_embed (x : X) : im X (embed X x) = 0 := by simp [im_def]

lemma assemble (z : Cx X) : embed X (re X z) + Complex.I • embed X (im X z) = z :=
  eq_parts (by simp) (by simp)

@[simp] lemma embed_norm (x : X) : ‖embed X x‖ = ‖x‖ := by
  refine le_antisymm ?_ (by simpa using re_le (embed X x))
  change ‖run (embed X x)‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  rw [run_embed, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm a) (norm_nonneg _)

/-- Complex linear extension by composition on the output. -/
def extend (T : X →L[ℝ] Y) : Cx X →L[ℂ] Cx Y :=
  LinearMap.mkContinuous
    ({toFun := fun z => T.comp (run z)
      map_add' := fun z w => ext fun a => T.map_add (run z a) (run w a)
      map_smul' := fun _ _ => ext fun _ => rfl} : Cx X →ₗ[ℂ] Cx Y)
    ‖T‖ fun z => T.opNorm_comp_le (run z)

@[simp] lemma run_extend (T : X →L[ℝ] Y) (z : Cx X) (a : ℂ) :
    run (extend T z) a = T (run z a) := rfl

@[simp] lemma re_extend (T : X →L[ℝ] Y) (z : Cx X) :
    re Y (extend T z) = T (re X z) := rfl

@[simp] lemma im_extend (T : X →L[ℝ] Y) (z : Cx X) :
    im Y (extend T z) = T (im X z) := rfl

@[simp] lemma extend_embed (T : X →L[ℝ] Y) (x : X) :
    extend T (embed X x) = embed Y (T x) := ext fun a => by simp

lemma extend_le (T : X →L[ℝ] Y) : ‖extend T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z => T.opNorm_comp_le (run z)

lemma extend_injective {T : X →L[ℝ] Y} (h : Function.Injective T) :
    Function.Injective (extend T) :=
  fun _ _ he => ext fun a => h (congrArg (fun z => run z a) he)

def realMap (T : Cx X →L[ℂ] Cx Y) : X →L[ℝ] Y :=
  (re Y).comp ((T.restrictScalars ℝ).comp (embed X))

lemma realMap_le (T : Cx X →L[ℂ] Cx Y) : ‖realMap T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (re_le (T (embed X x))).trans ((T.le_opNorm _).trans_eq (by rw [embed_norm]))

lemma complex_range (ι : X →L[ℝ] Y) {z : Cx Y} (h : re Y z ∈ range ι) (k : im Y z ∈ range ι) :
    z ∈ range (extend ι) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  exact ⟨embed X x + Complex.I • embed X y, by simpa [hx, hy] using assemble z⟩

end Cx

end BL.CM
