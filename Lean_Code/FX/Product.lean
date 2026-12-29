import Lean_Code.Dyadic.Bands.Defs

/-! # The Fatou ball condition and dependent bounded products -/

open Filter Topology Set
noncomputable section
namespace BL.FX

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

def PosDir {E : Type*} [NormedAddCommGroup E] [Lattice E] (s : Set E) : Prop :=
  s.Nonempty ∧ DirectedOn (· ≤ ·) s ∧ ∀ x ∈ s, 0 ≤ x

def Ball (E : Type*) [NormedAddCommGroup E] [Lattice E] : Prop :=
  ∀ s : Set E, PosDir s → (∀ x ∈ s, ‖x‖ ≤ 1) → ∃ y, IsLUB s y ∧ 0 ≤ y ∧ ‖y‖ ≤ 1

omit [NormedSpace ℝ E] [PosSMulMono ℝ E] in
theorem norm_mono {x y : E} (hx : 0 ≤ x) (h : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  apply norm_le_norm_of_abs_le_abs
  rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)]

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
theorem Ball.lub (hb : Ball E) (s : Set E) (hs : PosDir s) (b : ℝ)
    (hu : ∀ x ∈ s, ‖x‖ ≤ b) : ∃ y, IsLUB s y ∧ ‖y‖ ≤ b := by
  obtain ⟨x₀,h₀⟩ := hs.1
  rcases ((norm_nonneg _).trans (hu x₀ h₀)).eq_or_lt with he|hp
  · have hzero (x) (hx : x ∈ s) : x = 0 := norm_le_zero_iff.mp ((hu x hx).trans he.ge)
    refine ⟨0,⟨fun x hx => (hzero x hx).le,fun z hz => ?_⟩,by rw [norm_zero,he]⟩
    exact (hzero x₀ h₀).ge.trans (hz h₀)
  let f : E → E := fun x => b⁻¹ • x
  have hm : Monotone f := fun _ _ h => smul_le_smul_of_nonneg_left h (by positivity)
  have ht : PosDir (f '' s) := by
    refine ⟨hs.1.image _, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hxz,hyz⟩ := hs.2.1 x hx y hy
      exact ⟨_,⟨z,hz,rfl⟩,hm hxz,hm hyz⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact smul_nonneg (inv_nonneg.mpr hp.le) (hs.2.2 x hx)
  obtain ⟨y,hy,_,hn⟩ := hb _ ht (by
    rintro _ ⟨x,hx,rfl⟩
    rw [show f x = b⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (inv_mul_le_iff₀ hp).mpr (by simpa using hu x hx))
  refine ⟨b • y,⟨?_,?_⟩,?_⟩
  · intro x hx
    have hu' : b⁻¹ • x ≤ y := hy.1 ⟨x,hx,rfl⟩
    simpa [hp.ne'] using smul_le_smul_of_nonneg_left hu' hp.le
  · intro z hz
    have hle : y ≤ b⁻¹ • z := by
      apply hy.2
      rintro _ ⟨x,hx,rfl⟩
      exact hm (hz hx)
    simpa [hp.ne'] using smul_le_smul_of_nonneg_left hle hp.le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hn

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
theorem Ball.levi (hb : Ball E) (s : Set E) (hs : PosDir s)
    (hu : BddAbove ((fun x : E => ‖x‖) '' s)) : ∃ y, IsLUB s y := by
  obtain ⟨b,hb'⟩ := hu
  obtain ⟨y,hy,_⟩ := hb.lub s hs b (fun x hx => hb' ⟨x,hx,rfl⟩)
  exact ⟨y,hy⟩

theorem Ball.fatou (hb : Ball E) (s : Set E) (hs : PosDir s) (y : E)
    (hy : IsLUB s y) : IsLUB ((fun x : E => ‖x‖) '' s) ‖y‖ := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact norm_mono (hs.2.2 x hx) (hy.1 hx)
  · intro b h
    obtain ⟨z,hz,he⟩ := hb.lub s hs b (fun x hx => h ⟨x,hx,rfl⟩)
    rwa [hy.unique hz]

end Basic

def Bnd {I : Type} (G : I → Type) [∀ i, NormedAddCommGroup (G i)] := ↥(lp G ⊤)

namespace Bnd
variable {I : Type} {G : I → Type} [∀ i, NormedAddCommGroup (G i)]

instance : NormedAddCommGroup (Bnd G) := inferInstanceAs (NormedAddCommGroup ↥(lp G ⊤))
instance [∀ i, NormedSpace ℝ (G i)] : NormedSpace ℝ (Bnd G) :=
  inferInstanceAs (NormedSpace ℝ ↥(lp G ⊤))
instance [∀ i, CompleteSpace (G i)] : CompleteSpace (Bnd G) :=
  inferInstanceAs (CompleteSpace ↥(lp G ⊤))

def get (x : Bnd G) : ∀ i, G i := (show ↥(lp G ⊤) from x)

@[ext] theorem ext {x y : Bnd G} (h : ∀ i, x.get i = y.get i) : x = y :=
  lp.ext (funext h)

def ofBound (x : ∀ i, G i) (b : ℝ) (h : ∀ i, ‖x i‖ ≤ b) : Bnd G :=
  (show ↥(lp G ⊤) from ⟨x,memℓp_infty ⟨b,by rintro _ ⟨i,rfl⟩; exact h i⟩⟩)

@[simp] theorem get_ofBound (x : ∀ i, G i) (b h i) : (ofBound x b h).get i = x i := rfl
@[simp] theorem get_zero (i : I) : (0 : Bnd G).get i = 0 := rfl
@[simp] theorem get_add (x y : Bnd G) (i : I) : (x+y).get i = x.get i + y.get i := rfl
@[simp] theorem get_sub (x y : Bnd G) (i : I) : (x-y).get i = x.get i - y.get i := rfl
@[simp] theorem get_neg (x : Bnd G) (i : I) : (-x).get i = -x.get i := rfl
@[simp] theorem get_smul [∀ i, NormedSpace ℝ (G i)] (a : ℝ) (x : Bnd G) (i : I) :
    (a • x).get i = a • x.get i := rfl

theorem norm_get (x : Bnd G) (i : I) : ‖x.get i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (show ↥(lp G ⊤) from x) i

theorem norm_le {x : Bnd G} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖x.get i‖ ≤ b) : ‖x‖ ≤ b :=
  Real.iSup_le h hb

section Maps
variable [∀ i, NormedSpace ℝ (G i)]

def read (G : I → Type) [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    (i : I) : Bnd G →L[ℝ] G i := lp.evalCLM ℝ G ⊤ i

noncomputable def ins (G : I → Type) [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)] (i : I) : G i →L[ℝ] Bnd G := by
  classical
  exact lp.singleContinuousLinearMap ℝ G ⊤ i

@[simp] theorem read_apply (i : I) (x : Bnd G) : read G i x = x.get i := rfl

@[simp] theorem get_ins (i : I) (x : G i) : (ins G i x).get i = x := by
  classical
  exact lp.single_apply_self (E := G) ⊤ i x

theorem get_ins_ne (i : I) (x : G i) {j : I} (h : j ≠ i) : (ins G i x).get j = 0 := by
  classical
  exact lp.single_apply_ne (E := G) ⊤ i x h

@[simp] theorem norm_ins (i : I) (x : G i) : ‖ins G i x‖ = ‖x‖ := by
  classical
  exact lp.norm_single (E := G) ENNReal.zero_lt_top i x

end Maps

variable [∀ i, Lattice (G i)] [∀ i, IsOrderedAddMonoid (G i)] [∀ i, HasSolidNorm (G i)]

instance : Lattice (Bnd G) where
  le x y := ∀ i, x.get i ≤ y.get i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k i := (h i).trans (k i)
  le_antisymm _ _ h k := ext fun i => le_antisymm (h i) (k i)
  sup x y := ofBound (fun i => x.get i ⊔ y.get i) (‖x‖ + ‖y‖)
    (fun i => (norm_sup_le_add ..).trans (add_le_add (x.norm_get i) (y.norm_get i)))
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k i := sup_le (h i) (k i)
  inf x y := ofBound (fun i => x.get i ⊓ y.get i) (‖x‖ + ‖y‖)
    (fun i => (norm_inf_le_add ..).trans (add_le_add (x.norm_get i) (y.norm_get i)))
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k i := le_inf (h i) (k i)

instance : IsOrderedAddMonoid (Bnd G) where
  add_le_add_left _ _ h z i := add_le_add_left (h i) (z.get i)

instance [∀ i, NormedSpace ℝ (G i)] [∀ i, PosSMulMono ℝ (G i)] :
    PosSMulMono ℝ (Bnd G) where
  smul_le_smul_of_nonneg_left _ ha _ _ h i := smul_le_smul_of_nonneg_left (h i) ha

theorem le_iff {x y : Bnd G} : x ≤ y ↔ ∀ i, x.get i ≤ y.get i := Iff.rfl
@[simp] theorem get_abs (x : Bnd G) (i) : (|x|).get i = |x.get i| := rfl
@[simp] theorem get_inf (x y : Bnd G) (i) : (x ⊓ y).get i = x.get i ⊓ y.get i := rfl

instance : HasSolidNorm (Bnd G) where
  solid _ y h := norm_le (norm_nonneg _) fun i =>
    (norm_le_norm_of_abs_le_abs (le_iff.mp h i)).trans (y.norm_get i)

theorem dc (hd : ∀ i, BL.IsDedekindComplete (G i)) : BL.IsDedekindComplete (Bnd G) := by
  rintro s ⟨a,ha⟩ ⟨b,hb⟩
  have H (i : I) := hd i ((fun x : Bnd G => x.get i) '' s)
    ⟨_,a,ha,rfl⟩ ⟨b.get i,by
      rintro _ ⟨x,hx,rfl⟩
      exact le_iff.mp (hb hx) i⟩
  choose y hy using H
  have bd (i) : ‖y i‖ ≤ ‖a‖ + ‖b‖ := by
    have hu : y i ≤ b.get i := (hy i).2 (by
      rintro _ ⟨x,hx,rfl⟩
      exact le_iff.mp (hb hx) i)
    have hl : a.get i ≤ y i := (hy i).1 ⟨a,ha,rfl⟩
    have hp : |y i| ≤ |a.get i| + |b.get i| := abs_le'.mpr
      ⟨hu.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))),
        (neg_le_neg hl).trans ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))⟩
    refine (norm_le_norm_of_abs_le_abs (hp.trans (le_abs_self _))).trans
      ((norm_add_le ..).trans ?_)
    rw [norm_abs_eq_norm,norm_abs_eq_norm]
    exact add_le_add (a.norm_get _) (b.norm_get _)
  refine ⟨ofBound y _ bd,⟨?_,?_⟩⟩
  · intro x hx
    exact le_iff.mpr fun i => (hy i).1 ⟨x,hx,rfl⟩
  · intro z hz
    refine le_iff.mpr fun i => (hy i).2 ?_
    rintro _ ⟨x,hx,rfl⟩
    exact le_iff.mp (hz hx) i

theorem ball (hd : ∀ i, Ball (G i)) : Ball (Bnd G) := by
  intro s hs hn
  let T (i : I) := (fun x : Bnd G => x.get i) '' s
  have H (i : I) : PosDir (T i) := by
    refine ⟨hs.1.image _, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hxz,hyz⟩ := hs.2.1 x hx y hy
      exact ⟨_,⟨z,hz,rfl⟩,le_iff.mp hxz i,le_iff.mp hyz i⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact le_iff.mp (hs.2.2 x hx) i
  have hu (i : I) := hd i (T i) (H i) (by
    rintro _ ⟨x,hx,rfl⟩
    exact (x.norm_get _).trans (hn x hx))
  choose y hy hp hb using hu
  refine ⟨ofBound y 1 hb,⟨?_,?_⟩,le_iff.mpr hp,norm_le zero_le_one hb⟩
  · intro x hx
    exact le_iff.mpr fun i => (hy i).1 ⟨x,hx,rfl⟩
  · intro z hz
    refine le_iff.mpr fun i => (hy i).2 ?_
    rintro _ ⟨x,hx,rfl⟩
    exact le_iff.mp (hz hx) i

theorem weak_unit (e : ∀ i, G i) (he : ∀ i, BL.Q3.WeakUnit (e i))
    (hb : ∀ i, ‖e i‖ ≤ 1) : BL.Q3.WeakUnit (ofBound e 1 hb) := by
  refine ⟨le_iff.mpr (fun i => (he i).1),?_⟩
  intro x hx
  apply ext
  intro i
  apply (he i).2
  exact congrArg (fun y : Bnd G => y.get i) hx

end Bnd
end BL.FX
