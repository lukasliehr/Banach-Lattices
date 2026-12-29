import Lean_Code.CM.Complex.Space

/-! # Real and complex K-functionals on the same pair of endpoints -/

open Filter Topology Set
noncomputable section

namespace BL.CM.Cx

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : X →L[ℝ] Y)

/-- The infimum ranges over the entire complex smaller endpoint. -/
def KC (t : ℝ) (z : Cx Y) : ℝ :=
  sInf (range fun u : Cx X => ‖u‖ + t * ‖z - extend ι u‖)

def SendsC (z w : Cx Y) (U : Cx X →L[ℂ] Cx X) (V : Cx Y →L[ℂ] Cx Y) : Prop :=
  (∀ u, V (extend ι u) = extend ι (U u)) ∧ V z = w

def Can (z w : Cx Y) : Prop := ∃ U V, SendsC ι z w U V

def CalderonC : Prop :=
  ∀ z w : Cx Y, (∀ t : ℝ, 0 < t → KC ι t w ≤ KC ι t z) → Can ι z w

def CostC : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ x y : Y,
    (∀ t : ℝ, 0 < t → KC ι t (embed Y y) = KC ι t (embed Y x)) ∧
    ∀ U V, SendsC ι (embed Y x) (embed Y y) U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖

lemma kc_le {t : ℝ} (ht : 0 < t) (z : Cx Y) (u : Cx X) :
    KC ι t z ≤ ‖u‖ + t * ‖z - extend ι u‖ :=
  k_le ((extend ι).restrictScalars ℝ) ht z u

lemma le_kc {t C : ℝ} (ht : 0 < t) (z : Cx Y)
    (h : ∀ u : Cx X, C ≤ ‖u‖ + t * ‖z - extend ι u‖) : C ≤ KC ι t z :=
  le_k ((extend ι).restrictScalars ℝ) ht z h

lemma k_re {t : ℝ} (ht : 0 < t) (z : Cx Y) : K ι t (re Y z) ≤ KC ι t z := by
  apply le_kc ι ht
  intro u
  apply (k_le ι ht _ (re X u)).trans
  refine add_le_add (re_le _) (mul_le_mul_of_nonneg_left ?_ ht.le)
  simpa only [map_sub,re_extend] using re_le (z - extend ι u)

lemma k_im {t : ℝ} (ht : 0 < t) (z : Cx Y) : K ι t (im Y z) ≤ KC ι t z := by
  apply le_kc ι ht
  intro u
  apply (k_le ι ht _ (im X u)).trans
  refine add_le_add (im_le _) (mul_le_mul_of_nonneg_left ?_ ht.le)
  simpa only [map_sub,im_extend] using im_le (z - extend ι u)

theorem kc_embed {t : ℝ} (ht : 0 < t) (y : Y) : KC ι t (embed Y y) = K ι t y := by
  apply le_antisymm _ (by simpa only [re_embed] using k_re ι ht (embed Y y))
  apply le_k ι ht
  intro u
  simpa only [extend_embed, ← map_sub, embed_norm] using kc_le ι ht (embed Y y) (embed X u)

lemma sends_re {x y : Y} {U : Cx X →L[ℂ] Cx X} {V : Cx Y →L[ℂ] Cx Y}
    (h : SendsC ι (embed Y x) (embed Y y) U V) :
    Sends ι x y (realMap U) (realMap V) := by
  constructor
  · intro u
    change re Y (V (embed Y (ι u))) = ι (re X (U (embed X u)))
    rw [← extend_embed, h.1, re_extend]
  · change re Y (V (embed Y x)) = y
    rw [h.2, re_embed]

theorem transfer_cost (h : ∀ m : ℕ, 1 ≤ m → ∃ x y : Y,
    (∀ t : ℝ, 0 < t → K ι t y = K ι t x) ∧
    ∀ U V, Sends ι x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖) : CostC ι := by
  intro m hm
  obtain ⟨x,y,hk,hb⟩ := h m hm
  refine ⟨x,y,fun t ht => ?_,fun U V hUV => ?_⟩
  · rw [kc_embed ι ht, kc_embed ι ht, hk t ht]
  · exact (hb _ _ (sends_re ι hUV)).trans (max_le_max (realMap_le U) (realMap_le V))

namespace Can

variable {ι} {z w w' u : Cx Y}

lemma add (h : Can ι z w) (h' : Can ι z w') : Can ι z (w + w') := by
  obtain ⟨A,B,h1,h2⟩ := h
  obtain ⟨C,D,h3,h4⟩ := h'
  exact ⟨A+C,B+D,fun x => by simp [h1,h3],by simp [h2,h4]⟩

lemma smul (h : Can ι z w) (c : ℂ) : Can ι z (c • w) := by
  obtain ⟨A,B,h1,h2⟩ := h
  exact ⟨c • A,c • B,fun x => by simp [h1],by simp [h2]⟩

lemma trans (h : Can ι z w) (h' : Can ι w u) : Can ι z u := by
  obtain ⟨A,B,h1,h2⟩ := h
  obtain ⟨C,D,h3,h4⟩ := h'
  exact ⟨C.comp A,D.comp B,fun x => by simp [h1,h3],by simp [h2,h4]⟩

lemma of_real {x y : Y} {U : X →L[ℝ] X} {V : Y →L[ℝ] Y} (h : Sends ι x y U V) :
    Can ι (embed Y x) (embed Y y) :=
  ⟨extend U,extend V,fun u => ext fun a => h.1 (run u a), by rw [extend_embed,h.2]⟩

private lemma unit_form {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (x : Z) (hx : x ≠ 0) : ∃ f : StrongDual ℂ Z, f x = 1 := by
  obtain ⟨g,_,hg⟩ := exists_dual_vector'' ℂ x
  have hn : g x ≠ 0 := by rw [hg]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  exact ⟨(g x)⁻¹ • g, inv_mul_cancel₀ hn⟩

lemma from_range (hz : z ≠ 0) (hw : w ∈ range (extend ι)) : Can ι z w := by
  obtain ⟨a,rfl⟩ := hw
  obtain ⟨f,hf⟩ := unit_form z hz
  exact ⟨(f.comp (extend ι)).smulRight a, f.smulRight (extend ι a),
    fun u => by simp, by simp [hf]⟩

lemma outside (hz : z ∉ closure (range (extend ι))) (w : Cx Y) : Can ι z w := by
  let M := (extend ι).range.topologicalClosure
  let _ : IsClosed (M : Set (Cx Y)) := (extend ι).range.isClosed_topologicalClosure
  have hne : M.mkQL z ≠ 0 := fun h => hz ((Submodule.Quotient.mk_eq_zero M).mp h)
  obtain ⟨f,hf⟩ := unit_form _ hne
  refine ⟨0,(f.comp M.mkQL).smulRight w,?_,?_⟩
  · intro u
    have hu : M.mkQL (extend ι u) = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr
        ((extend ι).range.le_topologicalClosure (mem_range_self u))
    simp [hu]
  · change f (M.mkQL z) • w = w
    rw [hf, one_smul]

lemma bound (h : Can ι z w) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → KC ι t w ≤ C * KC ι t z := by
  obtain ⟨U,V,hUV,rfl⟩ := h
  let C := max 1 (max ‖U‖ ‖V‖)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu : ‖U‖ ≤ C := le_max_of_le_right (le_max_left _ _)
  have hv : ‖V‖ ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C,hc,fun t ht => ?_⟩
  rw [← div_le_iff₀' hc]
  apply le_kc ι ht
  intro u
  rw [div_le_iff₀' hc, mul_add, mul_left_comm C t]
  apply (kc_le ι ht _ (U u)).trans
  rw [← hUV, ← map_sub]
  exact add_le_add (U.le_of_opNorm_le hu u)
    (mul_le_mul_of_nonneg_left (V.le_of_opNorm_le hv _) ht.le)

end Can

def RealCalderon : Prop :=
  ∀ x y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) → ∃ U V, Sends ι x y U V

/-- It suffices to realize a real representative of the same orbit
for every nonzero input in the closure of the small endpoint. -/
theorem of_real_orbits (hn : ‖ι‖ ≤ 1) (hcal : RealCalderon ι)
    (horbit : ∀ z : Cx Y, z ≠ 0 → z ∈ closure (range (extend ι)) →
      ∃ s : Y, Can ι z (embed Y s) ∧ Can ι (embed Y s) z) :
    CalderonC ι := by
  intro z w h
  by_cases hz : z = 0
  · subst z
    have hu : ‖(extend ι).restrictScalars ℝ‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      exact (extend ι).le_of_opNorm_le ((extend_le ι).trans hn) u
    have hw := (k_lower _ hu zero_lt_one w).trans
      ((h _ zero_lt_one).trans (k_le_norm ((extend ι).restrictScalars ℝ) zero_lt_one _))
    have he : w = 0 := norm_le_zero_iff.mp (by simpa using hw)
    subst w
    exact ⟨0,0,by simp [SendsC]⟩
  by_cases hcl : z ∈ closure (range (extend ι))
  · obtain ⟨s,hzs,hsz⟩ := horbit z hz hcl
    obtain ⟨C,hC,hb⟩ := hsz.bound
    have hu (t : ℝ) (ht : 0 < t) : KC ι t w ≤ C * K ι t s := by
      rw [← kc_embed ι ht]
      exact (h _ ht).trans (hb _ ht)
    obtain ⟨_,_,h1⟩ := sends_of_scaled ι hcal hC fun t ht => (k_re ι ht w).trans (hu t ht)
    obtain ⟨_,_,h2⟩ := sends_of_scaled ι hcal hC fun t ht => (k_im ι ht w).trans (hu t ht)
    have hw := (Can.of_real h1).add ((Can.of_real h2).smul Complex.I)
    rw [assemble] at hw
    exact hzs.trans hw
  · exact Can.outside hcl w

end BL.CM.Cx
