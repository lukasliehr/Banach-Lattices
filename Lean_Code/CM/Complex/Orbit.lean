import Lean_Code.CM.Complex.Multiplier

/-! # Phase correction on the closure of the small endpoint -/

open Filter Topology Set
noncomputable section

namespace BL.CM.Phase

open Cx

lemma coord_add (z w : Cx Y) (i) : coord (z+w) i = coord z i + coord w i := rfl
lemma coord_sub (z w : Cx Y) (i) : coord (z-w) i = coord z i - coord w i := rfl

lemma coord_I (z : Cx Y) (i) : coord (Complex.I • z) i = Complex.I * coord z i := by
  apply Complex.ext
  · rw [Complex.I_mul_re, coord, re_I]; rfl
  · rw [Complex.I_mul_im, coord, im_I]; rfl

lemma scalar_add {z w : Cx Y} (hz : Scalar z) (hw : Scalar w) : Scalar (z+w) := by
  change Base.Scalar (project (re Y z) + project (re Y w)) ∧
    Base.Scalar (project (im Y z) + project (im Y w))
  exact ⟨fun h q u => by rw [Base.ax_add, hz.1 h q u, hw.1 h q u, zero_add],
    fun h q u => by rw [Base.ax_add, hz.2 h q u, hw.2 h q u, zero_add]⟩

lemma scalar_I {z : Cx Y} (hz : Scalar z) : Scalar (Complex.I • z) := by
  unfold Scalar
  rw [re_I, im_I]
  refine ⟨fun h q u => ?_,hz.1⟩
  change -Base.ax (project (im Y z)) h q u = 0
  rw [hz.2, neg_zero]

private lemma apply_real {z : Cx Y} (hz : Scalar z) (m : Base.Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) :
    ∃ w, Can inc z w ∧ Scalar w ∧ ∀ i, coord w i = (m i : ℂ) * coord z i := by
  obtain ⟨U,V,hUV,hsc,haux⟩ := multiplier m C hC hm
  refine ⟨extend V z, ⟨extend U,extend V,fun x => Cx.ext fun a => hUV (run x a),rfl⟩,
    ⟨haux _ hz.1,haux _ hz.2⟩, fun i => ?_⟩
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact hsc (re Y z) i
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact hsc (im Y z) i

private lemma apply_complex {z : Cx Y} (hz : Scalar z) (m : Base.Ω → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) :
    ∃ w, Can inc z w ∧ Scalar w ∧ ∀ i, coord w i = m i * coord z i := by
  obtain ⟨u,hu,hs,h1⟩ := apply_real hz (fun i => (m i).re) hC
    (fun i => (Complex.abs_re_le_norm _).trans (hm i))
  obtain ⟨v,hv,ht,h2⟩ := apply_real hz (fun i => (m i).im) hC
    (fun i => (Complex.abs_im_le_norm _).trans (hm i))
  refine ⟨_,hu.add (hv.smul Complex.I),scalar_add hs (scalar_I ht),fun i => ?_⟩
  rw [coord_add, coord_I, h1, h2, ← mul_assoc, ← add_mul, mul_comm Complex.I,
    Complex.re_add_im]

/-- A controlled ratio gives a multiplier on all scalar coordinates.
The remaining auxiliary discrepancy belongs to the small endpoint. -/
theorem of_domination {z w : Cx Y} (hne : z ≠ 0) (hz : Scalar z) (hw : Scalar w)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖coord w i‖ ≤ C * ‖coord z i‖) : Can inc z w := by
  let m (i) := coord w i / coord z i
  have hm (i) : ‖m i‖ ≤ C := by
    by_cases hz' : coord z i = 0
    · simpa [m,hz'] using hC
    rw [show m i = _ from rfl, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz')).mpr (h i)
  obtain ⟨u,hu,hs,h1⟩ := apply_complex hz m hC hm
  have hh : w - u ∈ range (extend inc) := by
    apply from_aux (scalar_sub hw hs)
    intro i
    rw [coord_sub,h1,sub_eq_zero]
    by_cases hz' : coord z i = 0
    · have hwi := h i
      rw [hz', norm_zero, mul_zero] at hwi
      rw [hz', mul_zero, norm_le_zero_iff.mp hwi]
    · exact (div_mul_cancel₀ _ hz').symm
  have hh' := (Can.from_range hne hh).add hu
  rwa [sub_add_cancel] at hh'

def size (z : Cx Y) : Y := |re Y z| + |im Y z|

lemma size_ne {z : Cx Y} (hz : z ≠ 0) : size z ≠ 0 := by
  intro he
  have h (i) : |El.val (re Y z) i| + |El.val (im Y z) i| = 0 :=
    congrArg (fun y => El.val y i) he
  apply hz
  apply eq_parts
  · exact El.ext fun i => abs_nonpos_iff.mp
      ((le_add_of_nonneg_right (abs_nonneg _)).trans_eq (h i))
  · exact El.ext fun i => abs_nonpos_iff.mp
      ((le_add_of_nonneg_left (abs_nonneg _)).trans_eq (h i))

lemma scalar_size {z : Cx Y} (hz : Scalar z) : Scalar (embed Y (size z)) := by
  unfold Scalar
  rw [re_embed, im_embed]
  refine ⟨fun h q u => ?_, fun _ _ _ => rfl⟩
  change |Base.ax (project (re Y z)) h q u| + |Base.ax (project (im Y z)) h q u| = 0
  rw [hz.1,hz.2,abs_zero,zero_add]

lemma coord_size (z : Cx Y) (i) :
    ‖coord (embed Y (size z)) i‖ = |(coord z i).re| + |(coord z i).im| := by
  have he : coord (embed Y (size z)) i =
      ((|(coord z i).re| + |(coord z i).im| : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [coord, re_embed]; rfl
    · rw [coord, im_embed]; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem orbit (z : Cx Y) (hz : z ≠ 0) (hcl : z ∈ closure (range (extend inc))) :
    ∃ s : Y, Can inc z (embed Y s) ∧ Can inc (embed Y s) z := by
  have hs := scalar_closure hcl
  have hsize := scalar_size hs
  have hne : embed Y (size z) ≠ 0 := by
    intro he
    apply size_ne hz
    simpa using congrArg (re Y) he
  refine ⟨size z, of_domination hz hs hsize (C := 2) (by norm_num) ?_,
    of_domination hne hsize hs zero_le_one ?_⟩
  · intro i
    rw [coord_size,two_mul]
    exact add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  · intro i
    rw [coord_size,one_mul]
    exact Complex.norm_le_abs_re_add_abs_im _

end BL.CM.Phase
