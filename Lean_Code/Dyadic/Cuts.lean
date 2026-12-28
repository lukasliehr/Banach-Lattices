import Lean_Code.Dyadic.Space.Chains
import Lean_Code.Dyadic.Tests

/-! # The cut estimates used to transport the dyadic partition -/

open Filter Topology MeasureTheory
open scoped BL
namespace BL.Q3
open Q8 Q8.Spec Q8.Spec.Space

variable {P : Spec}

theorem small_cells (h : P.SquareBound) (ht : UniformTail (oneVector h) (φ P)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i : Cell, N ≤ i.1 →
    ∀ x : P.Space, ‖x‖ ≤ 1 → ‖cut (region_measurable i) x.val‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ,hδ,_,hs⟩ := ht.small_norm (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (mesh_tendsto.eventually_lt_const hδ)
  refine ⟨N,?_⟩
  intro i hi x hx
  let R := P.restrict (region_measurable i)
  let f := (φ P).comp R
  have hr : IsBandProjection R := restrict_band _
  have hf : 0 ≤ f := dual_nonneg_iff.mpr fun y hy => φ_pos _ _ (hr.pos hy)
  have he : f ≤ φ P := fun y hy => φ_mono _ (hr.le hy)
  have hu : f (oneVector h) ≤ δ := by
    change φ P (P.restrict _ (oneVector h)) ≤ _
    rw [φ_eq _ (hr.pos (Spec.unit_nonneg h)), restrict_val, unit_val, cut_norm_eq]
    have eq : (∫ t in region i, ‖oneLp 1 t‖ ∂μI) = μI.real (region i) := by
      calc
        _ = ∫ _ in region i, (1:ℝ) ∂μI := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae (oneLp_ae 1)] with t ht
          rw [ht, norm_one]
        _ = _ := by simp
    rw [eq,show μI.real (region i) = mesh i.1 from region_mass i]
    exact (hN i.1 hi).le
  have hb := f.le_opNorm_of_le (show ‖|x|‖ ≤ 1 by rw [norm_abs_eq_norm]; exact hx)
  rw [mul_one] at hb
  have hv : f |x| = ‖cut (region_measurable i) x.val‖ := by
    change φ P (R |x|) = _
    rw [hr.map_abs,φ_abs]
    rfl
  rw [← hv]
  exact ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans hb)).trans
    ((hs f hf he hu).trans_eq (by ring))


theorem splits_cells (hr : P.Regular) (hl : P.Local) (hc : P.Chain) (i : Cell) :
    Splits P.profile (P.restrict (region_measurable i))
      (ContinuousLinearMap.id ℝ P.Space - P.restrict (region_measurable i)) := by
  intro x y hx hy hx' hy'
  let R := P.restrict (region_measurable i)
  let S := ContinuousLinearMap.id ℝ P.Space - R
  refine ⟨fun _ => inside (region i), fun _ => inside (region i)ᶜ, ?_, ?_,
    fun _ => opposite _⟩
  · have hb := stable hr R x hx hx'
    obtain ⟨B,hB⟩ := hx
    apply supported_masks hl hc ⟨‖R‖*B,fun j => R.le_opNorm_of_le (hB j)⟩ hb
      (fun _ => region i) (fun _ => region_measurable i)
      (fun _ => .inl (region_connected i))
    intro j
    exact (cut_band _).idem _
  · have hb := stable hr S y hy hy'
    obtain ⟨B,hB⟩ := hy
    apply supported_masks hl hc ⟨‖S‖*B,fun j => S.le_opNorm_of_le (hB j)⟩ hb
      (fun _ => (region i)ᶜ) (fun _ => (region_measurable i).compl)
      (fun _ => .inr (by rw [compl_compl]; exact region_connected _))
    intro j
    change cut _ (y j - P.restrict (region_measurable i) (y j)).val =
      (y j - P.restrict (region_measurable i) (y j)).val
    rw [← restrict_compl, restrict_val]
    exact (cut_band _).idem _

theorem cell_commutator (hr : P.Regular) (hl : P.Local) (hc : P.Chain)
    (i : Cell) (T : P.Space →L[ℝ] P.Space) :
    K P.profile ((P.restrict (region_measurable i)).comp T -
      T.comp (P.restrict (region_measurable i))) := by
  apply commutator P.profile (stable hr) _ T _ _ (splits_cells hr hl hc i)
  · exact fun x c => b_mono ((restrict_band _).abs_le x) c
  · intro x c
    rw [← restrict_compl]
    exact b_mono ((restrict_band _).abs_le x) c

end BL.Q3
