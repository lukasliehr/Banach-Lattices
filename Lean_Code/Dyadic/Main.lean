import Lean_Code.Dyadic.X.Chain
import Lean_Code.Dyadic.Partition.Obstruction
import Lean_Code.Dyadic.Statements

/-! # Q8. A reflexive function lattice with no complemented disjoint span -/

open Filter Topology MeasureTheory
open scoped BL
namespace BL.Q8
open Spec Spec.Space

theorem tall_part {P : Spec} (h : P.SquareBound) (x : P.Space)
    (hx : 0 ≤ x) (hx' : ‖x‖ ≤ 1) (r : ℝ) (hr : 0 < r) :
    ∃ (A : Set unitInterval) (hA : MeasurableSet A), μI.real A ≤ 2/r ∧
      φ P ((x - r • oneVector h)⁺) ≤ ‖cut hA x.val‖ := by
  let A := {t | r ≤ x.val t}
  have hm : MeasurableSet A := measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable
  have hn : ∀ᵐ t ∂μI, 0 ≤ x.val t := by
    filter_upwards [(Lp.coeFn_le (0 : IntegrableSpace) x.val).mpr hx,
      Lp.coeFn_zero ℝ 1 μI] with t ht he
    rwa [he] at ht
  refine ⟨A,hm,?_,?_⟩
  · have hb := mul_meas_ge_le_integral_of_nonneg hn (L1.integrable_coeFn x.val) r
    rw [← F8.integral_apply, ← show φ P x = F8.integral μI x.val from rfl, φ_eq _ hx] at hb
    rw [le_div_iff₀ hr,mul_comm]
    exact hb.trans (x.val_le.trans (by linarith))
  · rw [φ_eq _ (posPart_nonneg _),val_posPart,val_sub,val_smul,unit_val]
    refine norm_le_norm_of_abs_le_abs ?_
    rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg ((cut_band hm).pos (show 0 ≤ x.val from hx))]
    refine sup_le ?_ ((cut_band hm).pos (show 0 ≤ x.val from hx))
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_sub x.val (r • oneLp 1),
      Lp.coeFn_smul r (oneLp 1), oneLp_ae 1, cut_ae hm x.val] with t hs ht ho hc
    rw [hs,Pi.sub_apply,ht,Pi.smul_apply,ho,smul_eq_mul,mul_one,hc]
    by_cases hmem : t ∈ A
    · rw [Set.indicator_of_mem hmem]
      exact sub_le_self _ hr.le
    · rw [Set.indicator_of_notMem hmem]
      exact sub_nonpos.mpr (le_of_not_ge hmem)

theorem solution {P : Spec} (h : P.SquareBound) (hr : P.Regular) (hl : P.Local)
    (hc : P.Chain) (ht : UniformTail (oneVector h) (φ P)) :
    FunctionLattice P.Space ∧ TopologicalSpace.SeparableSpace P.Space ∧
    ¬FiniteDimensional ℝ P.Space ∧ Reflexive P.Space ∧ NoDisjointSpan P.Space := by
  refine ⟨⟨toL1 P, val_injective P, fun _ => rfl, val_ideal P, oneVector h, unit_val h⟩,
    separable h hr, infinite h, reflexive_space h hr ht, ?_⟩
  apply noProjection (toL1 P) (val_injective P) (fun _ => rfl) (val_ideal P)
    (small_cuts hr) _ (cut_separated hr hl hc)
  exact disjoint_null_of_tail _ (Spec.unit_nonneg h) φ_abs ht


namespace First
open Stage

theorem tail_at (k : ℕ) (x : X) (hx : 0 ≤ x) (hx' : ‖x‖ ≤ 1) :
    φ design ((x - M k • oneVector square)⁺) ≤ 2 / height k := by
  obtain ⟨A,hA,h,he⟩ := tall_part square x hx hx' _ (M_pos k)
  have heq : 2 / M k = limit k * mesh (stop k) := by
    unfold M cutoff
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (by norm_num)]
  rw [heq] at h
  refine he.trans ((le_div_iff₀ (height_pos k)).mpr ?_)
  rw [mul_comm]
  exact (small_cut x k hA h).trans (by linarith)

theorem tail : UniformTail (oneVector square) (φ design) := by
  intro ε hε
  obtain ⟨k,hk⟩ := (height_tendsto.eventually (eventually_ge_atTop (2/ε))).exists
  have he : 2 / height k ≤ ε := (div_le_iff₀ (height_pos _)).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hk)
  exact ⟨M k,(M_pos k).le,fun x hx hx' => (tail_at _ x hx hx').trans he⟩

theorem properties :
    FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Reflexive X ∧ NoDisjointSpan X :=
  solution square regular local_design chain tail

end First

theorem main :
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
    (_ : Lattice X) (_ : IsOrderedAddMonoid X) (_ : PosSMulMono ℝ X) (_ : HasSolidNorm X),
    Q8.FunctionLattice X ∧ TopologicalSpace.SeparableSpace X ∧
    ¬FiniteDimensional ℝ X ∧ Q8.Reflexive X ∧ Q8.NoDisjointSpan X :=
  ⟨First.X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, First.properties⟩

end BL.Q8
