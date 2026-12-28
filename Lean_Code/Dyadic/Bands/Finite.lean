import Lean_Code.Dyadic.Bands.Projections
import Lean_Code.Dyadic.Cuts
import Lean_Code.Dyadic.Main
import Lean_Code.Dyadic.Inessential
import Lean_Code.Dyadic.Mass.Integrals
import Lean_Code.Dyadic.Basis.Perturb

/-! # The atomic bands of a transported order form a finite family -/

open Filter Topology MeasureTheory Finset
open scoped BL
noncomputable section

namespace BL.Q3
open Q8 Q8.Spec Q8.Spec.Space
variable {P : Spec}

theorem integral_strict (P : Spec) : StrictPositive (φ P) := by
  refine ⟨φ_mono P,?_⟩
  intro x hx
  rw [φ_eq _ hx.le]
  exact norm_pos_iff.mpr (fun h => hx.ne' (Space.ext h))

private theorem approximate_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (x : E) (hfix : A (A x) = A x)
    (hsmall : 4 * ‖A x‖ ≤ ‖x‖) (d : ℝ) :
    ‖A x‖ ≤ 2 * ‖A x - d • x‖ := by
  have h₁ := norm_le_norm_sub_add (d • x) (A x)
  rw [norm_sub_rev,norm_smul] at h₁
  have h₂ := hA (A x - d • x)
  rw [map_sub,map_smul,hfix] at h₂
  have h₃ := norm_le_norm_sub_add (A x) (d • A x)
  rw [norm_smul] at h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hsmall (norm_nonneg d),
    norm_nonneg (A x - d • x)]

/-- A sequence of unit vectors that asymptotically lies on eigenlines
for every dyadic restriction in L¹ must be null in L¹. -/
theorem atomic_decay (h : P.SquareBound) (ht : UniformTail (oneVector h) (φ P))
    (x : ℕ → P.Space) (hx : ∀ n, ‖x n‖ = 1)
    (he : ∀ i : Cell, ∃ d : ℕ → ℝ, Tendsto
      (fun n => ‖cut (region_measurable i) (x n).val - d n • (x n).val‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(x n).val‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := small_cells h ht (ε/4) (by positivity)
  let A (i : Node N) := cut (region_measurable ⟨N,i⟩)
  choose d hd using fun i : Node N => he ⟨N,i⟩
  have hs : Tendsto (fun n => ∑ i : Node N, 2 * ‖A i (x n).val - d i n • (x n).val‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero,sum_const_zero] using tendsto_finsetSum univ
      (fun i _ => (hd i).const_mul 2)
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  by_contra! hle
  have heq : ‖(x n).val‖ = ∑ i : Node N, ‖A i (x n).val‖ := by
    simp only [A,cut_norm_eq_integral]
    rw [integral_regions N (L1.integrable_coeFn (x n).val).norm,L1.norm_eq_integral_norm]
  apply hn.not_ge
  refine hle.trans (heq.le.trans (sum_le_sum ?_))
  intro i _
  have hu : ‖A i (x n).val‖ ≤ ε/4 := hN _ le_rfl _ (hx _).le
  exact approximate_eigenvector (cut_norm _) _ ((cut_band _).idem _) (by linarith) _

/-- Localization plus a summable perturbation would give a complemented
disjoint sequence. -/
theorem not_complemented (hr : Reflexive P.Space) (hno : NoDisjointSpan P.Space)
    (z : ℕ → P.Space) (f : ℕ → StrongDual ℝ P.Space)
    (hd : ∀ i, f i (z i) = 1) (ho : ∀ i j, i ≠ j → f i (z j) = 0)
    {C : ℝ} (hb : ∀ i, ‖f i‖ ≤ C)
    (hsub : ∀ g : ℕ → ℕ, StrictMono g → ∃ Q : P.Space →L[ℝ] P.Space,
      (∀ i, Q (z (g i)) = z (g i)) ∧ ∀ x,
        Q x ∈ (Submodule.span ℝ (Set.range (z ∘ g))).topologicalClosure)
    (ht : Tendsto (fun i => ‖(z i).val‖) atTop (𝓝 0)) : False := by
  let ε (i : ℕ) := (1/4:ℝ) * (1/2:ℝ)^i
  let δ (i : ℕ) := ε i / (C+1)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have hn : Tendsto (fun i => φ P |z i|) atTop (𝓝 0) := by simpa only [φ_abs] using ht
  obtain ⟨g,B,hg,hB,hdis,hsmall⟩ := localize_pos (integral_strict P) hr (fun i => |z i|)
    (fun _ => abs_nonneg _) hn δ (fun i => by unfold δ ε; positivity)
  obtain ⟨Q,hfix,hspan⟩ := hsub g hg
  let y (i) := B i (z (g i))
  have hs : Summable ε := summable_geometric_two.mul_left _
  have hu : ∑' i, ε i < 1 := by unfold ε; rw [tsum_mul_left,tsum_geometric_two]; norm_num
  have her (i) : ‖(f ∘ g) i‖ * ‖(z ∘ g) i - y i‖ ≤ ε i := by
    have hh := hsmall i (z (g i)) le_rfl
    change ‖z (g i) - y i‖ < ε i / (C+1) at hh
    have hv := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hh
    exact (mul_le_mul_of_nonneg_right (hb (g i)) (norm_nonneg (z (g i) - y i))).trans
      (by linarith [norm_nonneg (z (g i) - y i)])
  obtain ⟨hne,T,ht',ht''⟩ := perturb (z ∘ g) y (f ∘ g) (fun _ => hd _)
    (fun i j h => ho _ _ (hg.injective.ne h)) Q hfix hspan hs hu her
  exact hno y hne (fun i j hij => (hB i).disjoint ((hB i).idem _) (hdis i j hij _))
    T ht' ht''

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]

theorem atoms (h : P.SquareBound) (hr : P.Regular) (hl : P.Local) (hc : P.Chain)
    (ht : UniformTail (oneVector h) (φ P)) (hw : WeakTest P.profile)
    (U : P.Space ≃L[ℝ] Y) (hy : Reflexive Y) : (atomicBands Y).Finite := by
  by_contra hinf
  obtain ⟨z,f,hz,hwz,hd,ho,hb,hsub,heig⟩ := atomic_sequence hy U hinf
  obtain ⟨_,_,_,hrx,hno⟩ := solution h hr hl hc ht
  apply not_complemented hrx hno z f hd ho hb hsub
  apply atomic_decay h ht z hz
  obtain ⟨D,_,hcen,hdiag⟩ := diagonal hy P.profile U
  intro i
  let T := P.restrict (region_measurable i)
  let A := D (transport U.symm T)
  let F := T - transport U A
  have hf : K P.profile F := hdiag T (fun _ _ => cell_commutator hr hl hc i _)
  have hu : CoordNull P.profile (F ∘ z) := hw F hf z ⟨1,fun j => (hz j).le⟩ hwz
  have hval := val_null _ ⟨‖F‖ * 1,fun j => F.le_opNorm_of_le (hz j).le⟩ hu
  choose d he using heig A (hcen _)
  refine ⟨d,?_⟩
  simpa only [Function.comp_apply,F,sub_apply,he,val_sub,val_smul,T,restrict_val] using hval

end BL.Q3
