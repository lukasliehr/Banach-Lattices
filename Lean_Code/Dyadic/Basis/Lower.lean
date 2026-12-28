import Lean_Code.Dyadic.Basis.DualProjection
import Lean_Code.Dyadic.Basis.Perturb
import Lean_Code.Dyadic.Bands.Localize
import Lean_Code.Dyadic.Images.Lower

/-!
# An unconditional basis and the lower square estimate

If the moduli are not uniformly detected by a strictly positive
functional, select and disjointize a subsequence and use a small
perturbation of its projection. The remaining case gives an ℓ² bound
on all finite sums of squared coordinates.
-/

open Filter Topology TopologicalSpace
open scoped BL
noncomputable section

namespace BL.Q6
open BL.Q8

private theorem null_subseq (a : ℕ → ℝ) (hp : ∀ i, 0 < a i)
    (h : ∀ ε > 0, ∃ i, a i < ε) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧ Tendsto (fun n => a (e n)) atTop (𝓝 0) := by
  choose f hf using fun n : ℕ => h ((1/2 : ℝ)^n) (by positivity)
  have ht := squeeze_zero (fun n => (hp (f n)).le) (fun n => (hf n).le)
    summable_geometric_two.tendsto_atTop_zero
  have hh (n : ℕ) : ∃ k : ℕ, n < k ∧ a (f k) < a (f n) :=
    ((eventually_gt_atTop n).and (ht.eventually (gt_mem_nhds (hp _)))).exists
  choose g hg hg' using hh
  let r := fun n : ℕ => g^[n] 0
  have he (n : ℕ) : r (n+1) = g (r n) := Function.iterate_succ_apply' _ _ _
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun n => by rw [he]; exact hg _
  have hd : StrictAnti (fun n => a (f (r n))) := strictAnti_nat_of_succ_lt fun n => by
    rw [he]
    exact hg' _
  exact ⟨f ∘ r,fun _ _ h => hd.injective (congrArg a h),ht.comp hr.tendsto_atTop⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

theorem basis_detected (hr : Reflexive X) (hn : NoDisjointSpan X)
    (b : UnconditionalSchauderBasis ℕ ℝ X) {K : ℝ} (hk : 0 < K)
    (hb : ∀ i, ‖b.coord i‖ ≤ K) {φ : Dual X} (hφ : Q3.StrictPositive φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ φ |b i| := by
  have hp (i) : 0 < φ |b i| := by
    apply hφ.2 _ (lt_of_le_of_ne (abs_nonneg _) _)
    intro he
    have hn' := norm_abs_eq_norm (b i)
    rw [← he,norm_zero] at hn'
    exact (basis_of_schauder b).ne_zero i (norm_eq_zero.mp hn'.symm)
  by_contra! h
  obtain ⟨e,he,ht⟩ := null_subseq (fun i => φ |b i|) hp h
  let ε := fun i : ℕ => (1/4 : ℝ) * (1/2 : ℝ)^i
  obtain ⟨g,B,hg,hB,ho,herr⟩ := Q3.localize_pos hφ hr (fun i => |b (e i)|)
    (fun _ => abs_nonneg _) ht (fun i => ε i / K) (by intro i; unfold ε; positivity)
  let d := e ∘ g
  have hd : Function.Injective d := he.comp hg.injective
  let x := fun i => b (d i)
  let y := fun i => B i (x i)
  let f := fun i => b.coord (d i)
  obtain ⟨P,hP,hspan⟩ := subsequence b d hd
  have hdiag (i) : f i (x i) = 1 := by simp [f,x,b.ortho]
  have hoff (i j) (hij : i ≠ j) : f i (x j) = 0 := by simp [f,x,b.ortho,hd.ne hij]
  have hε : Summable ε := summable_geometric_two.mul_left _
  have htε : ∑' i, ε i < 1 := by
    unfold ε
    rw [tsum_mul_left,tsum_geometric_two]
    norm_num
  have hb' (i) : ‖f i‖ * ‖x i - y i‖ ≤ ε i := by
    apply (mul_le_mul_of_nonneg_right (hb (d i)) (norm_nonneg _)).trans
    rw [mul_comm]
    exact (lt_div_iff₀ hk).mp (herr i (x i) le_rfl) |>.le
  obtain ⟨hy,T,hT,ht'⟩ := perturb x y f hdiag hoff P hP hspan hε htε hb'
  exact hn y hy (fun i j hij => (hB i).disjoint ((hB i).idem _) (ho i j hij _)) T hT ht'

theorem square_bound [SeparableSpace X] (hr : Reflexive X) (hn : NoDisjointSpan X)
    (b : UnconditionalSchauderBasis ℕ ℝ X) {K : ℝ} (hk : 0 < K)
    (hb : ∀ i, ‖b.coord i‖ ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (s : Finset ℕ),
      Real.sqrt (∑ i ∈ s, (b.coord i x)^2) ≤ C * ‖x‖ := by
  obtain ⟨φ,hφ⟩ := Q3.strictPositive_exists hr
  obtain ⟨ε,hε,he⟩ := basis_detected hr hn b hk hb hφ
  obtain ⟨M,hM,hm⟩ := multipliers b
  refine ⟨(2 * ‖φ‖ * M) / ε + 1,by positivity,?_⟩
  intro x s
  have hl := signed_lower b.basis φ hφ.1 hε he s (fun i => b.coord i x) (M * ‖x‖)
    (fun e h => hm s e (fun i _ => h i) x)
  rw [← mul_assoc, mul_comm ε] at hl
  have hh := (le_div_iff₀ hε).mpr hl
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  exact hh.trans (le_add_of_nonneg_right (norm_nonneg _))

end BL.Q6
