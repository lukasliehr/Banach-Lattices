import Lean_Code.Core.Order
import Lean_Code.Free.Upgrade.Majorant

/-! # Positive columns and convergence on shrinking shells -/
open Filter Topology Set
noncomputable section
namespace BL.RK.Op
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  {I G : Type}


def Pos (T : E →L[ℝ] F) := ∀ x, 0 ≤ x → 0 ≤ T x
def Le (S T : E →L[ℝ] F) := ∀ x, 0 ≤ x → S x ≤ T x
def Reg (T : E →L[ℝ] F) := ∃ U V, Pos U ∧ Pos V ∧ T = U - V

omit [CompleteSpace F] [HasSolidNorm F] [HasSolidNorm E] [PosSMulMono ℝ E]
    [PosSMulMono ℝ F] in
theorem pos_mono {T : E →L[ℝ] F} (h : Pos T) : Monotone T := by
  intro x y he
  simpa only [map_sub,sub_nonneg] using h (y-x) (sub_nonneg.mpr he)

omit [HasSolidNorm E] [PosSMulMono ℝ E] in
theorem pos_abs {T : E →L[ℝ] ℝ} (h : Pos T) (x : E) : |T x| ≤ T |x| := by
  exact abs_le'.mpr ⟨pos_mono h (le_abs_self _), (map_neg T x).symm.le.trans
    (pos_mono h (neg_le_abs _))⟩

omit [CompleteSpace F] [NormedSpace ℝ F] [PosSMulMono ℝ F] in
theorem solid {x y : F} (hx : 0 ≤ x) (h : x ≤ y) : ‖x‖ ≤ ‖y‖ :=
  norm_le_norm_of_abs_le_abs ((abs_of_nonneg hx).le.trans (h.trans (le_abs_self _)))

omit [NormedSpace ℝ F] [PosSMulMono ℝ F] in
theorem dominated {a b : I → F} (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, a i ≤ b i)
    (hb : Summable b) : Summable a := by
  rw [summable_iff_vanishing_norm] at hb ⊢
  intro ε he
  obtain ⟨s,hs⟩ := hb ε he
  exact ⟨s, fun t ht => (solid (Finset.sum_nonneg fun i _ => ha i)
    (Finset.sum_le_sum fun i _ => hl i)).trans_lt (hs t ht)⟩

omit [CompleteSpace F] [HasSolidNorm F] [HasSolidNorm E] [PosSMulMono ℝ E]
    [PosSMulMono ℝ F] [Lattice F] [IsOrderedAddMonoid F] in
theorem sub_ext {T S : E →L[ℝ] F} (h : ∀ x, 0 ≤ x → T x = S x) : T = S := by
  ext x
  rw [← posPart_sub_negPart x, map_sub, map_sub, h _ (posPart_nonneg x), h _ (negPart_nonneg x)]

omit [CompleteSpace F] [HasSolidNorm F] [HasSolidNorm E] [PosSMulMono ℝ E]
    [PosSMulMono ℝ F] [Lattice F] [IsOrderedAddMonoid F] in
theorem series_all (f : I → E →L[ℝ] ℝ) (a : I → F)
    (hs : ∀ x, 0 ≤ x → Summable fun i => f i x • a i) (x : E) :
    Summable fun i => f i x • a i := by
  simpa only [← sub_smul,← map_sub,posPart_sub_negPart] using
    (hs _ (posPart_nonneg x)).sub (hs _ (negPart_nonneg x))

omit [CompleteSpace F] [PosSMulMono ℝ E] in
theorem series_operator (f : I → E →L[ℝ] ℝ) (hf : ∀ i, Pos (f i)) (a : I → F)
    (ha : ∀ i, 0 ≤ a i) (hs : ∀ x, 0 ≤ x → Summable fun i => f i x • a i)
    (D : E →L[ℝ] F)
    (hb : ∀ x, 0 ≤ x → ∀ s : Finset I, ∑ i ∈ s, f i x • a i ≤ D x) :
    ∃ T : E →L[ℝ] F, ∀ x, HasSum (fun i => f i x • a i) (T x) := by
  have hh (x : E) := (series_all f a hs x).hasSum
  let L : E →ₗ[ℝ] F :=
    { toFun := fun x => ∑' i, f i x • a i
      map_add' := fun x y => (hh _).unique (by
        simpa only [map_add,add_smul] using (hh x).add (hh y))
      map_smul' := fun c x => (hh _).unique (by
        simpa only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul] using (hh x).const_smul c) }
  have bound (x : E) : ‖L x‖ ≤ ‖D‖ * ‖x‖ := by
    have hu : |L x| ≤ D |x| := by
      have ht : Tendsto (fun s : Finset I => |∑ i ∈ s, f i x • a i|) atTop (𝓝 |L x|) :=
        by
          have he : Tendsto (fun s : Finset I => ∑ i ∈ s, f i x • a i) atTop (𝓝 (L x)) := hh x
          exact he.sup_nhds he.neg
      refine le_of_tendsto ht (Eventually.of_forall fun s =>
        (BL.abs_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (hb _ (abs_nonneg x) s)))
      apply (BL.F1.Upgrade.abs_smul_le _ _).trans
      rw [abs_of_nonneg (ha i)]
      exact smul_le_smul_of_nonneg_right (pos_abs (hf i) x) (ha i)
    have h := (norm_le_norm_of_abs_le_abs (hu.trans (le_abs_self _))).trans (D.le_opNorm _)
    rwa [norm_abs_eq_norm] at h
  exact ⟨L.mkContinuous _ bound,hh⟩


omit [CompleteSpace F] [NormedSpace ℝ F] [PosSMulMono ℝ F] in
theorem series_limit [DecidableEq I] (p : I) (d : ℕ → I → F) (z : ℕ → F) (y : F)
    (hs : ∀ n, HasSum (d n) (z n))
    (h0 : ∀ n i, 0 ≤ d n i) (hl : ∀ n i, d n i ≤ d 0 i)
    (ht : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 (if i = p then y else 0))) :
    Tendsto z atTop (𝓝 y) := by
  have hh (n) : Tendsto (fun s : Finset I => ∑ i ∈ s, d n i) atTop (𝓝 (z n)) := hs n
  have hu (s : Finset I) (n) : dist (z n) (∑ i ∈ s, d n i) ≤ dist (∑ i ∈ s, d 0 i) (z 0) := by
    rw [dist_eq_norm_sub,dist_eq_norm_sub']
    have hv (k) := (hh k).sub_const (∑ i ∈ s, d k i)
    apply solid
    · refine ge_of_tendsto (hv n) ?_
      filter_upwards [eventually_ge_atTop s] with u hu
      rw [← Finset.sum_sdiff_eq_sub hu]
      exact Finset.sum_nonneg fun _ _ => h0 ..
    · refine le_of_tendsto_of_tendsto (hv n) (hv 0) ?_
      filter_upwards [eventually_ge_atTop s] with u hu
      rw [← Finset.sum_sdiff_eq_sub hu, ← Finset.sum_sdiff_eq_sub hu]
      exact Finset.sum_le_sum fun _ _ => hl ..
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,hp,hs'⟩ := ((eventually_ge_atTop ({p} : Finset I)).and
    (Metric.tendsto_nhds.mp (hh 0) _ (half_pos he))).exists
  have hp' : p ∈ s := Finset.singleton_subset_iff.mp hp
  have ht' : Tendsto (fun n => ∑ i ∈ s, d n i) atTop (𝓝 y) := by
    simpa only [Finset.sum_ite_eq',if_pos hp'] using tendsto_finsetSum s (fun i _ => ht i)
  filter_upwards [Metric.tendsto_nhds.mp ht' _ (half_pos he)] with n hn
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add
    ((hu s n).trans_lt hs') hn).trans_eq (add_halves ε))


omit [PosSMulMono ℝ E] in
theorem smaller_series (f : I → E →L[ℝ] ℝ) (hf : ∀ i, Pos (f i)) (a b : I → F)
    (hb : 0 ≤ b) (hle : b ≤ a) (A : E →L[ℝ] F)
    (hs : ∀ x, 0 ≤ x → HasSum (fun i => f i x • a i) (A x)) :
    ∃ B : E →L[ℝ] F, ∀ x, HasSum (fun i => f i x • b i) (B x) := by
  have hn x (hx : 0 ≤ x) i : 0 ≤ f i x • b i := smul_nonneg (hf i _ hx) (hb i)
  have hl x (hx : 0 ≤ x) i : f i x • b i ≤ f i x • a i :=
    smul_le_smul_of_nonneg_left (hle i) (hf i _ hx)
  refine series_operator f hf b hb
    (fun x hx => dominated (hn x hx) (hl x hx) (hs x hx).summable) A ?_
  intro x hx s
  refine (Finset.sum_le_sum fun i _ => hl x hx i).trans ?_
  exact ((hs x hx).summable.sum_le_tsum s
    (fun i _ => (hn x hx i).trans (hl x hx i))).trans_eq (hs x hx).tsum_eq

end BL.RK.Op
