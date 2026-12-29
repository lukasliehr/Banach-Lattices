import Lean_Code.CM.General.Complete

/-! # Separation of the sum seminorm for two lattice ideals

The target W carries no topology. The ideal condition is stated for the
algebraic images, so the topology of each Banach lattice is its own.
-/

open Filter Topology Set
noncomputable section
namespace BL.CM

variable {A B W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [AddCommGroup W] [Module ℝ W]

/-- Algebraic sum in W and its two canonical maps. -/
abbrev SumCarrier (i : A →ₗ[ℝ] W) (j : B →ₗ[ℝ] W) := ↥(i.range ⊔ j.range)

def sumLeft (i : A →ₗ[ℝ] W) (j : B →ₗ[ℝ] W) : A →ₗ[ℝ] SumCarrier i j :=
  i.codRestrict _ (fun a => (show i.range ≤ i.range ⊔ j.range from le_sup_left) (mem_range_self a))

def sumRight (i : A →ₗ[ℝ] W) (j : B →ₗ[ℝ] W) : B →ₗ[ℝ] SumCarrier i j :=
  j.codRestrict _ (fun b => (show j.range ≤ i.range ⊔ j.range from le_sup_right) (mem_range_self b))

theorem spans_sum (i : A →ₗ[ℝ] W) (j : B →ₗ[ℝ] W) :
    SpansSum (sumLeft i j) (sumRight i j) := by
  intro x
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := Submodule.mem_sup.mp x.property
  exact ⟨a,b,Subtype.ext he⟩

theorem k_sum (i : A →ₗ[ℝ] W) (j : B →ₗ[ℝ] W) (t : ℝ) (x : SumCarrier i j) :
    KGeneral (sumLeft i j) (sumRight i j) t x = KGeneral i j t x.val := by
  unfold KGeneral
  congr 1
  ext c
  constructor
  · rintro ⟨a,b,h,hc⟩
    exact ⟨a,b,congrArg Subtype.val h,hc⟩
  · rintro ⟨a,b,h,hc⟩
    exact ⟨a,b,Subtype.ext h,hc⟩

variable [Lattice A] [Lattice B] [Lattice W]

/-- An induced order and a solid image in a common vector lattice. -/
structure IdealEmbedding (i : A →ₗ[ℝ] W) : Prop where
  order : ∀ a b, i a ≤ i b ↔ a ≤ b
  solid : ∀ {w : W} {a : A}, |w| ≤ |i a| → ∃ b, i b = w

namespace IdealEmbedding

variable {i : A →ₗ[ℝ] W} {j : B →ₗ[ℝ] W}

theorem injective (hi : IdealEmbedding i) : Function.Injective i :=
  fun x y h => le_antisymm ((hi.order x y).mp h.le) ((hi.order y x).mp h.ge)

theorem modulus [IsOrderedAddMonoid W] (hi : IdealEmbedding i) (x : A) : i |x| = |i x| := by
  have h : |i x| ≤ i |x| := by
    rw [abs_le',← map_neg]
    exact ⟨(hi.order ..).mpr (le_abs_self _),(hi.order ..).mpr (neg_le_abs _)⟩
  obtain ⟨y,hy⟩ := hi.solid (w := |i x|) (a := |x|) (by
    rw [abs_abs]
    exact h.trans (le_abs_self _))
  have hl : |x| ≤ y := by
    rw [abs_le',← hi.order,← hi.order,hy,map_neg]
    exact ⟨le_abs_self _,neg_le_abs _⟩
  exact le_antisymm (((hi.order ..).mpr hl).trans_eq hy) h

variable [IsOrderedAddMonoid A] [HasSolidNorm A] [CompleteSpace A]
    [HasSolidNorm B] [IsOrderedAddMonoid W]

private theorem tiny (hi : IdealEmbedding i) (hj : IdealEmbedding j)
    (z : SumCarrier i j) (hz : KGeneral (sumLeft i j) (sumRight i j) 1 z = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : A, i a = z.val ∧ ‖a‖ ≤ δ := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  let g (n : ℕ) := (δ/2) * r^n
  have hg : HasSum g δ := by
    have hu := (hasSum_geometric_of_lt_one hr.le hr').mul_left (δ/2)
    rwa [show δ/2 * (1-r)⁻¹ = δ from by unfold r; ring] at hu
  have H (n : ℕ) : ∃ a b, i a + j b = z.val ∧ ‖a‖ + ‖b‖ < g n := by
    obtain ⟨a,b,he,h⟩ := General.approx (spans_sum i j) (x := z) (t := 1) (c := g n)
      (by rw [hz]; unfold g; positivity)
    rw [one_mul] at h
    exact ⟨a,b,congrArg Subtype.val he,h⟩
  choose a b he hb using H
  have ha (n : ℕ) : ‖|a n|‖ ≤ g n := by
    rw [norm_abs_eq_norm]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hb n).le
  have hsum : Summable (fun n => ‖|a n|‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha hg.summable
  have hs : Summable (fun n => |a n|) := Summable.of_norm_bounded hg.summable ha
  let c := ∑' n, |a n|
  have hc : ‖c‖ ≤ δ := (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum ha hg.summable).trans_eq hg.tsum_eq)
  have hc' (n) : |i (a n)| ≤ i c := by
    rw [← hi.modulus,hi.order]
    exact hs.le_tsum n (fun _ _ => abs_nonneg _)
  let w := (|z.val| - i c) ⊔ 0
  have hw (n) : |w| ≤ |j (b n)| := by
    rw [abs_of_nonneg (show 0 ≤ w from le_sup_right)]
    refine sup_le (sub_le_iff_le_add'.mpr ?_) (abs_nonneg _)
    rw [← he n]
    exact (abs_add_le ..).trans (add_le_add (hc' n) le_rfl)
  obtain ⟨v,hv⟩ := hj.solid (hw 0)
  have hvl (n) : ‖v‖ ≤ g n := by
    have hl : |v| ≤ |b n| := (hj.order ..).mp (by
      rw [hj.modulus,hj.modulus,hv]
      exact hw n)
    exact (norm_le_norm_of_abs_le_abs hl).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb n).le)
  have h0 : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul (δ/2)
  have hzero := norm_le_zero_iff.mp (ge_of_tendsto h0 (Eventually.of_forall hvl))
  rw [hzero,map_zero] at hv
  have hzc : |z.val| ≤ i c :=
    sub_nonpos.mp ((show |z.val| - i c ≤ w from le_sup_left).trans hv.ge)
  obtain ⟨u,hu⟩ := hi.solid (hzc.trans (le_abs_self _))
  refine ⟨u,hu,(norm_le_norm_of_abs_le_abs ?_).trans hc⟩
  apply (hi.order ..).mp
  rw [hi.modulus,hi.modulus,hu]
  exact hzc.trans (le_abs_self _)

theorem separate (hi : IdealEmbedding i) (hj : IdealEmbedding j)
    (z : SumCarrier i j) (hz : KGeneral (sumLeft i j) (sumRight i j) 1 z = 0) : z = 0 := by
  obtain ⟨a,ha,_⟩ := hi.tiny hj z hz 1 zero_lt_one
  have h : ‖a‖ ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨b,hb,hb'⟩ := hi.tiny hj z hz δ hδ
    rw [zero_add,hi.injective (ha.trans hb.symm)]
    exact hb'
  apply Subtype.ext
  rw [← ha,norm_le_zero_iff.mp h,map_zero]
  rfl

end IdealEmbedding

end BL.CM
