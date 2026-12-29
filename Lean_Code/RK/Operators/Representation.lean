import Lean_Code.RK.Operators.Residual

/-!
# Signed coordinates of a regular operator

The two distinguished coefficients are detected by the two nonconvergent
shell sequences. The remaining limits recover the ordinary columns and
evaluation on the generators then recovers the residual columns.
-/
open Filter Topology Set
noncomputable section
namespace BL.RK.Op
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F]
  {I G : Type}
variable [DecidableEq I] [DecidableEq G] (d : Data E F I G)

abbrev Coords (I G F : Type) := ℝ × ℝ × (I → F) × (G → F)

def Rep (T : E →L[ℝ] F) (a : Coords I G F) : Prop :=
  ∃ A D : E →L[ℝ] F,
    (∀ x, T x = a.1 • d.P₀ x + a.2.1 • d.P₁ x + A x + D x) ∧
    (∀ x, 0 ≤ x → HasSum (fun i => d.ev i x • a.2.2.1 i) (A x)) ∧
    (∀ p, Tendsto (fun n => A (d.shell p n)) atTop (𝓝 (a.2.2.1 p))) ∧
    (∀ x ∈ d.U, D x = 0) ∧ ∀ i, D (d.gen i) = a.2.2.2 i

variable {d} {T S : E →L[ℝ] F} {a b : Coords I G F}

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem Rep.sub (ha : Rep d T a) (hb : Rep d S b) : Rep d (T-S) (a-b) := by
  obtain ⟨A,D,h1,h2,h3,h4,h5⟩ := ha
  obtain ⟨B,C,k1,k2,k3,k4,k5⟩ := hb
  refine ⟨A-B,D-C,fun x => ?_,fun x hx => ?_,fun p => (h3 p).sub (k3 p),?_,?_⟩
  · simp only [sub_apply,h1,k1,Prod.fst_sub,Prod.snd_sub,sub_smul]
    abel
  · simpa only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, smul_sub,
      sub_apply] using (h2 x hx).sub (k2 x hx)
  · intro x hx
    simp [h4 x hx,k4 x hx]
  · intro i
    simp [h5,k5]

omit [Lattice F] [IsOrderedAddMonoid F] in
theorem coefficient_zero {c : ℝ} {f g : ℕ → F} {y : F}
    (h : ∀ n, 0 = c • f n + g n) (ht : Tendsto g atTop (𝓝 y))
    (hf : ¬∃ z, Tendsto f atTop (𝓝 z)) : c = 0 := by
  by_contra hc
  refine hf ⟨_,(ht.neg.const_smul c⁻¹).congr' (Eventually.of_forall fun n => ?_)⟩
  rw [← eq_neg_of_add_eq_zero_left (h n).symm, inv_smul_smul₀ hc]

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem Rep.zero (ha : Rep d 0 a) : a = 0 := by
  obtain ⟨A,D,h1,h2,h3,h4,h5⟩ := ha
  obtain ⟨p,hp,hp'⟩ := d.hsP₀
  obtain ⟨q,hq,hq'⟩ := d.hsP₁
  have hc : a.1 = 0 := coefficient_zero (c := a.1) (fun n => by
    simpa only [hp,smul_zero,h4 _ (d.hsU p n),add_zero,zero_apply]
      using h1 (d.shell p n)) (h3 p) hp'
  have he : a.2.1 = 0 := coefficient_zero (c := a.2.1) (fun n => by
    simpa only [hq,smul_zero,h4 _ (d.hsU q n),add_zero,zero_add,zero_apply]
      using h1 (d.shell q n)) (h3 q) hq'
  have hh (i n) : A (d.shell i n) = 0 := by
    simpa [hc,he,h4 _ (d.hsU i n)] using (h1 (d.shell i n)).symm
  have hh' : a.2.2.1 = 0 := funext fun i => tendsto_nhds_unique (h3 i)
    (by simpa only [hh,Pi.zero_apply] using (tendsto_const_nhds (x := (0 : F)) (f := atTop)))
  have hb : a.2.2.2 = 0 := by
    funext i
    have hz : A (d.gen i) = 0 := (h2 _ (d.genPos i)).unique (by simp [hh'])
    simpa [hc,he,hz,h5] using (h1 (d.gen i)).symm
  exact Prod.ext hc (Prod.ext he (Prod.ext hh' hb))

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem Rep.unique (ha : Rep d T a) (hb : Rep d T b) : a = b := by
  have h := ha.sub hb
  rw [sub_self] at h
  exact sub_eq_zero.mp h.zero


omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem rep_zero (d : Data E F I G) : Rep d 0 0 :=
  ⟨0,0,fun _ => by simp, fun _ _ => by simp,fun _ => tendsto_const_nhds,
    fun _ _ => rfl,fun _ => rfl⟩

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem rep_left (d : Data E F I G) : Rep d d.P₀ (1,0,0,0) :=
  ⟨0,0,fun _ => by simp, fun _ _ => by simp,fun _ => tendsto_const_nhds,
    fun _ _ => rfl,fun _ => rfl⟩

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem rep_right (d : Data E F I G) : Rep d d.P₁ (0,1,0,0) :=
  ⟨0,0,fun _ => by simp, fun _ _ => by simp,fun _ => tendsto_const_nhds,
    fun _ _ => rfl,fun _ => rfl⟩

variable [HasSolidNorm F] [PosSMulMono ℝ F]

theorem Data.shell_limit (d : Data E F I G) (A : E →L[ℝ] F) (h : I → F) (hn : 0 ≤ h)
    (hs : ∀ x, 0 ≤ x → HasSum (fun i => d.ev i x • h i) (A x)) (p : I) :
    Tendsto (fun n => A (d.shell p n)) atTop (𝓝 (h p)) := by
  refine series_limit p (fun n i => d.ev i (d.shell p n) • h i) _ _
    (fun n => hs _ (d.hs0 p n))
    (fun n i => smul_nonneg (d.evPos _ _ (d.hs0 p n)) (hn i))
    (fun n i => smul_le_smul_of_nonneg_right (pos_mono (d.evPos i) (d.hsb p n)) (hn i)) ?_
  intro i
  simpa +contextual [ite_smul] using (d.hse p i).smul_const (h i)

theorem Data.positive (d : Data E F I G) (T : E →L[ℝ] F) (h : Pos T) :
    ∃ a : Coords I G F, Rep d T a ∧ 0 ≤ a := by
  obtain ⟨c,e,b,D,hc,he,hb,hD,hU,hs⟩ := d.hdec T h
  let A := T - c • d.P₀ - e • d.P₁ - D
  refine ⟨(c,e,b,fun i => D (d.gen i)),⟨A,D,fun x => ?_,hs,d.shell_limit A b hb hs,
    hU,fun _ => rfl⟩,hc,he,hb,fun i => hD _ (d.genPos i)⟩
  simp only [A,sub_apply,smul_apply]
  abel

theorem Data.regular (d : Data E F I G) (T : E →L[ℝ] F) (h : Reg T) : ∃ a, Rep d T a := by
  obtain ⟨U,V,hU,hV,rfl⟩ := h
  obtain ⟨a,ha,_⟩ := d.positive U hU
  obtain ⟨b,hb,_⟩ := d.positive V hV
  exact ⟨a-b,ha.sub hb⟩

variable [HasSolidNorm E]

theorem Rep.pos (ha : Rep d T a) : Pos T ↔ 0 ≤ a := by
  constructor
  · intro h
    obtain ⟨b,hb,h0⟩ := d.positive T h
    exact ha.unique hb ▸ h0
  · rintro ⟨h0,h1,h2,h3⟩
    obtain ⟨A,D,hA,hs,_,hU,hg⟩ := ha
    intro x hx
    rw [hA]
    have hn (i) : 0 ≤ D (d.gen i) := (hg i).symm ▸ h3 i
    exact add_nonneg (add_nonneg
      (add_nonneg (smul_nonneg h0 (d.hP₀ x hx)) (smul_nonneg h1 (d.hP₁ x hx)))
      ((hs x hx).nonneg fun i => smul_nonneg (d.evPos i x hx) (h2 i)))
      (d.residual_pos D hU hn x hx)

theorem Rep.le (ha : Rep d T a) (hb : Rep d S b) : Le T S ↔ a ≤ b := by
  have he : Le T S ↔ Pos (S-T) := by simp only [Pos,Le,sub_apply,sub_nonneg]
  rw [he,(hb.sub ha).pos,sub_nonneg]

end BL.RK.Op
