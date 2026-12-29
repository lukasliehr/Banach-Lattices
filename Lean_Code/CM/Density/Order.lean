import Lean_Code.CM.Density.Spec
import Lean_Code.CM.Statement

/-! # The ideal, weak unit and order density in the enlarged couple -/

open Filter Topology Set
noncomputable section
namespace BL.CM.Enlargement

variable {Ω Γ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Spec (Ω ⊕ Γ)} (ι : X →L[ℝ] El S)

def inc : X × D Γ →L[ℝ] Y S :=
  ((lift S).comp (ι.comp (ContinuousLinearMap.fst ℝ X (D Γ)))) +
    ((aux S).comp (ContinuousLinearMap.snd ℝ X (D Γ)))

theorem inc_def (x : X × D Γ) : inc ι x = lift S (ι x.1) + aux S x.2 := rfl

@[simp] theorem inc_zero (x : X) : inc ι (x,0) = lift S (ι x) := by
  rw [inc_def]
  change lift S (ι x) + aux S 0 = _
  have h : aux S 0 = 0 := by apply El.ext; rintro (i|p) <;> rfl
  rw [h,add_zero]
@[simp] theorem inc_aux (d : D Γ) : inc ι (0,d) = aux S d := by
  rw [inc_def]
  change lift S (ι 0) + aux S d = _
  have h : lift S 0 = 0 := by apply El.ext; rintro (i|p) <;> rfl
  rw [map_zero,h,zero_add]
@[simp] theorem proj_inc (x : X × D Γ) : proj S (inc ι x) = ι x.1 := by simp [inc_def]
@[simp] theorem inc_left (x : X × D Γ) (i) :
    El.val (inc ι x) (.inl i) = El.val (ι x.1) i := by simp [inc_def]

theorem inc_right (hz : ∀ x j, El.val (ι x) (.inr j) = 0) (x : X × D Γ) (p) :
    El.val (inc ι x) (.inr p) = El.val x.2 p := by simp [inc_def,hz]

theorem inj (hi : Function.Injective ι) (hz : ∀ x j, El.val (ι x) (.inr j) = 0) :
    Function.Injective (inc ι) := by
  intro u v h
  apply Prod.ext
  · apply hi
    simpa only [proj_inc] using congrArg (proj S) h
  · apply El.ext
    intro p
    rw [← inc_right ι hz, ← inc_right ι hz, h]

theorem norm_inc (hn : ‖ι‖ ≤ 1) (hz : ∀ x j, El.val (ι x) (.inr j) = 0) :
    ‖inc ι‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply El.bound _ (norm_nonneg _)
  rintro (i|p)
  · rw [inc_left]
    have h := ι.le_of_opNorm_le hn x.1
    rw [one_mul] at h
    exact (El.le _ _).trans (h.trans (norm_fst_le x))
  rw [inc_right ι hz]
  exact (El.le _ _).trans (norm_snd_le x)

theorem mem_range (y : Y S) (hy : proj S y ∈ Set.range ι) : y ∈ Set.range (inc ι) := by
  obtain ⟨x,hx⟩ := hy
  obtain ⟨d,hd⟩ := split y
  exact ⟨(x,d),by rw [inc_def]; exact (congrArg (fun z => lift S z + aux S d) hx).trans hd.symm⟩

theorem proper (h : ∃ y : El S, y ∉ closure (Set.range ι)) :
    ∃ z, z ∉ closure (Set.range (inc ι)) := by
  obtain ⟨y,hy⟩ := h
  refine ⟨lift S y,fun h' => hy ?_⟩
  have H : Set.range (inc ι) ⊆ (proj S) ⁻¹' closure (Set.range ι) := by
    rintro _ ⟨x,rfl⟩
    change proj S (inc ι x) ∈ closure _
    rw [proj_inc]
    exact subset_closure (mem_range_self _)
  have he := closure_minimal H (isClosed_closure.preimage (proj S).continuous) h'
  simpa only [Set.mem_preimage,proj_lift] using he

variable [Lattice X]

omit [NormedSpace ℝ X] in
theorem solid [HasSolidNorm X] : HasSolidNorm (X × D Γ) := by
  constructor
  intro x y h
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (norm_le_norm_of_abs_le_abs h.1) (norm_le_norm_of_abs_le_abs h.2)

omit [NormedSpace ℝ X] in
theorem am (hx : BL.IsAMSpace X) : BL.IsAMSpace (X × D Γ) := by
  intro x y h k
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def]
  change max ‖x.1 ⊔ y.1‖ ‖x.2 ⊔ y.2‖ = _
  rw [hx _ _ h.1 k.1,El.isAM _ _ _ h.2 k.2,max_max_max_comm]

theorem modulus (ha : ∀ x, ι |x| = |ι x|) (hz : ∀ x j, El.val (ι x) (.inr j) = 0)
    (x : X × D Γ) : inc ι |x| = |inc ι x| := by
  apply El.ext
  rintro (i|p)
  · rw [inc_left,El.modulus,inc_left]
    change El.val (ι |x.1|) i = _
    rw [ha,El.modulus]
  · rw [inc_right ι hz,El.modulus,inc_right ι hz]
    rfl

omit [Lattice X] in
theorem ideal (hi : BL.IsLatticeIdeal ι.range) : BL.IsLatticeIdeal (inc ι).range := by
  rintro y _ ⟨x,rfl⟩ h
  apply mem_range ι y
  apply hi (show ι x.1 ∈ ι.range from mem_range_self _)
  intro i
  have hu : El.val |y| (.inl i) ≤ El.val |inc ι x| (.inl i) := h _
  simpa only [El.modulus,inc_left,proj_val] using hu

omit [Lattice X] in
private theorem zero_of_data (y : Y S)
    (h : ∀ i, El.val y (.inl (.inl i)) = 0) (k : ∀ p, El.val y (.inr p) = 0) : y = 0 := by
  apply El.ext
  rintro ((i|j)|p)
  · exact h i
  · rw [El.zero]
    by_contra hn
    have hp := abs_pos.mpr hn
    obtain ⟨n,hn'⟩ := ((El.ok y).2 _ (half_pos hp)).exists
    have hu := hn' j
    dsimp only at hu
    rw [k,zero_sub,abs_neg] at hu
    exact (half_lt_self hp).not_ge hu
  · exact k p

private def decay (Γ : Type) : D Γ :=
  El.make (nullSpec Γ) (fun p => 1 / ((p.1 : ℝ) + 1)) (by
    intro ε hε
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro j
    rw [Pi.zero_apply,sub_zero,abs_of_pos (by positivity)]
    exact hn.le) (by
    refine ⟨1,zero_le_one,fun p => ?_⟩
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by simp) (by positivity))

private theorem scalar_zero {a b : ℝ} (hb : 0 < b) (h : min |a| |b| = 0) : a = 0 := by
  by_contra ha
  have := lt_min (abs_pos.mpr ha) (abs_pos.mpr hb.ne')
  exact this.ne' h

omit [Lattice X] in
theorem weak_unit (hz : ∀ x j, El.val (ι x) (.inr j) = 0)
    (hp : ∃ x, ∀ i, 0 < El.val (ι x) (.inl i)) : ∃ x, BL.Q3.WeakUnit (inc ι x) := by
  obtain ⟨x,hx⟩ := hp
  let e := (x,decay Γ)
  have hl (i) : 0 < El.val (inc ι e) (.inl (.inl i)) := by rw [inc_left]; exact hx i
  have hr (p) : 0 < El.val (inc ι e) (.inr p) := by
    rw [inc_right ι hz]
    change 0 < 1 / ((p.1 : ℝ) + 1)
    positivity
  refine ⟨e,?_,?_⟩
  · rintro ((i|j)|p)
    · exact (hl i).le
    · simp [inc_left,hz]
    · exact (hr p).le
  · intro y hy
    refine zero_of_data y (fun i => scalar_zero (hl i) ?_) (fun p => scalar_zero (hr p) ?_)
    · exact congrArg (fun u => El.val u (.inl (.inl i))) hy
    · exact congrArg (fun u => El.val u (.inr p)) hy

omit [Lattice X] in
theorem order_dense (hi : BL.IsLatticeIdeal (inc ι).range)
    (hw : ∃ x, BL.Q3.WeakUnit (inc ι x)) (y : Y S) (hy : 0 < y) :
    ∃ x, 0 < inc ι x ∧ inc ι x ≤ y := by
  obtain ⟨x,hx,h⟩ := hw
  have hn : y ⊓ inc ι x ≠ 0 := by
    intro he
    apply hy.ne'
    apply h y
    rwa [BL.DisjointVec,abs_of_nonneg hy.le,abs_of_nonneg hx]
  have hp := le_inf hy.le hx
  have hm : y ⊓ inc ι x ∈ (inc ι).range :=
    hi (show inc ι x ∈ (inc ι).range from mem_range_self _) (by
      rw [abs_of_nonneg hp,abs_of_nonneg hx]
      exact inf_le_right)
  obtain ⟨v,hv⟩ := hm
  exact ⟨v,hv.symm ▸ lt_of_le_of_ne hp (Ne.symm hn),hv.le.trans inf_le_left⟩

end BL.CM.Enlargement
