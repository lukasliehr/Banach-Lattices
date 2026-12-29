import Lean_Code.CM.Basic
import Lean_Code.CM.Density.Order

/-! # Transfer of the K-functional and the realizing maps -/

open Filter Topology Set
noncomputable section
namespace BL.CM.Enlargement

variable {Ω Γ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Spec (Ω ⊕ Γ)} (ι : X →L[ℝ] El S)

theorem k_proj {t : ℝ} (ht : 0 < t) (x : Y S) :
    K ι t (proj S x) ≤ K (inc ι) t x := by
  apply le_k _ ht
  intro u
  refine (k_le _ ht _ u.1).trans (add_le_add (norm_fst_le _) ?_)
  apply mul_le_mul_of_nonneg_left _ ht.le
  have he : proj S (x - inc ι u) = proj S x - ι u.1 := by
    apply El.ext
    intro i
    rw [proj_val,El.sub,El.sub,proj_val,inc_left]
  rw [← he]
  exact proj_bound _

theorem k_lift {t : ℝ} (ht : 0 < t) (x : El S) :
    K (inc ι) t (lift S x) = K ι t x := by
  apply le_antisymm
  · apply le_k _ ht
    intro u
    refine (k_le _ ht _ (u,0)).trans ?_
    have he : ‖(u,(0 : D Γ))‖ = ‖u‖ := by
      rw [Prod.norm_def]
      simp
    have hh : lift S x - lift S (ι u) = lift S (x - ι u) := by
      apply El.ext
      rintro (i|p) <;> rfl
    rw [he,inc_zero,hh]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (lift_bound _) ht.le)
  · simpa only [proj_lift] using k_proj ι ht (lift S x)

theorem k_aux {t : ℝ} (ht : 0 < t) (d : D Γ) :
    K (inc ι) t (aux S d) ≤ min 1 t * ‖d‖ := by
  rw [min_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
  apply le_min
  · have h := k_le_source (inc ι) ht (0,d)
    rw [inc_aux,Prod.norm_def] at h
    simpa using h
  · exact (k_le_norm _ ht _).trans (mul_le_mul_of_nonneg_left (aux_bound d) ht.le)

theorem k_split {t : ℝ} (ht : 0 < t) (a : El S) (d : D Γ) :
    K (inc ι) t (lift S a + aux S d) ≤ K ι t a + min 1 t * ‖d‖ :=
  (k_add _ ht _ _).trans (add_le_add (k_lift ι ht a).le (k_aux ι ht d))

private theorem transfer {x y : Y S} {U : X →L[ℝ] X} {V : El S →L[ℝ] El S}
    (h : Sends ι (proj S x) (proj S y) U V) (hne : x ≠ 0) :
    ∃ U' V', Sends (inc ι) x y U' V' := by
  let L := ContinuousLinearMap.inl ℝ X (D Γ)
  let A := L.comp (U.comp (ContinuousLinearMap.fst ℝ X (D Γ)))
  let B := (lift S).comp (V.comp (proj S))
  have ha (u) : B (inc ι u) = inc ι (A u) := by
    change lift S (V (proj S (inc ι u))) = inc ι (U u.1,0)
    rw [proj_inc,h.1,inc_zero]
  have hb : B x = lift S (proj S y) := congrArg (lift S) h.2
  obtain ⟨d,hd⟩ := split y
  obtain ⟨A',B',ha',hb'⟩ := sends_of_range (inc ι) hne (0,d)
  refine ⟨A+A',B+B',?_,?_⟩
  · intro u
    rw [add_apply,add_apply,ha,ha',map_add]
  · rw [add_apply,hb,hb',inc_aux]
    exact hd.symm

private theorem scale {a b : El S} (ha : a ≠ 0) (hn : ‖ι‖ ≤ 1) (d : D Γ)
    (h : ∀ t : ℝ, 0 < t → K ι t b ≤ K ι t a + min 1 t * ‖d‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → K ι t b ≤ C * K ι t a := by
  have hp := norm_pos_iff.mpr ha
  refine ⟨1 + ‖d‖ / ‖a‖,by positivity,?_⟩
  intro t ht
  rw [add_mul,one_mul]
  refine (h t ht).trans (add_le_add le_rfl ?_)
  calc
    _ = ‖d‖ / ‖a‖ * (min 1 t * ‖a‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (k_lower ι hn ht a) (by positivity)

theorem calderon (hn : ‖ι‖ ≤ 1) (hz : ∀ x j, El.val (ι x) (.inr j) = 0)
    (hr : ∀ z : El S, ∀ C : ℝ, (∀ t : ℝ, 0 < t → K ι t z ≤ C) → z ∈ Set.range ι)
    (hc : ∀ x y, (∀ t : ℝ, 0 < t → K ι t y ≤ K ι t x) → ∃ U V, Sends ι x y U V)
    (x y : Y S) (h : ∀ t : ℝ, 0 < t → K (inc ι) t y ≤ K (inc ι) t x) :
    ∃ U V, Sends (inc ι) x y U V := by
  by_cases hx : x = 0
  · subst x
    have hu := (k_lower _ (norm_inc ι hn hz) zero_lt_one y).trans
      ((h _ zero_lt_one).trans (k_le_norm _ zero_lt_one _))
    have hy : y = 0 := norm_le_zero_iff.mp (by simpa using hu)
    subst y
    exact ⟨0,0,by simp [Sends]⟩
  obtain ⟨d,hd⟩ := split x
  have hk (t : ℝ) (ht : 0 < t) :
      K ι t (proj S y) ≤ K ι t (proj S x) + min 1 t * ‖d‖ := by
    refine ((k_proj ι ht y).trans (h t ht)).trans ?_
    exact (congrArg (K (inc ι) t) hd).le.trans (k_split ι ht _ _)
  by_cases ha : proj S x = 0
  · have hm : proj S y ∈ Set.range ι := by
      apply hr _ ‖d‖
      intro t ht
      have he := hk t ht
      rw [ha] at he
      refine he.trans ?_
      apply le_trans (add_le_add (k_le_norm _ ht _) (mul_le_of_le_one_left
        (norm_nonneg _) (min_le_left _ _)))
      simp
    obtain ⟨u,rfl⟩ := mem_range ι y hm
    exact sends_of_range _ hx u
  obtain ⟨C,hC,hb⟩ := scale ι ha hn d hk
  obtain ⟨U,V,hUV⟩ := sends_of_scaled ι hc hC hb
  exact transfer ι hUV hx

private theorem compress {x y : El S} {U : X × D Γ →L[ℝ] X × D Γ} {V : Y S →L[ℝ] Y S}
    (h : Sends (inc ι) (lift S x) (lift S y) U V) :
    ∃ A B, Sends ι x y A B ∧ ‖A‖ ≤ ‖U‖ ∧ ‖B‖ ≤ ‖V‖ := by
  let A := (ContinuousLinearMap.fst ℝ X (D Γ)).comp (U.comp (ContinuousLinearMap.inl ℝ X (D Γ)))
  let B := (proj S).comp (V.comp (lift S))
  refine ⟨A,B,⟨?_,?_⟩,?_,?_⟩
  · intro u
    change proj S (V (lift S (ι u))) = ι (U (u,0)).1
    rw [← inc_zero ι u,h.1,proj_inc]
  · change proj S (V (lift S x)) = y
    rw [h.2,proj_lift]
  · apply A.opNorm_le_bound (norm_nonneg U)
    intro u
    change ‖(U (u,0)).1‖ ≤ _
    have hu := U.le_opNorm (u,0)
    have he : ‖(u,(0 : D Γ))‖ = ‖u‖ := by rw [Prod.norm_def]; simp
    rw [he] at hu
    exact (norm_fst_le _).trans hu
  · apply B.opNorm_le_bound (norm_nonneg V)
    intro v
    exact (proj_bound (V (lift S v))).trans ((V.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (lift_bound _) (norm_nonneg V)))

theorem lower (h : ∀ m : ℕ, 1 ≤ m → ∃ x y : El S,
    (∀ t : ℝ, 0 < t → K ι t y = K ι t x) ∧
    ∀ U V, Sends ι x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖)
    (m : ℕ) (hm : 1 ≤ m) : ∃ x y : Y S,
    (∀ t : ℝ, 0 < t → K (inc ι) t y = K (inc ι) t x) ∧
    ∀ U V, Sends (inc ι) x y U V → (m : ℝ) / 100 ≤ max ‖U‖ ‖V‖ := by
  obtain ⟨x,y,hxy,hl⟩ := h m hm
  refine ⟨lift S x,lift S y,fun t ht => ?_,fun U V hUV => ?_⟩
  · rw [k_lift ι ht,k_lift ι ht,hxy t ht]
  · obtain ⟨A,B,hAB,ha,hb⟩ := compress ι hUV
    exact (hl A B hAB).trans (max_le_max ha hb)

end BL.CM.Enlargement
