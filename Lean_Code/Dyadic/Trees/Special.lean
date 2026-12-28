import Lean_Code.Dyadic.Trees.Batch

/-! # The obstruction at a coded root -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8.Tree

variable {u v : ℕ → Vec} {S : Set ℕ} {a C : ℝ} {J : ℕ}
variable {s : Finset ℕ} {g : ℕ → Vec} {r : ℕ → ℕ}

theorem Coded.large (h : Coded J s g r) {i : ℕ} (hi : i ∈ s) :
    (cap J : ℝ)^2 ≤ W (r i) := by
  rw [h i hi]
  exact code_large ..

theorem Coded.distinct (h : Coded J s g r) {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (he : r i = r j) : i = j := by
  rw [h i hi, h j hj] at he
  exact (code_inj he).1

private theorem mismatch (b : Batch u v S a C) {t : ℕ} {f : Vec} (hf : Row t f)
    (ht : 0 < t) (hne : t ≠ b.r) (hC : 0 ≤ C) {D : ℝ}
    (hD : 0 < D) (hDt : D ≤ W t) (hDr : D ≤ W b.r) :
    act f b.y ≤ 4 * C / D := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (b.low _ _ hf ht hlt).trans
      (div_le_div_of_nonneg_left (by positivity) hD hDt)
  · exact (b.high _ _ hf hgt).trans
      (div_le_div_of_nonneg_left (by positivity) hD hDr)

variable (b : ℕ → Batch u v S a C)
  (hb : Coded J (range (cap J)) (fun i => (b i).f) (fun i => (b i).r))
  (hC : 0 ≤ C)

include hb in
/-- A later matching rank identifies the union of all preceding supports.
Consequently every preceding child of the competing row vanishes on the
entire input family. -/
private theorem past_vanish (hc : Coded J s g r)
    {i j k : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ range (cap J))
    (hij : i < j) (he : r j = (b k).r) (F : Finset ℕ) :
    act (g i) (∑ l ∈ F, (b l).y) = 0 := by
  have hp : past s g j = past (range (cap J)) (fun i => (b i).f) k := by
    exact (code_inj (((hc j hj).symm.trans he).trans (hb k hk))).2
  have hg : InSet S (g i) := by
    intro l hl
    have hm : l ∈ past s g j :=
      mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hij⟩,hl⟩
    rw [hp] at hm
    obtain ⟨m,_,hml⟩ := mem_biUnion.mp hm
    exact (b m).fs l hml
  exact act_disjoint (hg.disjoint (InSet.sum fun l _ => (b l).good.ys))

private lemma few_times {N : ℕ} (hN : 0 < N) {F : Finset ℕ} (hF : F.card ≤ N)
    (hC : 0 ≤ C) :
    (F.card : ℝ) * (4 * C / (N : ℝ)^2) ≤ 4*C / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ (N : ℝ) * (4 * C / (N : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (by positivity)
    _ = _ := by field_simp

include hb hC in
private theorem special_estimate (hc : Coded J s g r) (hsize : s.card ≤ cap J)
    (hr : ∀ i ∈ s, Row (r i) (g i)) {F : Finset ℕ} (hF : F ⊆ range (cap J)) :
    (W J)⁻¹ * (∑ i ∈ s, act (g i) (∑ k ∈ F, (b k).y)) ≤ 8*C := by
  have hN := cap_pos J
  have hNr : (1:ℝ) ≤ cap J := by exact_mod_cast hN
  have hFc := (card_le_card hF).trans (card_range _).le
  have he (i) (hi : i ∈ s) (k) (hk : k ∈ F) (hne : r i ≠ (b k).r) :
      act (g i) (b k).y ≤ 4*C / (cap J : ℝ)^2 := by
    have hpos : 0 < r i := by rw [hc i hi]; exact code_pos ..
    exact mismatch _ (hr i hi) hpos hne hC (by positivity) (hc.large hi) (hb.large (hF hk))
  have hone (i) (hi : i ∈ s) :
      act (g i) (∑ k ∈ F, (b k).y) ≤ 8*C := by
    rw [map_sum]
    refine (one_exception (by positivity : 0 ≤ 4*C/(cap J : ℝ)^2)
      (by positivity : 0 ≤ 4*C) (fun k _ => (act_le (hr i hi) _).trans (b k).yb)
      ?_).trans ?_
    · intro k hk l hl hkl
      by_cases h : r i = (b k).r
      · exact Or.inr (he i hi l hl (fun h' =>
          hkl.ne (hb.distinct (hF hk) (hF hl) (h.symm.trans h'))))
      · exact Or.inl (he i hi k hk h)
    · linarith [few_times hN hFc hC, div_le_self (show 0 ≤ 4*C by positivity) hNr]
  apply (inv_mul_le_iff₀ (W_pos J)).mpr
  refine (one_exception (by positivity : 0 ≤ 4*C/(cap J : ℝ))
    (by positivity : 0 ≤ 8*C) hone ?_).trans ?_
  · intro i hi j hj hij
    by_cases h : ∃ k ∈ F, r j = (b k).r
    · obtain ⟨k,hk,hk'⟩ := h
      left
      rw [past_vanish b hb hc hi hj (hF hk) hij hk']
      positivity
    · push Not at h
      right
      rw [map_sum]
      refine (sum_le_sum (g := fun _ => 4*C/(cap J : ℝ)^2) (fun k hk =>
        he j hj k hk (h k hk))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact few_times hN hFc hC
  · have hsmall : (s.card : ℝ) * (4*C/(cap J : ℝ)) ≤ 4*C := by
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize)
        (by positivity : 0 ≤ 4*C/(cap J : ℝ))).trans_eq (mul_div_cancel₀ _ (by positivity))
    nlinarith [W_two J]


include hb hC in
private theorem special_high (hJ : 0 < J) (hodd : Odd J) :
    High J (range (cap J)) (fun k => (b k).y) (4*C / W J ^ 2) (8*C) := by
  have hw := W_pos J
  intro t hJt f hf F hF
  rcases hJt.eq_or_lt with he | hlt
  · subst t
    cases hf with
    | leaf => omega
    | node _ s g r hsize _ hr hrule _ hu =>
      refine (act_mono_left (sum_nonneg fun i _ => (b i).good.y0) hu).trans ?_
      rw [act_join]
      exact (special_estimate b hb hC (hrule.resolve_left (Nat.not_even_iff_odd.mpr hodd))
        hsize hr hF).trans (le_add_of_nonneg_left (by positivity))
  · have hcap : W J ^ 2 ≤ (cap J : ℝ)^2 :=
      (cap_real hJ).trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (cap J))
    have hu (i) (hi : i ∈ F) (hne : t ≠ (b i).r) :
        act f (b i).y ≤ 4*C / W J ^ 2 :=
      mismatch (b i) hf (hJ.trans hlt) hne hC (by positivity)
        ((W_succ J hJ).symm.le.trans (W_mono hlt)) (hcap.trans (hb.large (hF hi)))
    rw [map_sum]
    refine one_exception (by positivity) (by positivity)
      (fun i _ => (act_le hf _).trans ((b i).yb.trans (by linarith))) ?_
    intro i hi j hj hij
    by_cases h : t = (b i).r
    · exact Or.inr (hu j hj (fun h' =>
        hij.ne (hb.distinct (hF hi) (hF hj) (h.symm.trans h'))))
    · exact Or.inl (hu i hi h)

theorem special_pair (hp : Pool u v S a C) (hC : 0 ≤ C) (hJ : 0 < J) (hodd : Odd J) :
    ∃ x y, Paired u v x y ∧ a ≤ gauge x ∧ gauge y ≤ 20 * C / W J := by
  obtain ⟨b,hy,hf,hb⟩ := dependent_list hp hC J
  have hw := W_pos J
  have hg := Good.scale (Good.sum (s := range (cap J)) (fun i _ => (b i).good))
    (show 0 ≤ W J / (cap J : ℝ) by positivity)
  have hrow := join hJ (card_range _).le (hf.on _) (r := fun i => (b i).r)
    (fun i _ => (b i).row) (Or.inr hb)
  have hl := diagonal_scaled (t := J) (fun i _ => (b i).row.nonneg)
    (fun i _ => (b i).good.x0) (fun i _ => (b i).lower)
  refine ⟨_,_,hg.paired,hl.trans (act_le hrow _),?_⟩
  have hu : 4*C / W J ^ 2 ≤ 2 * (8*C) := by
    refine (div_le_self (by positivity) (by nlinarith [W_two J])).trans ?_
    linarith
  have h := (stop hJ (card_range _) (hy.on _)
    (fun i _ => ⟨(b i).good.y0,(b i).yb.trans (by linarith : 4*C ≤ 8*C)⟩)
    (by positivity) (by positivity) hu (special_high b hb hC hJ hodd)).1
  exact h.trans_eq (by field_simp; ring)

/-- There can be no bounded domination on such a pool of paired vectors. -/
theorem pool_contradiction (hp : Pool u v S a C) (ha : 0 < a) (hC : 0 ≤ C)
    (K : ℝ) (hK : 0 ≤ K) (h : ∀ x y, Paired u v x y → gauge x ≤ K * gauge y) :
    False := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp (W_atTop.eventually
    (eventually_gt_atTop (K * (20 * C) / a)))
  let J := 2*l+1
  have hJ : 0 < J := by unfold J; omega
  have hw := hl J (by unfold J; omega)
  obtain ⟨x,y,hxy,hx,hy⟩ := special_pair hp hC hJ ⟨l,rfl⟩
  have hle := hx.trans ((h x y hxy).trans (mul_le_mul_of_nonneg_left hy hK))
  rw [← mul_div_assoc, le_div_iff₀ (W_pos _)] at hle
  rw [div_lt_iff₀ ha] at hw
  linarith

end BL.Q8.Tree
end
