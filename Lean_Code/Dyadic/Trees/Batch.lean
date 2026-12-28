import Lean_Code.Dyadic.Trees.Choice

/-! # Scaled sums at one prescribed rank -/

open Filter Topology Finset Classical
noncomputable section
namespace BL.Q8.Tree

variable {u v : ℕ → Vec} {S : Set ℕ} {a C : ℝ} {s : ℕ}

/-- A pair of blocks and a window of ranks. Only inside the window may
its evaluation exceed the two uniform estimates. -/
private structure Seed (u v : ℕ → Vec) (S : Set ℕ) (a C : ℝ) (s : ℕ) where
  x : Vec
  y : Vec
  good : Good u v S x y
  yb : gauge y ≤ C
  lo : ℕ
  hi : ℕ
  xl : After lo x
  yl : After lo y
  ends : ∀ z, After hi z → Before x z ∧ Before y z
  low : ∀ t f, Row t f → 0 < t → t < lo → act f y ≤ 2*C / W t
  high : ∀ t f, Row t f → hi ≤ t → act f y ≤ C / W s ^ 2
  r : ℕ
  f : Vec
  row : Row r f
  fs : f.support ⊆ x.support
  lower : a ≤ act f x

private theorem seed_exists (hp : Pool u v S a C) (hC : 0 ≤ C) (s l : ℕ) :
    ∃ b : Seed u v S a C s, b.lo = l := by
  obtain ⟨x,y,hg,hx,hy,hx',hy',hl⟩ := hp l
  obtain ⟨r,f,hf,hfs,hfa⟩ := row_witness hg.x0 hx'
  let m₀ := max (x.support.sup id + 1) (y.support.sup id + 1)
  obtain ⟨k,hk,hk',hk''⟩ := ((eventually_ge_atTop m₀).and
    ((eventually_gt_atTop 0).and
      (W_atTop.eventually (eventually_ge_atTop ((y.support.card : ℝ) * W s ^ 2))))).exists
  refine ⟨⟨x,y,hg,hy',l,k,hx,hy,?_,hl,?_,r,f,hf,hfs,hfa.le⟩,rfl⟩
  · intro z hz
    exact ⟨after_top x z (hz.weaken ((le_max_left ..).trans hk)),
           after_top y z (hz.weaken ((le_max_right ..).trans hk))⟩
  · intro t g hg' ht
    have hu := hk''.trans (W_mono ht)
    refine (row_sparse hg' (hk'.trans_le ht) hg.y0 hy').trans ?_
    have hw := W_pos s
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (W_pos _) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hu hC]

private theorem seed_list (hp : Pool u v S a C) (hC : 0 ≤ C) (s L : ℕ) :
    ∃ b : ℕ → Seed u v S a C s,
      (∀ i, L ≤ (b i).lo) ∧ (∀ i j, i < j → (b i).hi ≤ (b j).lo) := by
  obtain ⟨b₀,_⟩ := seed_exists hp hC s 0
  let _ : Nonempty (Seed u v S a C s) := ⟨b₀⟩
  refine history_late Seed.hi (fun i z => i ≤ z.lo)
    (fun i j _ hij h => hij.trans h) (fun _ _ z => L ≤ z.lo) ?_
    (fun _ _ _ _ _ h => h)
  intro _ _ k
  obtain ⟨b,hb⟩ := seed_exists hp hC s (max k L)
  exact ⟨b, hb.symm ▸ le_max_right _ _, hb.symm ▸ le_max_left _ _⟩

private theorem seed_sum (b : ℕ → Seed u v S a C s)
    (hgap : ∀ i j, i < j → (b i).hi ≤ (b j).lo) (hC : 0 ≤ C)
    (F : Finset ℕ) {t f} (hf : Row t f) (ht : 0 < t) (D : ℝ) (hD : 0 < D)
    (hDt : D ≤ W t) (hDs : D ≤ W s ^ 2) :
    act f (∑ i ∈ F, (b i).y) ≤ F.card * (2*C / D) + C := by
  rw [map_sum]
  refine one_exception (by positivity) hC (fun i _ =>
    (act_le hf _).trans (b i).yb) ?_
  intro i _ j _ hij
  rcases le_or_gt (b i).hi t with ht' | ht'
  · exact Or.inl (((b i).high _ _ hf ht').trans
      ((div_le_div_of_nonneg_left hC hD hDs).trans
        (div_le_div_of_nonneg_right (by linarith) hD.le)))
  · exact Or.inr (((b j).low _ _ hf ht (ht'.trans_le (hgap i j hij))).trans
      (div_le_div_of_nonneg_left (by positivity) hD hDt))

/-- The paired sum is detected at its selected rank. Other root ranks
give small evaluations compared with the norm of the batch. -/
structure Batch (u v : ℕ → Vec) (S : Set ℕ) (a C : ℝ) where
  x : Vec
  y : Vec
  good : Good u v S x y
  r : ℕ
  f : Vec
  row : Row r f
  fs : InSet S f
  lower : a ≤ act f x
  yb : gauge y ≤ 4*C
  low : ∀ t g, Row t g → 0 < t → t < r → act g y ≤ 4*C / W t
  high : ∀ t g, Row t g → r < t → act g y ≤ 4*C / W r

private theorem scaled_bound (b : ℕ → Seed u v S a C s)
    (hgap : ∀ i j, i < j → (b i).hi ≤ (b j).lo) (hC : 0 ≤ C)
    (hs : 0 < s) :
    let z := (W s / (cap s : ℝ)) • ∑ i ∈ range (cap s), (b i).y
    gauge z ≤ 4*C ∧ (∀ t g, Row t g → 0 < t → t < s → act g z ≤ 4*C / W t) ∧
    ∀ t g, Row t g → s < t → act g z ≤ 4*C / W s := by
  have hw := W_pos s
  have hw₁ : 1 ≤ W s := by linarith [W_two s]
  have hx : Successive (range (cap s)) (fun i => (b i).y) :=
    fun i _ j _ hij => ((b i).ends _ ((b j).yl.weaken (hgap i j hij))).2
  have hh : High s (range (cap s)) (fun i => (b i).y) (2*C/W s) C :=
    fun t hst _ hf F _ => seed_sum b hgap hC F hf (hs.trans_le hst)
      _ hw (W_mono hst) (by nlinarith)
  obtain ⟨hb,hl⟩ := stop hs (card_range _) hx
    (fun i _ => ⟨(b i).good.y0,(b i).yb⟩) hC (by positivity)
    (div_le_self (by positivity) hw₁) hh
  refine ⟨hb.trans ?_, ?_, ?_⟩
  · calc
      _ = 2*C + 2*C/W s := by field_simp
      _ ≤ _ := by linarith [div_le_self (show 0 ≤ 2*C by positivity) hw₁]
  · intro t g hg ht hts
    have ht' := W_pos t
    refine (hl t g hg ht hts).trans ?_
    calc
      _ = 2*C/W t + 2*C/W s := by field_simp
      _ ≤ _ := by
        have hle := div_le_div_of_nonneg_left (show 0 ≤ 2*C by positivity) ht' (W_mono hts.le)
        exact (add_le_add le_rfl hle).trans_eq (by ring)
  · intro t g hg hst
    have hc : 0 < (cap s : ℝ) := by exact_mod_cast cap_pos s
    have hu := seed_sum b hgap hC (range (cap s)) hg (hs.trans hst) _ (sq_pos_of_pos hw)
      ((W_succ s hs).symm.le.trans (W_mono hst)) le_rfl
    rw [card_range] at hu
    rw [map_smul, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ W s / (cap s : ℝ))).trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (cap_real hs) hC]


theorem batch (hp : Pool u v S a C) (hC : 0 ≤ C) (hs : 0 < s) (he : Even s)
    (M : ℕ) : ∃ b : Batch u v S a C,
      b.r = s ∧ After M b.x ∧ After M b.y ∧ After M b.f := by
  obtain ⟨b,hb,hgap⟩ := seed_list hp hC s M
  have hw := W_pos s
  have hscale : 0 ≤ W s / (cap s : ℝ) := by positivity
  have hf : Successive (range (cap s)) (fun i => (b i).f) := by
    intro i _ j _ hij
    exact (((b i).ends _ ((b j).xl.weaken (hgap i j hij))).1).subset (b i).fs (b j).fs
  have hrow := join hs (card_range _).le hf
    (r := fun i => (b i).r) (fun i _ => (b i).row) (Or.inl he)
  have hg := Good.scale (Good.sum (s := range (cap s)) (fun i _ => (b i).good)) hscale
  have hl := diagonal_scaled (t := s) (fun i _ => (b i).row.nonneg)
    (fun i _ => (b i).good.x0) (fun i _ => (b i).lower)
  obtain ⟨hn,hs₁,hs₂⟩ := scaled_bound b hgap hC hs
  have hfs (i : ℕ) : InSet S (b i).f :=
    fun k hk => (b i).good.xs k ((b i).fs hk)
  refine ⟨⟨_,_,hg,s,_,hrow,(InSet.sum (fun i _ => hfs i)).scale _,hl,hn,hs₁,hs₂⟩,
    rfl, ?_, ?_, ?_⟩
  · exact (After.sum (fun i _ => (b i).xl.weaken (hb i))).scale _
  · exact (After.sum (fun i _ => (b i).yl.weaken (hb i))).scale _
  · exact (After.sum (fun i _ => ((b i).xl.weaken (hb i)).subset (b i).fs)).scale _

/-- Choose one paired sum at each coded rank in order. The rank records
only the union of preceding output supports and its position. -/
theorem dependent_list (hp : Pool u v S a C) (hC : 0 ≤ C) (J : ℕ) :
    ∃ b : ℕ → Batch u v S a C, Blocks (fun i => (b i).y) ∧ Blocks (fun i => (b i).f) ∧
      Coded J (range (cap J)) (fun i => (b i).f) (fun i => (b i).r) := by
  obtain ⟨b₀,_⟩ := batch hp hC (s := 2) (by decide) (by decide) 0
  let _ : Nonempty (Batch u v S a C) := ⟨b₀⟩
  let need (b : Batch u v S a C) := max (b.y.support.sup id + 1) (b.f.support.sup id + 1)
  let start (k : ℕ) (b : Batch u v S a C) := After k b.y ∧ After k b.f
  let R (i : ℕ) (g : ℕ → Batch u v S a C) (b : Batch u v S a C) :=
    b.r = code J i (past (range (cap J)) (fun j => (g j).f) i)
  have step (i : ℕ) (g : ℕ → Batch u v S a C) (k : ℕ) :
      ∃ b, R i g b ∧ start k b := by
    let A := past (range (cap J)) (fun j => (g j).f) i
    obtain ⟨b,hb,_,hy,hf⟩ := batch hp hC (code_pos J i A) (code_even ..) k
    exact ⟨b,hb,hy,hf⟩
  have hc : ∀ i g h b, (∀ j, j < i → g j = h j) → R i g b → R i h b := by
    intro i g h b he hb
    have hh : past (range (cap J)) (fun j => (g j).f) i =
        past (range (cap J)) (fun j => (h j).f) i := by
      exact biUnion_congr rfl fun j hj => by simp only [he j (mem_filter.mp hj).2]
    exact hb.trans (congrArg (code J i) hh)
  obtain ⟨b,hr,hl⟩ := history_late need start
    (fun i j b hij h => ⟨h.1.weaken hij, h.2.weaken hij⟩) R step hc
  refine ⟨b, ?_, ?_, fun i _ => hr i⟩
  · exact fun i j h => after_top _ _ ((hl i j h).1.weaken (le_max_left ..))
  · exact fun i j h => after_top _ _ ((hl i j h).2.weaken (le_max_right ..))

end BL.Q8.Tree
end
