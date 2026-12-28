import Lean_Code.Dyadic.Trees.Free

/-! # Separation by supports for arbitrary block sequences -/

open Finset Filter Topology Classical
noncomputable section
namespace BL.Q8
open BL.Q8.Tree

variable {u v b : ℕ → Vec} {n r : ℕ}

def mean (b : ℕ → Vec) (r : ℕ) := (r : ℝ)⁻¹ • ∑ i ∈ range r, b i

theorem Family.average (h : Family u n r b) (hr : 0 < r) : Average (mean b r) r 1 :=
  ⟨hr,b,h.successive,fun i hi => ⟨(h.good i hi).1,(h.good i hi).2.1.le⟩,rfl⟩

theorem Family.mean_lower (h : Family u n r b) (hr : 0 < r) :
    (1:ℝ)/2 ≤ gauge (mean b r) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hl := h.lower (fun _ => 1)
  simp only [abs_one, one_smul, sum_const, card_range, nsmul_eq_mul, mul_one] at hl
  rw [mean, gauge_smul, abs_of_pos (inv_pos.mpr hr'), le_inv_mul_iff₀ hr']
  linarith

theorem Family.mean_combo (h : Family u n r b) : TailCombo u n (mean b r) :=
  (TailCombo.sum (fun i hi => (h.good _ (mem_range.mp hi)).2.2)).scale (by positivity)

private theorem paired_tail {S : Set ℕ} (hS : ∀ i, InSet S (u i))
    (hS' : ∀ i, InSet Sᶜ (v i)) (hp : Positive u) (hp' : Positive v)
    (hu : ∀ i, After i (u i)) (hv : ∀ i, After i (v i))
    {y : Vec} (hy : TailCombo v n y) :
    ∃ x, Good u v S x y ∧ After n x ∧ After n y := by
  obtain ⟨I,c,hc,rfl⟩ := hy
  let x := ∑ i ∈ I, c i • u (n+i)
  have hg (i : ℕ) : Good u v S (c i • u (n+i)) (c i • v (n+i)) :=
    Good.scale ⟨Paired.base _ _ _,hp _,hp' _,hS _,hS' _⟩ (hc i)
  exact ⟨x,Good.sum (fun i _ => hg i),
    After.sum (fun i _ => ((hu (n+i)).weaken (by omega)).scale _),
    After.sum (fun i _ => ((hv (n+i)).weaken (by omega)).scale _)⟩

/-- Two positive, seminormalized block sequences with disjoint unions of
supports cannot be equivalent. Only a lower bound is needed. -/
theorem tight {u v : ℕ → Vec} (hu : Blocks u) (hv : Blocks v)
    (hu₀ : Positive u) (hv₀ : Positive v) (hlu : Lower u) (hlv : Lower v)
    (hs : Separated u v) : ¬ (Dominates u v ∧ Dominates v u) := by
  rintro ⟨⟨K,hK,huv⟩,⟨M,hM,hvu⟩⟩
  obtain ⟨S,hS,hS'⟩ := hs.witness
  let a := (1/2 : ℝ) / (M + 1)
  have ha : 0 < a := by unfold a; positivity
  refine pool_contradiction (u := u) (v := v) (S := S) ?_ ha zero_le_one
    K hK (fun _ _ hp => hp.le huv)
  intro n
  obtain ⟨b,hb⟩ := finite_blocks v hv hv₀ hlv.nonzero n (cap n)
  obtain ⟨x,hg,hx,hy⟩ := paired_tail hS hS' hu₀ hv₀ (hu.after hlu.nonzero)
    (hv.after hlv.nonzero) hb.mean_combo
  have hrev : Paired v u (mean b (cap n)) x := by
    obtain ⟨I,c,hc,hx',hy'⟩ := hg.paired
    exact ⟨I,c,hc,hy',hx'⟩
  have hlow := (hb.mean_lower (cap_pos n)).trans (hrev.le hvu)
  have hxpos : a < gauge x := by
    apply (div_lt_iff₀ (by positivity : 0 < M+1)).mpr
    have hpos : 0 < gauge x := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hM h]
    nlinarith
  have havg := hb.average (cap_pos n)
  exact ⟨x,_,hg,hx,hy,hxpos,havg.bound,fun t _ hf ht htn =>
    havg.low zero_le_one hf ht (cap_strict.monotone htn.le)⟩

theorem Blocks.abs {x : ℕ → Vec} (h : Blocks x) : Blocks (fun i => |x i|) := by
  intro i j hij
  simpa only [Before,supp_abs] using h i j hij

theorem Lower.abs {x : ℕ → Vec} (h : Lower x) : Lower (fun i => |x i|) := by
  obtain ⟨a,ha,hh⟩ := h
  exact ⟨a,ha,fun i => by simpa using hh i⟩

theorem Dominates.abs {u v : ℕ → Vec} (h : Dominates u v)
    (hu : Blocks u) (hv : Blocks v) : Dominates (fun i => |u i|) (fun i => |v i|) := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  intro s c hc
  have h := hh s c hc
  rw [gauge_mix (hu.on _) c, gauge_mix (hv.on _) c] at h
  simpa only [abs_of_nonneg (hc _)] using h

theorem tight_signed {u v : ℕ → Vec} (hu : Blocks u) (hv : Blocks v)
    (hlu : Lower u) (hlv : Lower v) (hs : Separated u v) :
    ¬ (Dominates u v ∧ Dominates v u) := by
  rintro ⟨h,h'⟩
  have hsep : Separated (fun i => |u i|) (fun i => |v i|) := by
    intro i j
    simpa only [supp_abs] using hs i j
  exact tight hu.abs hv.abs (fun i => abs_nonneg _) (fun i => abs_nonneg _)
    hlu.abs hlv.abs hsep ⟨h.abs hu hv,h'.abs hv hu⟩


def LowerOne (x : ℕ → Vec) (a : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i, 0 ≤ c i) →
    a * (∑ i ∈ s, c i) ≤ gauge (∑ i ∈ s, c i • x i)

theorem LowerOne.lower {x : ℕ → Vec} {a : ℝ} (h : LowerOne x a) (ha : 0 < a) :
    Lower x := by
  refine ⟨a,ha,fun i => ?_⟩
  simpa using h {i} (fun _ => 1) (fun _ => zero_le_one)

theorem LowerOne.reindex {x : ℕ → Vec} {a : ℝ} (h : LowerOne x a)
    {g : ℕ → ℕ} (hg : Function.Injective g) : LowerOne (x ∘ g) a := by
  intro s c hc
  let d := Function.extend g c (fun _ => (0:ℝ))
  have hd (j) : 0 ≤ d j := by
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [show d (g i) = c i from hg.extend_apply ..]
      exact hc _
    · simp [d,hj]
  have h' := h (s.image g) d hd
  rw [sum_image hg.injOn, sum_image hg.injOn] at h'
  simpa only [d,hg.extend_apply,Function.comp_apply] using h'

theorem LowerOne.dominates {x y : ℕ → Vec} {a B : ℝ} (h : LowerOne x a)
    (ha : 0 < a) (hB : 0 ≤ B) (hy : ∀ i, gauge (y i) ≤ B) : Dominates y x := by
  refine ⟨B / a,by positivity,?_⟩
  intro s c hc
  calc
    _ ≤ ∑ i ∈ s, gauge (c i • y i) := gauge_sum ..
    _ ≤ ∑ i ∈ s, B * c i := by
      exact sum_le_sum fun i _ => by
        rw [gauge_smul, abs_of_nonneg (hc i), mul_comm]
        exact mul_le_mul_of_nonneg_right (hy i) (hc i)
    _ = (B/a) * (a * ∑ i ∈ s, c i) := by
      rw [← mul_sum, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (h s c hc) (by positivity)

/-- Even the lower ℓ¹ estimate on positive coefficients is impossible on
a bounded block sequence. -/
theorem no_l1 {x : ℕ → Vec} (hx : Blocks x) (B : ℝ) (hb : ∀ i, gauge (x i) ≤ B)
    (a : ℝ) (ha : 0 < a) : ¬ LowerOne x a := by
  intro h
  let p (i : ℕ) := 2*i
  let q (i : ℕ) := 2*i+1
  have hp : StrictMono p := by intro i j hij; unfold p; omega
  have hq : StrictMono q := by intro i j hij; unfold q; omega
  have hs : Separated (x ∘ p) (x ∘ q) := by
    intro i j
    exact (hx.on {p i,q j}).disjoint (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) (show p i ≠ q j by unfold p q; omega)
  have he := h.reindex hp.injective
  have ho := h.reindex hq.injective
  have hB := (gauge_nonneg _).trans (hb 0)
  exact tight_signed (fun i j hij => hx _ _ (hp hij)) (fun i j hij => hx _ _ (hq hij))
    (he.lower ha) (ho.lower ha) hs
    ⟨ho.dominates ha hB (fun i => hb _),he.dominates ha hB (fun i => hb _)⟩

end BL.Q8
end
