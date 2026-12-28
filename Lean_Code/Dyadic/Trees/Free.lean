import Lean_Code.Dyadic.Trees.Lower

/-! # Finite positive families with a common lower ℓ¹ estimate -/

open Finset Classical
noncomputable section
namespace BL.Q8
open BL.Q8.Tree

/-- A positive finite combination from the tail starting at n. -/
def TailCombo (u : ℕ → Vec) (n : ℕ) (x : Vec) : Prop :=
  ∃ (I : Finset ℕ) (c : ℕ → ℝ), (∀ i, 0 ≤ c i) ∧ x = ∑ i ∈ I, c i • u (n+i)

variable {u : ℕ → Vec} {n r : ℕ}

theorem TailCombo.base (u : ℕ → Vec) (n i : ℕ) : TailCombo u n (u (n+i)) :=
  ⟨{i}, fun _ => 1, fun _ => zero_le_one, by simp⟩

private theorem tailCombo_iff {x : Vec} :
    TailCombo u n x ↔ Paired (fun i => u (n+i)) (fun i => u (n+i)) x x :=
  ⟨fun ⟨s,c,hc,h⟩ => ⟨s,c,hc,h,h⟩,fun ⟨s,c,hc,h,_⟩ => ⟨s,c,hc,h⟩⟩

theorem TailCombo.scale {x : Vec} (h : TailCombo u n x) {a : ℝ} (ha : 0 ≤ a) :
    TailCombo u n (a • x) :=
  tailCombo_iff.mpr ((tailCombo_iff.mp h).scale ha)

theorem TailCombo.sum {x : ℕ → Vec} {s : Finset ℕ} (h : ∀ i ∈ s, TailCombo u n (x i)) :
    TailCombo u n (∑ i ∈ s, x i) :=
  tailCombo_iff.mpr (Paired.sum (fun i hi => tailCombo_iff.mp (h i hi)))

theorem TailCombo.after {x : Vec} (h : TailCombo u n x) (hafter : ∀ i, After i (u i)) :
    After n x := by
  obtain ⟨s,c,_,rfl⟩ := h
  exact After.sum fun i _ => ((hafter (n+i)).weaken (by omega)).scale _

/-- All vectors are positive, normalized blocks of a prescribed tail. -/
structure Family (u : ℕ → Vec) (n r : ℕ) (b : ℕ → Vec) : Prop where
  successive : Successive (range r) b
  good : ∀ i < r, 0 ≤ b i ∧ gauge (b i) = 1 ∧ TailCombo u n (b i)
  lower : ∀ c : ℕ → ℝ,
    (∑ i ∈ range r, |c i|) ≤ 2 * gauge (∑ i ∈ range r, c i • b i)

theorem Family.upper {b : ℕ → Vec} (h : Family u n r b) (c : ℕ → ℝ) :
    gauge (∑ i ∈ range r, c i • b i) ≤ ∑ i ∈ range r, |c i| := by
  refine (gauge_sum ..).trans_eq (sum_congr rfl fun i hi => ?_)
  rw [gauge_smul,(h.good _ (mem_range.mp hi)).2.1,mul_one]

private def Well (u : ℕ → Vec) (n : ℕ) (z : Vec) :=
  0 ≤ z ∧ gauge z = 1 ∧ TailCombo u n z

private theorem boost (bad : ¬ ∃ b, Family u n r b)
    {x : ℕ → Vec} (hx : Successive (range r) x) (hwell : ∀ i < r, Well u n (x i))
    {f : Vec} {H : ℝ} (hH : 0 ≤ H) (hread : ∀ i < r, H ≤ act f (x i)) :
    ∃ z, Well u n z ∧ 2*H ≤ act f z ∧
      ∀ k ∈ z.support, ∃ i < r, k ∈ (x i).support := by
  have hex : ∃ c : ℕ → ℝ, 2 * gauge (∑ i ∈ range r, c i • x i) <
      ∑ i ∈ range r, |c i| := by
    by_contra! h
    exact bad ⟨x,hx,hwell,h⟩
  obtain ⟨c,hc⟩ := hex
  let y := ∑ i ∈ range r, |c i| • x i
  have hbad : 2 * gauge y < ∑ i ∈ range r, |c i| := by
    rw [gauge_mix hx c] at hc
    have he : ∑ i ∈ range r, |c i| • |x i| = y := by
      exact sum_congr rfl fun i hi => by rw [abs_of_nonneg (hwell i (mem_range.mp hi)).1]
    rwa [he] at hc
  have hpos (i) (hi : i ∈ range r) : 0 ≤ |c i| • x i :=
    smul_nonneg (abs_nonneg _) (hwell i (mem_range.mp hi)).1
  have hy : 0 ≤ y := sum_nonneg hpos
  have hyn : 0 < gauge y := by
    by_contra! h
    have hz (i) (hi : i ∈ range r) : |c i| ≤ 0 := by
      have hu := (gauge_mono (hpos i hi) (single_le_sum hpos hi)).trans h
      rwa [gauge_smul,abs_abs,(hwell i (mem_range.mp hi)).2.1,mul_one] at hu
    linarith [sum_nonpos hz,gauge_nonneg y]
  refine ⟨(gauge y)⁻¹ • y, ⟨smul_nonneg (inv_nonneg.mpr hyn.le) hy, gauge_normalize hyn,
    (TailCombo.sum (fun i hi => ((hwell i (mem_range.mp hi)).2.2).scale
      (abs_nonneg _))).scale (inv_nonneg.mpr hyn.le)⟩,?_,?_⟩
  · rw [map_smul,smul_eq_mul,le_inv_mul_iff₀ hyn]
    calc
      _ ≤ (∑ i ∈ range r, |c i|) * H := by
        nlinarith only [mul_le_mul_of_nonneg_right hbad.le hH]
      _ ≤ act f y := by
        rw [sum_mul]
        unfold y
        rw [map_sum]
        exact sum_le_sum fun i hi => by
          rw [map_smul,smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hread i (mem_range.mp hi)) (abs_nonneg _)
  · intro k hk
    obtain ⟨i,hi,hk'⟩ := supp_sum_smul (Finsupp.support_smul hk)
    exact ⟨i,mem_range.mp hi,hk'⟩


private theorem amplify (bad : ¬ ∃ b, Family u n r b) (d : ℕ)
    {x : ℕ → Vec} (hx : Blocks x) (hwell : ∀ i, Well u n (x i))
    {f : Vec} (hf : 0 ≤ f) {H : ℝ} (hH : 0 ≤ H)
    (hread : ∀ i < r ^ d, H ≤ act f (x i)) :
    ∃ z, Well u n z ∧ 2^d * H ≤ act f z := by
  induction d generalizing x H with
  | zero =>
    exact ⟨x 0,hwell 0,by simpa using hread 0 (by simp)⟩
  | succ d ih =>
    let p (k i : ℕ) := k*r+i
    have hgroup (k : ℕ) : Successive (range r) (fun i => x (p k i)) :=
      fun i _ j _ hij => hx _ _ (by unfold p; omega)
    let L (k : ℕ) := if k < r ^ d then H else 0
    have hL (k : ℕ) : 0 ≤ L k := by unfold L; split <;> first | assumption | exact le_rfl
    have htest (k i : ℕ) (hi : i < r) : L k ≤ act f (x (p k i)) := by
      unfold L
      split
      · next hk =>
        apply hread
        rw [pow_succ]
        have hle := Nat.mul_le_mul_right r (show k+1 ≤ r^d from hk)
        rw [Nat.add_mul,one_mul] at hle
        unfold p
        omega
      · exact act_nonneg hf (hwell _).1
    choose z hz hz' hs using fun k =>
      boost bad (hgroup k) (fun _ _ => hwell _) (hL k) (htest k)
    have hblocks : Blocks z := by
      intro i j hij l hl k hk
      obtain ⟨l',hl',hl''⟩ := hs i l hl
      obtain ⟨k',hk',hk''⟩ := hs j k hk
      have hle := Nat.mul_le_mul_right r (show i + 1 ≤ j from hij)
      rw [Nat.add_mul,one_mul] at hle
      exact hx (p i l') (p j k') (by unfold p; omega) _ hl'' _ hk''
    have hread' : ∀ k < r ^ d, 2 * H ≤ act f (z k) :=
      fun k hk => by simpa [L,hk] using hz' k
    obtain ⟨w,hw,h⟩ := ih hblocks hz (by positivity) hread'
    exact ⟨w,hw,by rwa [pow_succ,mul_assoc]⟩

private lemma exp_grows (n : ℕ) (h : 4 ≤ n) : 2*n < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Positive normalized finite blocks with the lower ℓ¹ estimate 1/2
can be found inside any tail. The input need only be nonzero. -/
theorem finite_blocks (u : ℕ → Vec) (hu : Blocks u) (hp : Positive u)
    (hne : ∀ i, u i ≠ 0) (n r : ℕ) : ∃ b, Family u n r b := by
  by_contra bad
  let x (i : ℕ) := (gauge (u (n+i)))⁻¹ • u (n+i)
  have hn (i) := gauge_pos (hne i)
  have hx : Blocks x := fun i j hij =>
    (hu (n+i) (n+j) (by omega)).subset Finsupp.support_smul Finsupp.support_smul
  have hw (i) : Well u n (x i) :=
    ⟨smul_nonneg (inv_nonneg.mpr (hn _).le) (hp _), gauge_normalize (hn _),
      (TailCombo.base u n i).scale (inv_nonneg.mpr (hn _).le)⟩
  let s := 2 * (r+2)
  have hs : 0 < s := by unfold s; omega
  have hm := m_ge s
  have h4 : 4 ≤ m s := by omega
  have hr : r ^ m s ≤ cap s := by
    calc
      _ ≤ (2 ^ m s) ^ m s := Nat.pow_le_pow_left
        (le_trans (show r ≤ m s by omega) Nat.lt_two_pow_self.le) _
      _ = 2 ^ m (s+1) := by rw [m_succ s hs,sq,Nat.pow_mul]
      _ ≤ 2 ^ m (s+2) := Nat.pow_le_pow_right (by decide)
        (m_mono (by omega))
      _ ≤ _ := cap_large hs
  let I := range (r ^ m s)
  obtain ⟨g,q,hg,hq,ha⟩ := norming_rows (hx.on I) (fun i _ => (hw i).1)
    (by norm_num : (0:ℝ) < 1 / 2)
  let f := ∑ i ∈ I, g i
  have hf : 0 ≤ f := sum_nonneg fun i hi => (hq i hi).nonneg
  have he (i : ℕ) (hi : i < r ^ m s) : (1:ℝ)/2 ≤ act f (x i) := by
    have hm : i ∈ I := mem_range.mpr hi
    have h := ha i hm
    rw [(hw i).2.1] at h
    exact (show (1:ℝ) / 2 ≤ act (g i) (x i) by linarith).trans
      (act_mono_left (hw i).1 (single_le_sum (fun j hj => (hq j hj).nonneg) hm))
  obtain ⟨z,hz,hz'⟩ := amplify bad (m s) hx hw hf (by norm_num : (0:ℝ) ≤ 1 / 2) he
  have h := row_sum_bound hs (even_two_mul _) ((card_range _).le.trans hr) hg hq z
  change act f z ≤ W s * gauge z at h
  rw [hz.2.1,mul_one] at h
  have hh : 2 * W s < (2:ℝ) ^ m s := by unfold W; exact_mod_cast exp_grows _ h4
  linarith

end BL.Q8
end
