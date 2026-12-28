import Lean_Code.Preduals.Coordinate.Atoms

/-!
# All normalized atoms are point evaluations

If all integer indicators vanish at one coordinate, full-mass words are
consistent because different prefixes have sum of their tests at most one.
The state is then concentrated on a unique choice of labels, as is every
positive functional it dominates.
-/

open Filter Topology Set
open scoped Classical
noncomputable section

namespace BL.A3.Grid

/-- Two symbols agree in the table if the integers agree or the bit
sequences share the first m bits. -/
def Agree (m : ℕ) (a b : Letter) : Prop :=
  a = b ∨ ∃ u v : Bits, a = .inr u ∧ b = .inr v ∧ initial m u = initial m v

private theorem update_agree {m : ℕ} {f : Point → ℝ} (h : Reads m f)
    (s : Point) (i : Index) {a b : Letter} (he : Agree m a b) :
    f (Function.update s i a) = f (Function.update s i b) := by
  rcases he with rfl | ⟨u,v,rfl,rfl,huv⟩
  · rfl
  · exact h s i u v huv

theorem Stage.agree {J : Finset Index} {m : ℕ} {f : Point → ℝ} (h : Stage J m f)
    (p q : Point) (he : ∀ i ∈ J, Agree m (p i) (q i)) : f p = f q := by
  have aux (L : Finset Index) (s : Point) (ha : ∀ i ∈ L, Agree m (p i) (s i))
      (hb : ∀ i ∉ L, p i = s i) : f p = f s := by
    induction L using Finset.induction_on generalizing s with
    | empty => exact congrArg f (funext fun i => hb i (by simp))
    | @insert i L hi ih =>
      have h₁ : ∀ j ∈ L, Agree m (p j) (Function.update s i (p i) j) := by
        intro j hj
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
        exact ha j (Finset.mem_insert_of_mem hj)
      have h₂ : ∀ j ∉ L, p j = Function.update s i (p i) j := by
        intro j hj
        by_cases he : j = i
        · subst j; simp
        · rw [Function.update_of_ne he]
          exact hb j (by simp [he,hj])
      refine (ih _ h₁ h₂).trans ?_
      simpa only [Function.update_eq_self] using
        update_agree h.read s i (ha i (Finset.mem_insert_self _ _))
  let s : Point := fun i => if i ∈ J then q i else p i
  exact (aux J s (fun i hi => by simpa [s, hi] using he i hi)
    (fun i hi => by simp [s,hi])).trans (h.dep s q (fun i hi => by simp [s, hi]))

def event (i : Index) (m : ℕ) : Letter → Test
  | .inl k => number i k
  | .inr b => bitTest i (initial m b)

private theorem half_power {m : ℕ} (hm : 1 ≤ m) : (1/2 : ℝ)^m ≤ 1/2 :=
  (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hm).trans_eq (pow_one _)

theorem agree_of_event {m : ℕ} (hm : 1 ≤ m) (i : Index) (s : Point) (a : Letter)
    (h : 1/2 < val (event i m a).val s) : Agree m a (s i) := by
  rcases a with k | b
  · rw [event, val_number] at h
    split_ifs at h with he
    · exact Or.inl he.symm
    · norm_num at h
  · rw [event, val_bitTest] at h
    cases he : s i with
    | inl k =>
      rw [he, wordValue] at h
      split_ifs at h
      · exact ((half_power hm).not_gt h).elim
      · norm_num at h
    | inr c =>
      rw [he, wordValue] at h
      split_ifs at h with hi
      · exact Or.inr ⟨b,c,rfl,rfl,hi.symm⟩
      · norm_num at h

theorem event_self (i : Index) (m : ℕ) (p : Point) :
    val (event i m (p i)).val p = 1 := by
  cases h : p i with
  | inl k => simp [event, val_number, h]
  | inr b => simp [event, val_bitTest, wordValue, h]

variable {x : E}

private theorem compatible (hx : Atom x) {i : Index}
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {w : Word m} {v : Word n}
    (hw : x (bitTest i w).val = ‖x‖) (hv : x (bitTest i v).val = ‖x‖)
    (j : Fin m) (k : Fin n) (he : j.val = k.val) : w j = v k := by
  by_contra hd
  have h : (bitTest i w).val + (bitTest i v).val ≤ one := by
    apply le_iff.mpr
    intro s
    rw [val_add, val_bitTest, val_bitTest, val_one]
    cases hs : s i with
    | inl l =>
      simp only [wordValue]
      split_ifs <;> linarith [half_power hm, half_power hn]
    | inr b =>
      have he' : initial m b j = initial n b k := congrArg b he
      simp only [wordValue]
      split_ifs with h₁ h₂
      · rw [h₁, h₂] at he'
        exact (hd he').elim
      all_goals norm_num
  have hu := positive_mono hx.1 h
  rw [map_add, hw, hv, norm_positive hx.1] at hu
  linarith [norm_pos_iff.mpr hx.2.1]

def Full (x : E) (p : Point) : Prop :=
  ∀ i m, 1 ≤ m → x (event i m (p i)).val = x one

theorem exists_full (hx : Atom x) : ∃ p : Point, Full x p := by
  have h (i : Index) : ∃ a : Letter, ∀ m, 1 ≤ m → x (event i m a).val = x one := by
    rw [norm_positive hx.1]
    cases hs : symbol x i with
    | some k =>
      exact ⟨.inl k, fun _ _ => (number_pure hx i k).resolve_left ((symbol_some hx i k).mp hs)⟩
    | none =>
      choose w hw using full_word hx i ((symbol_none _).mp hs)
      let b : Bits := fun n => w (n+1) ⟨n,by omega⟩
      refine ⟨.inr b, ?_⟩
      intro m hm
      have he : initial m b = w m := by
        funext j
        exact compatible hx (Nat.succ_pos j.val) hm (hw (j.val+1)) (hw m)
          ⟨j.val, by omega⟩ j rfl
      rw [event, he]
      exact hw m
  choose p hp using h
  exact ⟨p,hp⟩

private theorem concentration_le (hx : 0 ≤ x) {p : Point} (h : Full x p) (f : Table) :
    x f ≤ val f p * x one := by
  obtain ⟨J,m,hf⟩ := f.property
  have ht := hf.mono (Finset.Subset.refl J) (Nat.le_succ m)
  let d (i : Index) := one - (event i (m+1) (p i)).val
  have hp (i) : 0 ≤ d i := sub_nonneg.mpr (event i _ _).property.2
  have he (i) : x (d i) = 0 := by simp [d, map_sub, h i _ (Nat.succ_pos m)]
  have hu : f ≤ val f p • one + (4 * ‖f‖) • ∑ i ∈ J, d i := by
    apply le_iff.mpr
    intro s
    rw [val_add, val_smul, val_one, mul_one, val_smul, val_sum]
    have hn (i) (_ : i ∈ J) : 0 ≤ val (d i) s := le_iff.mp (hp i) s
    by_cases hc : ∀ i ∈ J, 1/2 < val (event i (m+1) (p i)).val s
    · have hps : val f p = val f s := ht.agree p s
        (fun i hi => agree_of_event (Nat.succ_pos m) _ _ _ (hc i hi))
      rw [hps]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Finset.sum_nonneg hn))
    · push Not at hc
      obtain ⟨i,hi,hle⟩ := hc
      have hb : (1/2 : ℝ) ≤ ∑ j ∈ J, val (d j) s := by
        refine le_trans ?_ (Finset.single_le_sum hn hi)
        rw [show d i = _ from rfl, val_sub, val_one]
        linarith
      nlinarith [(abs_le.mp (val_abs_le f s)).2, (abs_le.mp (val_abs_le f p)).1, norm_nonneg f]
  have hl := positive_mono hx hu
  simpa only [map_add, map_smul, map_sum, he, Finset.sum_const_zero, smul_eq_mul, mul_zero,
    add_zero] using hl

/-- The state with prescribed deterministic labels agrees on every table
with the evaluation at those labels. -/
theorem concentration (hx : 0 ≤ x) {p : Point} (h : Full x p) (f : Table) :
    x f = val f p * x one := by
  apply le_antisymm (concentration_le hx h f)
  have he := concentration_le hx h (-f)
  rw [map_neg, val_neg, neg_mul] at he
  exact neg_le_neg_iff.mp he

def delta (p : Point) : E :=
  LinearMap.mkContinuous
    ({ toFun := fun f => val f p
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Table →ₗ[ℝ] ℝ)
    1 (fun f => by rw [one_mul, Real.norm_eq_abs]; exact val_abs_le f p)

@[simp] theorem delta_apply (p : Point) (f : Table) : delta p f = val f p := rfl
theorem delta_pos (p : Point) : 0 ≤ delta p := dual_pos.mpr fun _ h => le_iff.mp h p

theorem delta_norm (p : Point) : ‖delta p‖ = 1 := by rw [← norm_positive (delta_pos p)]; rfl

theorem delta_atom (p : Point) : Atom (delta p) := by
  refine ⟨delta_pos p, norm_ne_zero_iff.mp (by rw [delta_norm]; norm_num), ?_⟩
  intro y hy hy'
  have hu : Full y p := by
    intro i m _
    have hl := dual_le.mp hy' _ (sub_nonneg.mpr (event i m (p i)).property.2)
    rw [map_sub, map_sub, delta_apply, delta_apply, event_self, val_one, sub_self] at hl
    exact le_antisymm (positive_mono hy (event _ _ _).property.2) (sub_nonpos.mp hl)
  refine ⟨y one, ⟨dual_pos.mp hy _ one_nonneg, dual_le.mp hy' _ one_nonneg⟩, ?_⟩
  ext f
  rw [smul_apply, smul_eq_mul, delta_apply, concentration hy hu f, mul_comm]

theorem delta_injective : Function.Injective delta := by
  intro p q hpq
  funext i
  have he (m : ℕ) (hm : 1 ≤ m) : Agree m (p i) (q i) := by
    apply agree_of_event hm i q (p i)
    rw [← delta_apply, ← hpq, delta_apply, event_self]
    norm_num
  by_cases hh : p i = q i
  · exact hh
  obtain ⟨a,b,ha,hb,_⟩ := (he 1 le_rfl).resolve_left hh
  rw [ha,hb]
  apply congrArg Sum.inr
  funext n
  obtain ⟨a',b',ha',hb',hw⟩ := (he (n+1) (Nat.succ_pos n)).resolve_left hh
  rw [ha, Sum.inr.injEq] at ha'
  rw [hb, Sum.inr.injEq] at hb'
  subst a' b'
  exact congrFun hw ⟨n,by omega⟩

/-- All positive norm-one atoms, in both directions and with uniqueness. -/
theorem labels (x : E) : Atom x ∧ ‖x‖ = 1 ↔ ∃! p : Point, x = delta p := by
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨p,hp⟩ := exists_full hx
    have he : x = delta p := by
      ext f
      rw [delta_apply, concentration hx.1 hp f, norm_positive hx.1, hn, mul_one]
    exact ⟨p, he, fun q hq => delta_injective (hq.symm.trans he)⟩
  · rintro ⟨p,rfl,_⟩
    exact ⟨delta_atom p, delta_norm p⟩

theorem atom_scalar (hx : Atom x) : ∃! p : Point, x = ‖x‖ • delta p := by
  obtain ⟨p, hp⟩ := exists_full hx
  have he : x = ‖x‖ • delta p := by
    ext f
    rw [smul_apply, smul_eq_mul, delta_apply, concentration hx.1 hp f, norm_positive hx.1, mul_comm]
  exact ⟨p, he, fun q hq => delta_injective (smul_right_injective E
    (norm_ne_zero_iff.mpr hx.2.1) (hq.symm.trans he))⟩

end BL.A3.Grid
