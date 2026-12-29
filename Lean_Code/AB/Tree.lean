import Lean_Code.AB.Interval

/-!
# Tree indicators and finite sums

Paths are reversed lists. Costs stop decreasing at the height of the
interval. Deeper paths are harmless since their indicators decrease
and a height-level ancestor has the same cost.
-/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace BL.AB

abbrev Path := List ℕ
abbrev Entries := List (Path × ℝ≥0)

/-- Index zero of a code is reserved for locating the plateau. -/
def key (t : Path) := Encodable.encode t + 1

lemma key_inj : Function.Injective key := fun _ _ h =>
  Encodable.encode_injective (Nat.succ.inj h)

def mark : Path → Code → ℝ
  | [], _ => 1
  | m :: t, v => if v (key t) ≤ m then mark t v else 0

@[simp] lemma mark_nil (v : Code) : mark [] v = 1 := rfl
@[simp] lemma mark_cons (m : ℕ) (t : Path) (v : Code) :
    mark (m :: t) v = if v (key t) ≤ m then mark t v else 0 := rfl

lemma mark_cases (t : Path) (v : Code) : mark t v = 0 ∨ mark t v = 1 := by
  induction t with
  | nil => exact Or.inr rfl
  | cons m t ih => rw [mark_cons]; split <;> simp [ih]

lemma mark_nn (t : Path) (v : Code) : 0 ≤ mark t v :=
  (mark_cases t v).elim (fun h => h.ge) (fun h => h ▸ zero_le_one)

lemma mark_le (t : Path) (v : Code) : mark t v ≤ 1 :=
  (mark_cases t v).elim (fun h => h ▸ zero_le_one) (fun h => h.le)

lemma mark_anti (t : Path) {v w : Code} (h : v ≤ w) : mark t w ≤ mark t v := by
  induction t with
  | nil => exact le_rfl
  | cons m t ih =>
    rw [mark_cons, mark_cons]
    split_ifs with hw hv
    · exact ih
    · exact (hv ((h _).trans hw)).elim
    · exact mark_nn _ _
    · exact le_rfl

lemma mark_child (t : Path) (m : ℕ) (v : Code) : mark (m :: t) v ≤ mark t v := by
  rw [mark_cons]
  split
  · exact le_rfl
  · exact mark_nn _ _

lemma mark_mono (t : Path) (v : Code) : Monotone fun m => mark (m :: t) v := by
  intro i j hij
  simp only [mark_cons]
  split_ifs with hi hj
  · exact le_rfl
  · exact (hj (hi.trans hij)).elim
  · exact mark_nn _ _
  · exact le_rfl

private def needed : Path → ℕ
  | [] => 0
  | _ :: t => max (key t + 1) (needed t)

private lemma mark_dep (t : Path) {v w : Code} (h : ∀ i < needed t, w i = v i) :
    mark t w = mark t v := by
  induction t with
  | nil => rfl
  | cons m t ih =>
    rw [mark_cons, mark_cons, h (key t) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)),
      ih (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]

lemma mark_open (n : Level) (v : Code) (P : Finset Path) :
    ∃ U : Set X, IsOpen U ∧ point n v ∈ U ∧ U ⊆ I n.val ∧
      ∀ w, point n w ∈ U → ∀ t ∈ P, mark t w = mark t v := by
  obtain ⟨U, hU, hv, hs, ht⟩ := point_open n v (P.sup needed)
  exact ⟨U, hU, hv, hs, fun w hw t hm => mark_dep t fun i hi =>
    ht w hw i (lt_of_lt_of_le hi (Finset.le_sup hm))⟩

def D (L : ℝ) (i : ℕ) := (L⁻¹)^i

def weight (L : ℝ) (n : Level) (j : ℕ) (t : Path) := D L (min n.val (t.length + j))

section Cost
variable {L : ℝ} (hL : 1 < L)

@[simp] lemma D_zero (L : ℝ) : D L 0 = 1 := by simp [D]

@[simp] lemma weight_root (L : ℝ) (n : Level) (j : ℕ) :
    weight L n j [] = D L (min n.val j) := by simp [weight]

@[simp] lemma weight_child (L : ℝ) (n : Level) (j m : ℕ) (t : Path) :
    weight L n j (m :: t) = weight L n (j+1) t := by
  simp only [weight, List.length_cons, Nat.succ_add, Nat.add_succ]

include hL

lemma D_pos (i) : 0 < D L i :=
  pow_pos (inv_pos.mpr (zero_lt_one.trans hL)) _

lemma D_anti : Antitone (D L) :=
  fun _ _ h => pow_le_pow_of_le_one (inv_pos.mpr (zero_lt_one.trans hL)).le
    (inv_le_one_of_one_le₀ hL.le) h

lemma D_le (i) : D L i ≤ 1 := (D_anti hL (Nat.zero_le i)).trans_eq (D_zero L)

lemma D_succ (i) : L * D L (i+1) = D L i := by
  unfold D
  rw [pow_succ, mul_left_comm, mul_inv_cancel₀ (zero_lt_one.trans hL).ne', mul_one]

lemma D_tendsto : Tendsto (D L) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (zero_lt_one.trans hL)).le
    (inv_lt_one_of_one_lt₀ hL)

lemma weight_min (n : Level) (j : ℕ) (t : Path) : D L n.val ≤ weight L n j t :=
  D_anti hL (min_le_left _ _)

lemma weight_nn (n : Level) (j : ℕ) (t : Path) : 0 ≤ weight L n j t :=
  (D_pos hL _).le

lemma weight_le (n : Level) (j : ℕ) (t : Path) : weight L n j t ≤ 1 := D_le hL _

lemma weight_parent (n : Level) (j : ℕ) (t : Path) :
    weight L n (j+1) t.tail ≤ weight L n j t := by
  cases t with
  | nil => simp only [List.tail_nil, weight_root]; exact D_anti hL (min_le_min_left _ (Nat.le_succ j))
  | cons m t => simp

lemma weight_dec (n : Level) (j : ℕ) (t : Path) :
    weight L n (j+1) t ≤ weight L n j t :=
  D_anti hL (min_le_min_left _ (Nat.le_succ _))

lemma weight_factor (n : Level) (j : ℕ) (t : Path) :
    weight L n j t ≤ L * weight L n (j+1) t := by
  have hh : min n.val (t.length + (j + 1)) ≤ min n.val (t.length + j) + 1 := by omega
  calc
    _ = L * D L (min n.val (t.length + j) + 1) := (D_succ hL _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (D_anti hL hh) (zero_lt_one.trans hL).le

end Cost

def dot (l : Entries) (h : Path → ℝ) : ℝ :=
  (l.map (fun p => (p.2 : ℝ) * h p.1)).sum

@[simp] lemma dot_nil (h : Path → ℝ) : dot [] h = 0 := rfl

@[simp] lemma dot_cons (t : Path) (a : ℝ≥0) (l : Entries) (h : Path → ℝ) :
    dot ((t,a) :: l) h = (a : ℝ) * h t + dot l h := by simp [dot]

lemma dot_append (l k : Entries) (h : Path → ℝ) :
    dot (l ++ k) h = dot l h + dot k h := by simp [dot]

lemma dot_mono (l : Entries) {h k : Path → ℝ} (hle : ∀ t, h t ≤ k t) :
    dot l h ≤ dot l k := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    rw [dot_cons, dot_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle _) a.property) ih

lemma dot_nonneg (l : Entries) {h : Path → ℝ} (hn : ∀ t, 0 ≤ h t) : 0 ≤ dot l h := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    rw [dot_cons]
    exact add_nonneg (mul_nonneg a.property (hn t)) ih

lemma dot_mul (l : Entries) (c : ℝ) (h : Path → ℝ) :
    dot l (fun t => c * h t) = c * dot l h := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    rw [dot_cons, dot_cons, ih, mul_add, mul_left_comm (a:ℝ)]

lemma dot_scale (l : Entries) (c : ℝ≥0) (h : Path → ℝ) :
    dot (l.map (fun p => (p.1, c * p.2))) h = (c:ℝ) * dot l h := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨t,a⟩ := p
    simp only [List.map_cons, dot_cons, ih, NNReal.coe_mul, mul_add, mul_assoc]

lemma dot_push (l : Entries) (u : Path → Path) (h : Path → ℝ) :
    dot (l.map (fun p => (u p.1, p.2))) h = dot l (fun t => h (u t)) := by
  simp [dot, Function.comp_def]

lemma dot_finite (P : Finset Path) (c : Path → ℝ≥0) (h : Path → ℝ) :
    dot (P.toList.map (fun t => (t, c t))) h = ∑ t ∈ P, (c t : ℝ) * h t := by
  simp [dot, Function.comp_def]

end BL.AB
