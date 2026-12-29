import Lean_Code.AB.Tree

/-! # Local covering infima and their estimates -/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace BL.AB

/-- Only one direction of homogeneity is needed on local terms. -/
structure SolidGauge (r : Gauge) : Prop where
  nn : ∀ f, 0 ≤ r f
  add : ∀ f g, r (f + g) ≤ r f + r g
  scale : ∀ (c : ℝ) f, r (c • f) ≤ |c| * r f
  solid : ∀ f g, |f| ≤ |g| → r f ≤ r g

theorem SolidGauge.toNorm {r : Gauge} (hr : SolidGauge r)
    (sep : ∀ f, r f = 0 → f = 0) : LatticeNorm r := by
  refine ⟨hr.nn, hr.add, fun c f => le_antisymm (hr.scale _ _) ?_, hr.solid, sep⟩
  by_cases hc : c = 0
  · rw [hc, abs_zero, zero_mul]
    exact hr.nn _
  have h := hr.scale c⁻¹ (c • f)
  rw [inv_smul_smul₀ hc, abs_inv] at h
  exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h

def eval (l : Entries) (v : Code) := dot l (fun t => mark t v)

def cover (n : Level) (l : Entries) (f : E) : Prop :=
  ∀ v, |f (point n v)| ≤ eval l v

def cost (L : ℝ) (n : Level) (j : ℕ) (l : Entries) := dot l (weight L n j)

def piece (L : ℝ) (n : Level) (j : ℕ) (f : E) :=
  sInf (cost L n j '' {l | cover n l f})

def localCoeff (n : Level) (f : E) : ℝ≥0 := ⟨localMax n f, localMax_nonneg n f⟩

lemma root_cover (n : Level) (f : E) :
    cover n [([], localCoeff n f)] f := by
  intro v
  rw [eval, dot_cons, dot_nil, mark_nil, mul_one, add_zero]
  exact point_le_max n f v

variable {L : ℝ} (hL : 1 < L)

lemma cover_nonempty (n : Level) (j : ℕ) (f : E) :
    (cost L n j '' {l | cover n l f}).Nonempty :=
  ⟨_, mem_image_of_mem _ (root_cover n f)⟩

lemma le_piece {b : ℝ} {n : Level} {j : ℕ} {f : E}
    (h : ∀ l, cover n l f → b ≤ cost L n j l) : b ≤ piece L n j f := by
  refine le_csInf (cover_nonempty n j f) ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

include hL

lemma cost_bdd (n : Level) (j : ℕ) (f : E) : BddBelow (cost L n j '' {l | cover n l f}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨l, _, rfl⟩
  exact dot_nonneg l (weight_nn hL _ _)

lemma piece_le {n : Level} (j : ℕ) {f : E} {l : Entries} (hl : cover n l f) :
    piece L n j f ≤ cost L n j l :=
  csInf_le (cost_bdd hL n j f) (mem_image_of_mem _ hl)

omit hL in
lemma choose_cover (n : Level) (j : ℕ) (f : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : Entries, cover n l f ∧ cost L n j l < piece L n j f + ε := by
  obtain ⟨_, ⟨l, hl, rfl⟩, h⟩ := exists_lt_of_csInf_lt (cover_nonempty (L := L) n j f)
    (show piece L n j f < _ from lt_add_of_pos_right _ hε)
  exact ⟨l, hl, h⟩

lemma piece_root (n : Level) (j : ℕ) (f : E) :
    piece L n j f ≤ D L (min n.val j) * localMax n f := by
  have h := piece_le hL j (root_cover n f)
  rw [cost, dot_cons, weight_root, dot_nil, add_zero, mul_comm] at h
  exact h

lemma piece_norm (n : Level) (j : ℕ) (f : E) : piece L n j f ≤ ‖f‖ :=
  (piece_root hL _ _ _).trans ((mul_le_of_le_one_left (localMax_nonneg _ _) (D_le hL _)).trans
    (localMax_norm n f))

lemma piece_floor (n : Level) (j : ℕ) (f : E) :
    D L n.val * localMax n f ≤ piece L n j f := by
  apply le_piece
  intro l hl
  rw [mul_comm, ← le_div_iff₀ (D_pos hL _)]
  apply localMax_le
  intro v
  rw [le_div_iff₀ (D_pos hL _), mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (hl v) (D_pos hL _).le)
  unfold eval cost
  rw [← dot_mul]
  exact dot_mono l fun t =>
    (mul_le_of_le_one_right (D_pos hL _).le (mark_le t v)).trans (weight_min hL _ _ t)

lemma piece_nn (n : Level) (j : ℕ) (f : E) : 0 ≤ piece L n j f :=
  (mul_nonneg (D_pos hL _).le (localMax_nonneg _ _)).trans (piece_floor hL n j f)

lemma piece_valid (n : Level) (j : ℕ) : SolidGauge (piece L n j) := by
  refine ⟨piece_nn hL n j, ?_, ?_, ?_⟩
  · intro f g
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨l, hl, hl'⟩ := choose_cover (L := L) n j f (half_pos hε)
    obtain ⟨k, hk, hk'⟩ := choose_cover (L := L) n j g (half_pos hε)
    have hc : cover n (l ++ k) (f + g) := by
      intro v
      rw [ContinuousMap.add_apply, eval, dot_append]
      exact (abs_add_le _ _).trans (add_le_add (hl v) (hk v))
    apply le_trans (piece_le hL j hc)
    rw [cost, dot_append]
    unfold cost at hl' hk'
    linarith
  · intro c f
    by_cases hc : c = 0
    · subst c
      simpa using piece_norm hL n j (0 : E)
    rw [← div_le_iff₀' (abs_pos.mpr hc)]
    apply le_piece
    intro l hl
    let a : ℝ≥0 := ⟨|c|, abs_nonneg _⟩
    have hc' : cover n (l.map (fun p => (p.1, a * p.2))) (c • f) := by
      intro v
      rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, eval, dot_scale]
      exact mul_le_mul_of_nonneg_left (hl v) (abs_nonneg _)
    rw [div_le_iff₀' (abs_pos.mpr hc)]
    have h := piece_le hL j hc'
    rwa [cost, dot_scale] at h
  · intro f g hfg
    apply le_piece
    intro l hl
    apply piece_le hL
    intro v
    exact (show |f (point n v)| ≤ |g (point n v)| from
      ContinuousMap.le_def.mp hfg (point n v)).trans (hl v)

lemma piece_dec (n : Level) (j : ℕ) (f : E) : piece L n (j+1) f ≤ piece L n j f := by
  apply le_piece
  intro l hl
  exact (piece_le hL _ hl).trans (dot_mono l (weight_dec hL _ _))

lemma piece_factor (n : Level) (j : ℕ) (f : E) :
    piece L n j f ≤ L * piece L n (j+1) f := by
  rw [← div_le_iff₀' (zero_lt_one.trans hL)]
  apply le_piece
  intro l hl
  rw [div_le_iff₀' (zero_lt_one.trans hL)]
  apply le_trans (piece_le hL j hl)
  unfold cost
  rw [← dot_mul]
  exact dot_mono l (weight_factor hL _ _)

end BL.AB
