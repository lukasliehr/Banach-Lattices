import Lean_Code.Approximation.Apply.Table
import Lean_Code.Approximation.Apply.Cost
import Lean_Code.Approximation.Product.Cover
import Lean_Code.Approximation.Weighted.Estimates

/-!
# The actual prefix and rectangle vectors

These identities use only the pointwise product partitions, including
the two signs on a given label. The additional norm estimates enter
only in the proof of summable cost.
-/

open Filter MeasureTheory Set Topology
noncomputable section

namespace BL.A1.Apply

variable (D : Weighted μ RectIndex) (C : ∀ n, Codes n)

def cellVec (n : ℕ) (p : Prefix n) : D.X :=
  D.indic (measurableSet_cell n p)

def cellForm (n : ℕ) (p : Prefix n) : D.X →L[ℝ] ℝ :=
  dual D (cellVec D n p)

def rectVec (n : ℕ) (j : Rect n) : D.X :=
  D.indic (measurableSet_A C n j)

def rectForm (n : ℕ) (j : Rect n) : D.X →L[ℝ] ℝ :=
  (16 / d (n+1) : ℝ) • dual D (D.indic (measurableSet_B C n j))

theorem cellForm_eq (n : ℕ) (p : Prefix n) :
    cellForm D n p = D.integral (measurableSet_cell n p) := rfl

theorem rectForm_eq (n : ℕ) (j : Rect n) :
    rectForm D C n j = (16 / d (n+1) : ℝ) • D.integral (measurableSet_B C n j) := rfl

theorem cell_ae (n : ℕ) (p : Prefix n) : Represents D (cell n p) (cellVec D n p) :=
  D.indic_ae _

theorem signed_cells (n : ℕ) (z : Prefix n → ℝ) (hz : ∀ p, |z p| ≤ 1) :
    ‖∑ p, z p • cellVec D n p‖ ≤ D.bound := by
  refine le_trans (D.norm_le_of_ae _ zero_le_one ?_) (one_mul D.bound).le
  filter_upwards [table D (pref n) (cellVec D n) (cell_ae D n) z] with ω hω
  rw [hω]
  exact hz _

theorem signed_forms (n : ℕ) (z : Prefix n → ℝ) (hz : ∀ p, |z p| ≤ 1) :
    ‖∑ p, z p • cellForm D n p‖ ≤ D.bound :=
  (dual_sum D (cellVec D n) z).trans (signed_cells D n z hz)

theorem cell_norm (n : ℕ) (p : Prefix n) :
    ‖cellForm D n p‖ ≤ Real.sqrt (1 / (Fintype.card (Prefix n) : ℝ)) := by
  rw [cellForm_eq, ← measureReal_cell n p]
  exact D.norm_integral_le _

theorem mass (n : ℕ) : ∑ p, cellForm D n p (cellVec D n p) = 1 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (prefix_mass n)
  intro p _
  exact ((cell_ae D n p).mass (measurableSet_cell n p)).trans (measureReal_cell n p)

theorem rect_zero (n : ℕ) (j : Rect n) : rectForm D C n j (rectVec D C n j) = 0 := by
  have ha : Represents D (A C n j) (rectVec D C n j) := D.indic_ae _
  have hb : Represents D (B C n j) (D.indic (measurableSet_B C n j)) := D.indic_ae _
  rw [rectForm, smul_apply, hb.off_diagonal ha (measurableSet_B C n j)
    (disjoint_AB C n j), smul_zero]

theorem split_cell (n : ℕ) (p : Prefix n) :
    cellVec D n p = ∑ i : Prefix (n+1), hit (parent i) p • cellVec D (n+1) i := by
  apply table_eq D (pref (n+1)) (cellVec D (n+1)) (cell_ae D (n+1))
  refine Filter.EventuallyEq.trans (cell_ae D n p) (Filter.EventuallyEq.of_eq ?_)
  funext ω
  classical
  by_cases hh : p = pref n ω
  · subst p; simp [hit]
  · simp [hit, hh, Ne.symm hh]

theorem split_integral (n : ℕ) (p : Prefix n) :
    cellForm D n p = ∑ i : Prefix (n+1), hit (parent i) p • cellForm D (n+1) i := by
  simp only [cellForm, split_cell D n p, map_sum, map_smul]

theorem split_left (n : ℕ) (j : Rect n) :
    rectVec D C n j = ∑ i, a C n j i • cellVec D (n+1) i := by
  apply table_eq D (pref (n+1)) (cellVec D (n+1)) (cell_ae D (n+1))
  exact (D.indic_ae (measurableSet_A C n j)).trans
    (Filter.EventuallyEq.of_eq (funext (fun x => (a_pref C n j x).symm)))

theorem split_right (n : ℕ) (j : Rect n) :
    rectForm D C n j = ∑ i, b C n j i • cellForm D (n+1) i := by
  have hv : Represents D (B C n j) (D.indic (measurableSet_B C n j)) := D.indic_ae _
  have he : (16 / d (n+1) : ℝ) • D.indic (measurableSet_B C n j) =
      ∑ i, b C n j i • cellVec D (n+1) i := by
    apply table_eq D (pref (n+1)) (cellVec D (n+1)) (cell_ae D (n+1))
    exact (hv.smul _).trans
      (Filter.EventuallyEq.of_eq (funext (fun x => (b_pref C n j x).symm)))
  simp only [rectForm, cellForm, ← map_smul (dual D), he, map_sum]

end BL.A1.Apply
