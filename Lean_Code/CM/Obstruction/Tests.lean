import Lean_Code.CM.Obstruction.Phillips

/-! Legal tests for a diagonal map. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM
namespace Probe

abbrev Labels := Off → Set ℕ
def Valid (b : Labels) : Prop := ∀ a, b a ∉ (point (some a)).val

def label (b : Labels) (A : Set ℕ) : Orbit → Set ℕ
  | none => A
  | some a => if A ⊆ b a then b a else A

theorem label_superset (b : Labels) (A : Set ℕ) (q : Orbit) : A ⊆ label b A q := by
  cases q
  · exact Set.Subset.rfl
  · simp only [label]; split <;> first | assumption | exact Set.Subset.rfl

theorem label_out {b : Labels} (hb : Valid b) (A : Set ℕ) (q : Orbit)
    (h : A ∉ (point q).val) : label b A q ∉ (point q).val := by
  cases q
  · exact h
  · simp only [label]; split <;> first | exact h | exact hb _

def bit (b : Labels) (A : Set ℕ) (q : Orbit) (u : Pt) : ℝ :=
  if A ∈ (point q).val then
    if Aᶜ ∈ u.2 then 0 else 1
  else if A ∈ u.1.val ∧ label b A q ∈ u.2 then 1 else 0

theorem bit_le (b : Labels) (A : Set ℕ) (q : Orbit) (u : Pt) : |bit b A q u| ≤ 1 := by
  unfold bit
  split_ifs <;> simp

theorem bit_trace {b : Labels} (hb : Valid b) (A : Set ℕ) (q : Orbit) :
    Trace (point q) (flag A) (bit b A q) := by
  intro r L ha
  refine ⟨_,flag_tends A r,tendsto_const_nhds.congr' ?_⟩
  by_cases h : A ∈ (point q).val
  · filter_upwards [ha.2 _ (Ultrafilter.compl_notMem_iff.mpr h)] with u hu
    by_cases hr : A ∈ r.val <;> simp [bit,h,hu,Ultrafilter.compl_mem_iff_notMem,hr]
  have hx := ha.2 _ (label_out hb A q h)
  rcases ha.1 with hr|hr
  · subst r
    filter_upwards [hx] with u hu
    simp [bit,h,hu,label_out hb _ _ h]
  · filter_upwards [hx,hr] with u hu he
    by_cases hv : A ∈ r.val
    · have hlabel : label b A q ∈ r.val := mem_of_superset hv (label_superset b A q)
      simp [bit,h,hu,he,hv,hlabel]
    · simp [bit,h,he,hv]

def test (m : ℕ) {b : Labels} (hb : Valid b) (A : Set ℕ) : Row m :=
  Row.make m (flag A) (fun q u => wt m q * bit b A q u)
    (fun q => (bit_trace hb A q).scale _) zero_le_one (flag_le A)
    (fun q u => by rw [abs_mul,abs_of_nonneg (wt_nn m q)]
                   exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le m q)).trans
                     (bit_le b A q u))

@[simp] theorem test_fst (m) {b} (hb : Valid b) (A i) :
    Row.fst (test m hb A) i = flag A i := rfl
@[simp] theorem test_aux (m) {b} (hb : Valid b) (A q u) :
    Row.aux (test m hb A) q u = wt m q * bit b A q u := rfl

theorem sparse (m : ℕ) : Sparse.UnitSums (Row.basis m) := by
  intro s c hc
  apply Row.order_bound _ zero_le_one
  · intro n
    simp only [Row.fst_sum,Row.fst_smul,Row.fst_basis]
    exact Sparse.signed_single _ _ hc _
  · simp

theorem bit_sum {b : Labels} (A : Sparse.Branch → Set ℕ)
    (hA : Pairwise (fun i j => (A i ∩ A j).Finite)) (s : Finset Sparse.Branch)
    (c : Sparse.Branch → ℝ) (hc : ∀ i, |c i| ≤ 1) (q : Orbit) (u : Pt) :
    |∑ i ∈ s, c i * bit b (A i) q u| ≤ 2 := by
  have huniq (r : Free) {i j : Sparse.Branch} (hne : i ≠ j) (hi : A i ∈ r.val) :
      A j ∉ r.val := fun hj => Free.large (r := r) (inter_mem hi hj) (hA hne)
  let f (i : Sparse.Branch) := c i * bit b (A i) q u
  have hf (i : Sparse.Branch) : |f i| ≤ 1 := by
    rw [show f i = _ from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc _)).trans (bit_le _ _ _ _)
  let p (i : Sparse.Branch) := A i ∈ (point q).val
  have h1 : |∑ i ∈ s with p i, f i| ≤ 1 := by
    apply Sparse.at_most_one _ _ hf
    intro i hi j hj hne _
    exact (huniq (point q) hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2).elim
  have h2 : |∑ i ∈ s with ¬ p i, f i| ≤ 1 := by
    apply Sparse.at_most_one _ _ hf
    intro i hi j hj hne he
    have hu : A i ∈ u.1.val := by
      by_contra hv
      simp [f,bit,show A i ∉ (point q).val from (Finset.mem_filter.mp hi).2,hv] at he
    simp [f,bit,show A j ∉ (point q).val from (Finset.mem_filter.mp hj).2,huniq u.1 hne hu]
  change |∑ i ∈ s, f i| ≤ 2
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  exact (abs_add_le ..).trans ((add_le_add h1 h2).trans (by norm_num))

theorem tests (m : ℕ) {b} (hb : Valid b) : Sparse.Tests (test m hb) (Row.basis m) := by
  intro A hA s N hs c hc
  apply Row.order_bound _ (by norm_num)
  · intro n
    simp only [Sparse.Trim,Row.fst_sum,Row.fst_smul,Row.fst_sub,Row.fst_basis,test_fst]
    exact (Sparse.signed_trim _ _ _ hs _ hc _).trans (by norm_num)
  · intro q u
    simp only [Sparse.Trim,Row.aux_sum,Row.aux_smul,Row.aux_sub,Row.aux_basis,Finset.sum_const_zero,
      sub_zero,test_aux]
    simp_rw [mul_left_comm (c _) (wt m q)]
    rw [← Finset.mul_sum,abs_mul,abs_of_nonneg (wt_nn m q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le _ _)).trans (bit_sum _ hA _ _ hc _ _)

end Probe
end BL.CM
