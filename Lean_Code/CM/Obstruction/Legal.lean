import Lean_Code.CM.Obstruction.Tests

/-! Legal evaluations arbitrarily far out in the block partition. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM
namespace Probe

variable {m : ℕ}

structure Diagonal (P : Row m →L[ℝ] Row 0) : Prop where
  col : ∀ i, Tendsto (Row.fst (P (Row.basis m i))) atTop (𝓝 0)
  diag : Tendsto (fun i => Row.fst (P (Row.basis m i)) i) atTop (𝓝 1)

def ν (P : Row m →L[ℝ] Row 0) (t : FinPt) : Row m →L[ℝ] ℝ :=
  ((El.coord (rowSpec 0) (.inr (none, finitePt t))) - (El.coord (rowSpec 0) (.inr (none,origin base)))).comp P

theorem ν_apply (P : Row m →L[ℝ] Row 0) (t : FinPt) (x : Row m) :
    ν P t x = Row.aux (P x) none (finitePt t) - Row.aux (P x) none (origin base) := rfl

theorem ν_norm (P : Row m →L[ℝ] Row 0) (t : FinPt) : ‖ν P t‖ ≤ 2*‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [Real.norm_eq_abs, ν_apply, two_mul, add_mul]
  exact (abs_sub ..).trans (add_le_add
    ((Row.aux_le _ _ _).trans (P.le_opNorm _)) ((Row.aux_le _ _ _).trans (P.le_opNorm _)))

theorem ν_null (P : Row m →L[ℝ] Row 0) {t : ℕ → FinPt}
    (ht : Pairwise (fun i j => Disjoint (t i).2 (t j).2)) (x : Row m) :
    Tendsto (fun i => ν P (t i) x) atTop (𝓝 0) :=
  (Row.trace_one (P x) none).vanish ht

def φ (P : Row m →L[ℝ] Row 0) (i : ℕ) : Row m →L[ℝ] ℝ :=
  ((El.coord (rowSpec 0) (.inl i)) - (El.coord (rowSpec 0) (.inr (none,origin base)))).comp P

theorem φ_apply (P : Row m →L[ℝ] Row 0) (i : ℕ) (x : Row m) :
    φ P i x = Row.fst (P x) i - Row.aux (P x) none (origin base) := rfl

theorem φ_basis {P : Row m →L[ℝ] Row 0} (hp : Diagonal P) (i n : ℕ) :
    φ P n (Row.basis m i) = Row.fst (P (Row.basis m i)) n := by
  rw [φ_apply, show origin base = origin (point none) from rfl, (Row.trace_one (P (Row.basis m i)) none).at_origin, Free.tr, Free.filt,
    ((hp.col i).mono_left (point none).property).limUnder_eq, sub_zero]

theorem φ_col {P : Row m →L[ℝ] Row 0} (hp : Diagonal P) (s : Finset ℕ) :
    Tendsto (fun n => |φ P n (∑ j ∈ s, Row.basis m j)|) atTop (𝓝 0) := by
  simp_rw [map_sum, φ_basis hp]
  simpa only [Finset.sum_const_zero,abs_zero] using
    (tendsto_finsetSum s fun i _ => hp.col i).abs

theorem φ_trace (P : Row m →L[ℝ] Row 0) (x : Row m) :
    Trace base (fun i => |φ P i x|) (fun u =>
      |Row.aux (P x) none u - Row.aux (P x) none (origin base)|) := by
  let c := Row.aux (P x) none (origin base)
  have he := (Row.trace_one (P x) none).add (Trace.const base (-c))
  refine (he.sup (he.scale (-1))).congr ?_ ?_
  · intro i
    simp only [φ_apply,c,sub_eq_add_neg,neg_one_mul,abs_eq_max_neg]
  · intro u
    simp only [c,sub_eq_add_neg,neg_one_mul,abs_eq_max_neg]

def Legal (P : Row m →L[ℝ] Row 0) (b : Labels) (W : Set ℕ) (i : ℕ) (t : FinPt) : Prop :=
  ∃ (hb : Valid b) (A : Set ℕ), A ⊆ block i ∩ W ∧ A.Infinite ∧
    3/4 < |ν P t (test m hb A)|

theorem legal {P : Row m →L[ℝ] Row 0} (hp : Diagonal P)
    (b : Labels) (W : Set ℕ) (hb : Valid b) (hW : W ∈ base.val)
    (F : Finset (Set ℕ)) (k : ℕ) :
    ∃ i ≥ k, ∃ t, Disjoint t.2 F ∧ Legal P b W i t := by
  have ha : ∀ᶠ n in base.filt, n ∈ W ∧ ∀ A ∈ F, A ∉ base.val → n ∉ A := by
    refine Filter.Eventually.and hW ((eventually_all_finset F).mpr fun A _ => ?_)
    by_cases h : A ∈ base.val
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    · exact (show ∀ᶠ n in base.filt, n ∉ A from Ultrafilter.compl_mem_iff_notMem.mpr h).mono
        (fun _ hn _ => hn)
  obtain ⟨i,hi,hD⟩ := base_block (s := {n | n ∈ W ∧ ∀ A ∈ F, A ∉ base.val → n ∉ A}) ha k
  have hd : ∀ᶠ n in atTop, 15/16 ≤ |φ P n (Row.basis m n)| := by
    filter_upwards [hp.diag.eventually (lt_mem_nhds (show (15:ℝ)/16 < 1 by norm_num))]
      with n hn
    rw [φ_basis hp]
    exact hn.le.trans (le_abs_self _)
  have hs (s : Finset ℕ) : ∀ᶠ n in atTop, |φ P n (∑ j ∈ s, Row.basis m j)| ≤ 1/32 :=
    (φ_col hp s).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨A,hsub,hinf,hd'⟩ := Sparse.select (sparse m) (tests m hb) (φ P) hD
    (by norm_num : (0:ℝ) < 1/32) hd hs
  obtain ⟨r,hr⟩ := Free.of_infinite hinf
  let x := test m hb A
  let f (n : ℕ) := |φ P n x|
  have hfb : Bounded f := by
    refine ⟨2 * ‖P x‖,by positivity,fun n => ?_⟩
    rw [show f n = _ from rfl,abs_abs,φ_apply,two_mul]
    exact (abs_sub ..).trans (add_le_add (Row.fst_le _ _) (Row.aux_le _ _ _))
  have hl : 15/16-3*(1/32) ≤ r.tr f := ge_of_tendsto (r.tends hfb)
    ((show ∀ᶠ n in r.filt, n ∈ A from hr).mono hd')
  have hF : ∀ B ∈ F, B ∉ base.val → B ∉ r.val := by
    intro B hB hB' hBr
    obtain ⟨n,hn,hn'⟩ := Ultrafilter.nonempty_of_mem
      (show A ∩ B ∈ r.val from inter_mem hr hBr)
    exact (hsub hn).2.2 B hB hB' hn'
  -- Bit strings can be truncated to exclude the unused coordinates in F as well.
  have he := φ_trace P x
  obtain ⟨t,ht,ht'⟩ := he.approximate r hF (r.tends hfb) (b := 3/4) (by linarith)
  exact ⟨i,hi,t,ht,hb,A,fun _ hn => ⟨(hsub hn).1,(hsub hn).2.1⟩,hinf,ht'⟩

end Probe
end BL.CM
