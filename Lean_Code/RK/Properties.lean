import Lean_Code.RK.Interval

/-! # Recovering vertex inequalities, atomlessness and countable incompleteness -/

open Filter Topology Set Finset
noncomputable section
namespace BL.RK

variable {C I : Type}

namespace Y

theorem Good.child_bound {x : Y C} (h : Good x) (t : Vertex C) (a : ℝ)
    (hh : ∀ N : ℕ, ∃ n ≥ N, ∀ i, scale n * a ≤ x (child t n i)) : a ≤ x t := by
  by_contra! hlt
  let c := min (a - x t) 1
  have hc : 0 < c := lt_min (sub_pos.mpr hlt) zero_lt_one
  have hm := raw_row_null h t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4*c by positivity)))
  obtain ⟨n,hn,he⟩ := hh N
  refine not_lt.mpr ?_ (hN n hn)
  have heq : ∑ _ : K n, scale n * c = 1/4 * c := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,scale_row]
  rw [← heq]
  apply Finset.sum_le_sum
  intro i _
  simp only [inf_apply,abs_apply,base_child,delta_child]
  apply le_trans _ (le_abs_self _)
  apply le_min
  · have h₁ := mul_le_mul_of_nonneg_left (show c ≤ a - x t from min_le_left _ _)
      (scale_pos n).le
    rw [mul_sub] at h₁
    exact h₁.trans ((sub_le_sub_right (he i) _).trans (le_abs_self _))
  · exact (mul_le_of_le_one_right (scale_pos n).le (show c ≤ 1 from min_le_right _ _)).trans
      (le_abs_self _)

theorem Good.of_shift_le {x y : Y C} (h : Good x) (hh : shift y ≤ x) : y ≤ x :=
  le_def.mpr fun t => h.child_bound t (y t) (fun N => ⟨N,le_rfl,fun i =>
    le_def.mp hh (child t N i)⟩)

theorem root_ancestor (t : Vertex C) (n : ℕ) (i : K n) : root (child t n i) t = 0 := by
  classical
  apply lift_eq_zero_of_depth (d := t.2.length) _ _ le_rfl
  intro q hq
  have hne : q ≠ child t n i := by rintro rfl; simp [child] at hq
  simp [hne]

theorem root_child (p : Vertex C) (n : ℕ) (i : K n) :
    root p (child p n i) = scale n := by simpa using shell_child p 0 n i

theorem mask_mono {x : Y C} (h : 0 ≤ x) {S T : Set (Vertex C)} (hst : S ⊆ T) :
    mask S x ≤ mask T x := by
  rw [Y.le_def]
  intro p
  by_cases hp : p ∈ S
  · rw [mask_of_mem hp,mask_of_mem (hst hp)]
  · rw [mask_of_notMem hp]
    exact nonneg.mp (mask_nonneg T h) p

theorem shift_atom_le (t : Vertex C) : lift (shift (atom t)) ≤ root t := by
  rw [lift_shift]
  exact sub_le_self _ (atom_nonneg _)

end Y

open Y

namespace Family

variable (A : Family C I)

def sample (x : Y C) (s : Set (Vertex C)) (hs : s.Finite) : A.X :=
  ⟨lift (mask s x), A.U_space (lift_mem_U (mask_raw x hs))⟩

theorem sample_mono {x : Y C} (h : 0 ≤ x) {s t : Set (Vertex C)} (hs : s.Finite)
    (ht : t.Finite) (hst : s ⊆ t) : A.sample x s hs ≤ A.sample x t ht :=
  lift_mono (mask_mono h hst)

theorem sample_pos {x : Y C} (h : 0 ≤ x) (s : Set (Vertex C)) (hs : s.Finite) :
    0 ≤ A.sample x s hs := lift_pos (mask_nonneg s h)

theorem atomless (x : A.X) : ¬BL.IsLatticeAtom x := by
  intro h
  have hx : 0 ≤ x.val := h.1.le
  obtain ⟨t,ht⟩ : ∃ t, 0 < x.val t := by
    by_contra! hn
    exact h.1.not_ge (show x.val ≤ 0 from le_def.mpr hn)
  obtain ⟨n,i,hi⟩ : ∃ n i, 0 < x.val (child t n i) := by
    by_contra! hn
    have hh := A.good (A.space.neg_mem x.property)
    have h' := hh.child_bound t 0 fun N => ⟨N,le_rfl,fun i => by
      simpa using (hn N i)⟩
    rw [Y.neg_apply] at h'
    linarith
  let r : A.X := ⟨root (child t n i), A.U_space (root_U _)⟩
  have hr : 0 ≤ r := root_pos _
  obtain ⟨a,_,_,ha⟩ := h.2 (x ⊓ r) (le_inf h.1.le hr) inf_le_left
  have he (p) : min (x.val p) (root (child t n i) p) = a * x.val p :=
    congrArg (fun y : A.X => y.val p) ha
  have ht' := he t
  rw [root_ancestor,min_eq_right ht.le] at ht'
  have ha0 := (mul_eq_zero.mp ht'.symm).resolve_right ht.ne'
  have hi' := he (child t n i)
  rw [ha0,zero_mul] at hi'
  exact (lt_min hi (zero_lt_one.trans_le (root_here _))).ne hi'.symm

def evens (t : Vertex C) (N : ℕ) : A.X :=
  A.sample (shift (atom t)) (rows t {n | n < N ∧ Even n})
    (finite_rows t ((Set.finite_Iio N).subset (fun _ h => h.1)))

theorem evens_mono (t : Vertex C) : Monotone (A.evens t) := by
  intro m n h
  apply A.sample_mono (shift_pos (atom_nonneg _))
  rintro p ⟨k,⟨hk,he⟩,i,rfl⟩
  exact ⟨k,⟨hk.trans_le h,he⟩,i,rfl⟩

theorem evens_bound (t : Vertex C) (N : ℕ) : (A.evens t N).val ≤ root t :=
  (lift_mono (mask_le _ (shift_pos (atom_nonneg _)))).trans (shift_atom_le _)

theorem notSigma [Nonempty C] : ¬BL.IsDedekindSigmaComplete A.X := by
  classical
  intro h
  let t : Vertex C := (Classical.arbitrary C, [])
  let r : A.X := ⟨root t,A.U_space (root_U _)⟩
  have hb : BddAbove (Set.range (A.evens t)) := by
    refine ⟨r,?_⟩
    rintro _ ⟨n,rfl⟩
    exact A.evens_bound _ _
  obtain ⟨x,hx⟩ := h _ (A.evens_mono t) hb
  have he : 1 ≤ x.val t := by
    apply (A.good x.property).child_bound
    intro N
    let n := 2*N
    have hn : Even n := even_two_mul _
    refine ⟨n,by unfold n; omega,fun i => ?_⟩
    let S := rows t {j | j < n+1 ∧ Even j}
    have hp : child t n i ∈ S := child_rows.mpr ⟨rfl,Nat.lt_succ_self _,hn⟩
    have hl : lift (mask S (shift (atom t))) ≤ x.val := hx.1 (mem_range_self (n+1))
    have hh := le_def.mp ((le_lift (mask_nonneg S (shift_pos (atom_nonneg t)))).trans hl)
      (child t n i)
    simpa [mask_of_mem hp] using hh
  have ho : 0 ≤ (-x.val) t := by
    apply (A.good (A.space.neg_mem x.property)).child_bound
    intro N
    let n := 2*N+1
    have hn : ¬Even n := by simp [n]
    let S := rows t {n}
    let z := A.sample (shift (atom t)) S (finite_rows t (Set.finite_singleton _))
    have hu : r - z ∈ upperBounds (Set.range (A.evens t)) := by
      rintro _ ⟨m,rfl⟩
      rw [le_sub_iff_add_le]
      let T := rows t {k | k < m ∧ Even k}
      change lift (mask T (shift (atom t))) + lift (mask S (shift (atom t))) ≤ root t
      rw [← map_add]
      refine le_trans (lift_mono ?_) (shift_atom_le _)
      rw [Y.le_def]
      intro p
      rw [Y.add_apply]
      by_cases hp : p ∈ S
      · have ht : p ∉ T := by
          obtain ⟨k,hk,i,rfl⟩ := hp
          have heq : k = n := hk
          simp [T,heq,hn]
        rw [mask_of_notMem ht,mask_of_mem hp,zero_add]
      · rw [mask_of_notMem hp,add_zero]
        exact le_def.mp (mask_le T (shift_pos (atom_nonneg _))) p
    refine ⟨n,by unfold n; omega,fun i => ?_⟩
    have hf : child t n i ∈ S := child_rows.mpr ⟨rfl,rfl⟩
    have hl := le_def.mp (show x.val ≤ root t - z.val from hx.2 hu) (child t n i)
    rw [Y.sub_apply,root_child] at hl
    have hz : scale n ≤ z.val (child t n i) := by
      have hh := le_def.mp (le_lift (mask_nonneg S (shift_pos (atom_nonneg t)))) (child t n i)
      simpa [z,sample,mask_of_mem hf] using hh
    rw [mul_zero,Y.neg_apply]
    linarith
  rw [Y.neg_apply] at ho
  linarith

end Family
end BL.RK
