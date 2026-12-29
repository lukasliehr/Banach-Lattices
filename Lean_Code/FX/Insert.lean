import Lean_Code.FX.Rows

/-! # Comparison rows, single insertions and signed tests -/

open Set Filter Topology
noncomputable section
namespace BL.FX.Rows.Space

variable {I : Type} [Fintype I] [Nonempty I] {R : Rows I}

omit [Nonempty I] in
theorem sparse {x : R.Space} {b : ℝ} (hb : 0 ≤ b) (hx : ∀ v, ‖x.co v‖ ≤ b)
    (a : R.G.E) (he : ∀ i j, x.co (R.G.atV a i) ≠ 0 → x.co (R.G.atV a j) ≠ 0 → i = j) :
    ‖x.row a‖ ≤ b := by
  classical
  by_cases hu : ∃ i, x.co (R.G.atV a i) ≠ 0
  · obtain ⟨i,hi⟩ := hu
    unfold row
    rw [Finset.sum_eq_single i]
    · refine (X.pull_norm_le ..).trans ?_
      rw [norm_abs_eq_norm]
      exact hx _
    · intro j _ hj
      have hz : x.co (R.G.atV a j) = 0 := by
        by_contra hn
        exact hj (he j i hn hi)
      simp [hz]
    · simp
  push Not at hu
  simpa [row,hu] using hb

variable (R)

def read (v : R.G.V) : R.Space →L[ℝ] X :=
  (show R.Space →ₗ[ℝ] X from
    { toFun := fun x => x.co v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 (by
        intro x
        rw [one_mul]
        exact x.norm_co v)

@[simp] theorem read_apply (v : R.G.V) (x : R.Space) : read R v x = x.co v := rfl

theorem norm_read (v : R.G.V) : ‖read R v‖ ≤ 1 :=
  (read R v).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact x.norm_co v

def insL (v : R.G.V) : X →ₗ[ℝ] R.Space :=
  { toFun := fun x => ofVal (R := R) (Bnd.ins _ v x)
    map_add' := fun _ _ => by rw [map_add]; rfl
    map_smul' := fun _ _ => by rw [map_smul]; rfl }

omit [Fintype I] [Nonempty I] in
@[simp] theorem co_insL (v : R.G.V) (x : X) : (insL R v x).co v = x := Bnd.get_ins _ _

omit [Fintype I] [Nonempty I] in
theorem co_insL_ne (v : R.G.V) (x : X) {w} (h : w ≠ v) : (insL R v x).co w = 0 :=
  Bnd.get_ins_ne (G := fun _ : R.G.V => X) v x h

theorem norm_insL (v : R.G.V) (x : X) : ‖insL R v x‖ ≤ ‖x‖ := by
  have hc (w) : ‖(insL R v x).co w‖ ≤ ‖x‖ := by
    by_cases h : w = v
    · simp [h]
    · rw [co_insL_ne _ _ _ h,norm_zero]
      exact norm_nonneg _
  apply norm_le (norm_nonneg _) hc
  intro a
  apply sparse (norm_nonneg _) hc
  intro i j hi hj
  apply R.G.inj a
  have h (k) (hk : (insL R v x).co (R.G.atV a k) ≠ 0) : R.G.atV a k = v := by
    by_contra hn
    exact hk (co_insL_ne R v x hn)
  exact (h i hi).trans (h j hj).symm

def ins (v : R.G.V) : X →L[ℝ] R.Space :=
  (insL R v).mkContinuous 1 fun x => by rw [one_mul]; exact norm_insL R v x

@[simp] theorem co_ins (v : R.G.V) (x : X) : (ins R v x).co v = x := co_insL R v x

theorem co_ins_ne (v : R.G.V) (x : X) {w} (h : w ≠ v) : (ins R v x).co w = 0 :=
  co_insL_ne R v x h

theorem norm_ins (v : R.G.V) : ‖ins R v‖ ≤ 1 :=
  (ins R v).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_insL R v x

variable {R}

@[simp] theorem co_sum {J : Type} (s : Finset J) (f : J → R.Space) (v) :
    (∑ j ∈ s, f j).co v = ∑ j ∈ s, (f j).co v := map_sum (read R v) f s

theorem signed_row (x : R.Space) (a : R.G.E) (d : I → ℝ) (hd : ∀ i, |d i| = 1) :
    ‖∑ i, d i • X.pull (R.act a i) (x.co (R.G.atV a i))‖ ≤ ‖x‖ := by
  refine le_trans (norm_le_norm_of_abs_le_abs ?_) (x.row_le a)
  rw [abs_of_nonneg (x.row_nonneg a)]
  refine (BL.abs_sum_le ..).trans ?_
  unfold row
  apply Finset.sum_le_sum
  intro i _
  rw [Q7.smul_modulus,hd,one_smul,X.pull_abs]

theorem signed_test (a : R.G.E) (d : I → ℝ) (hd : ∀ i, |d i| = 1) (f : I → X)
    (hf : ∀ i, ‖f i‖ ≤ 1) (he : ‖∑ i, X.pull (R.act a i) |f i|‖ ≤ 1) :
    ‖∑ i, d i • ins R (R.G.atV a i) (f i)‖ ≤ 1 := by
  classical
  let x := ∑ i, d i • ins R (R.G.atV a i) (f i)
  have hc (j) : x.co (R.G.atV a j) = d j • f j := by
    unfold x
    rw [co_sum, Finset.sum_eq_single j]
    · simp
    · intro i _ h
      rw [co_smul, co_ins_ne _ _ _ (fun h' => h ((R.G.inj a h').symm)),smul_zero]
    · simp
  have hs (v) (hv : x.co v ≠ 0) : ∃ i, v = R.G.atV a i := by
    by_contra! h
    apply hv
    unfold x
    rw [co_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [co_smul,co_ins_ne _ _ _ (h i),smul_zero]
  have hb (v) : ‖x.co v‖ ≤ 1 := by
    by_cases h : x.co v = 0
    · simp [h]
    obtain ⟨i,rfl⟩ := hs _ h
    rw [hc,norm_smul,Real.norm_eq_abs,hd,one_mul]
    exact hf _
  apply norm_le zero_le_one hb
  intro e
  by_cases h : e = a
  · subst e
    simpa only [row,hc,Q7.smul_modulus,hd,one_smul] using
      (show ‖∑ i, X.pull (R.act a i) |f i|‖ ≤ 1 from he)
  apply sparse zero_le_one hb
  intro i j hi hj
  obtain ⟨i',hi'⟩ := hs _ hi
  obtain ⟨j',hj'⟩ := hs _ hj
  by_contra hn
  exact h (R.G.unique hn hi' hj')

end BL.FX.Rows.Space
