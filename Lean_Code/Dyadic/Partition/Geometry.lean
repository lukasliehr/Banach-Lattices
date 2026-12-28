import Lean_Code.Dyadic.Weights.Cells

/-!
# The dyadic partition of the real unit interval

Level zero consists of a single cell. Cells are left closed, and only the
last cell at each level contains its right endpoint. All statements about
coverage and disjointness are exact, including at the endpoints.
-/

open Filter MeasureTheory Set Topology
open scoped unitInterval
noncomputable section

namespace BL.Q8

abbrev Node (n : ℕ) := Fin (2 ^ n)

def mesh (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ n
def lowerEndpoint (c : Cell) : ℝ := c.2.val * mesh c.1
def upperEndpoint (c : Cell) : ℝ := lowerEndpoint c + mesh c.1

def region (c : Cell) : Set I :=
  {x | lowerEndpoint c ≤ x.val ∧ x.val ≤ upperEndpoint c ∧
    (x.val < upperEndpoint c ∨ x.val = 1)}

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_succ (n : ℕ) : mesh (n+1) = mesh n / 2 := by rw [mesh, mesh, pow_succ, div_eq_mul_inv]
theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem two_pow_mul_mesh (n : ℕ) : (2 : ℝ)^n * mesh n = 1 := by
  rw [mesh, inv_pow, mul_inv_cancel₀ (by positivity)]

theorem lower_nonneg (c : Cell) : 0 ≤ lowerEndpoint c :=
  mul_nonneg (Nat.cast_nonneg _) (mesh_pos _).le
theorem lower_lt_upper (c : Cell) : lowerEndpoint c < upperEndpoint c :=
  lt_add_of_pos_right _ (mesh_pos _)

theorem upper_le_one (c : Cell) : upperEndpoint c ≤ 1 := by
  rw [upperEndpoint, lowerEndpoint]
  have he : (c.2.val : ℝ) + 1 ≤ (2 : ℝ)^c.1 := by exact_mod_cast c.2.isLt
  have h := mul_le_mul_of_nonneg_right he (mesh_pos c.1).le
  rwa [two_pow_mul_mesh, add_mul, one_mul] at h

theorem lower_lt_one (c : Cell) : lowerEndpoint c < 1 :=
  (lower_lt_upper c).trans_le (upper_le_one c)

def leftPoint (c : Cell) : I := ⟨_, lower_nonneg c, (lower_lt_one c).le⟩
def rightPoint (c : Cell) : I := ⟨_, (lower_nonneg c).trans (lower_lt_upper c).le, upper_le_one c⟩

theorem leftPoint_mem (c : Cell) : leftPoint c ∈ region c :=
  ⟨le_rfl, (lower_lt_upper c).le, Or.inl (lower_lt_upper c)⟩

theorem region_as_interval (c : Cell) :
    region c = if upperEndpoint c = 1 then Icc (leftPoint c) (rightPoint c)
      else Ico (leftPoint c) (rightPoint c) := by
  ext x
  split_ifs with h
  · change (_ ∧ x.val ≤ upperEndpoint c ∧ _) ↔ _ ∧ x.val ≤ upperEndpoint c
    refine ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1,hx.2,?_⟩⟩
    exact hx.2.lt_or_eq.imp_right (fun he => he.trans h)
  · change (_ ∧ x.val ≤ upperEndpoint c ∧ _) ↔ _ ∧ x.val < upperEndpoint c
    refine ⟨fun hx => ⟨hx.1, hx.2.2.resolve_right ?_⟩, fun hx => ⟨hx.1,hx.2.le,Or.inl hx.2⟩⟩
    intro he
    exact h (le_antisymm (upper_le_one c) (he.ge.trans hx.2.1))

theorem region_measurable (c : Cell) : MeasurableSet (region c) := by
  rw [region_as_interval]
  split
  · exact measurableSet_Icc
  · exact measurableSet_Ico

theorem region_connected (c : Cell) : OrdConnected (region c) := by
  rw [region_as_interval]
  split <;> infer_instance

theorem region_volume (c : Cell) : volume (region c) = ENNReal.ofReal (mesh c.1) := by
  rw [region_as_interval]
  split
  · rw [unitInterval.volume_Icc]
    exact congrArg ENNReal.ofReal (add_sub_cancel_left _ _)
  · rw [unitInterval.volume_Ico]
    exact congrArg ENNReal.ofReal (add_sub_cancel_left _ _)

theorem region_mass (c : Cell) : volume.real (region c) = (2 : ℝ)⁻¹ ^ c.1 := by
  rw [measureReal_def, region_volume, ENNReal.toReal_ofReal (mesh_pos _).le]
  rfl

theorem region_mass_pos (c : Cell) : 0 < volume.real (region c) := by
  rw [region_mass]
  exact mesh_pos _

theorem region_dist {c : Cell} {x y : I} (hx : x ∈ region c) (hy : y ∈ region c) :
    dist x y ≤ mesh c.1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have hx' : x.val ≤ lowerEndpoint c + mesh c.1 := hx.2.1
  have hy' : y.val ≤ lowerEndpoint c + mesh c.1 := hy.2.1
  constructor <;> linarith [hx.1, hy.1]

theorem region_before {n : ℕ} {i j : Node n} (h : i < j) :
    upperEndpoint ⟨n,i⟩ ≤ lowerEndpoint ⟨n,j⟩ := by
  have he : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  simpa only [upperEndpoint, lowerEndpoint, add_mul, one_mul] using
    mul_le_mul_of_nonneg_right he (mesh_pos n).le

theorem region_lt {n : ℕ} {i j : Node n} (h : i < j) {x y : I}
    (hx : x ∈ region ⟨n,i⟩) (hy : y ∈ region ⟨n,j⟩) : x < y := by
  have hu := region_before h
  rcases hx.2.2 with he | he
  · exact he.trans_le (hu.trans hy.1)
  · exact ((lower_lt_one ⟨n,j⟩).not_ge (he.ge.trans (hx.2.1.trans hu))).elim

theorem region_disjoint (n : ℕ) : Pairwise (fun i j : Node n =>
    Disjoint (region ⟨n,i⟩) (region ⟨n,j⟩)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne h with h | h
  · exact (region_lt h hx hy).false
  · exact (region_lt h hy hx).false

def leftChild (i : Node n) : Node (n+1) :=
  ⟨2 * i.val, by rw [pow_succ]; have := i.isLt; omega⟩
def rightChild (i : Node n) : Node (n+1) :=
  ⟨2 * i.val + 1, by rw [pow_succ]; have := i.isLt; omega⟩

theorem children_ne {n : ℕ} (i : Node n) : leftChild i ≠ rightChild i := by
  intro h
  have := congrArg Fin.val h
  simp [leftChild, rightChild] at this

theorem region_children {n : ℕ} (i : Node n) :
    region ⟨n,i⟩ = region ⟨n+1,leftChild i⟩ ∪ region ⟨n+1,rightChild i⟩ := by
  let c : Cell := ⟨n,i⟩
  let l : Cell := ⟨n+1,leftChild i⟩
  let r : Cell := ⟨n+1,rightChild i⟩
  have hl : lowerEndpoint l = lowerEndpoint c := by
    simp only [l, c, lowerEndpoint, leftChild, Nat.cast_mul, Nat.cast_ofNat, mesh_succ]
    ring
  have hm : upperEndpoint l = lowerEndpoint r := by
    simp only [l, r, upperEndpoint, lowerEndpoint, leftChild, rightChild, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hr : upperEndpoint r = upperEndpoint c := by
    simp only [r, c, upperEndpoint, lowerEndpoint, rightChild, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, mesh_succ]
    ring
  have h₁ := (lower_lt_upper l)
  have h₂ := (lower_lt_upper r)
  rw [hl, hm] at h₁
  rw [hr] at h₂
  change region c = region l ∪ region r
  ext x
  simp only [region, mem_union, mem_ofPred_eq, hl, hm, hr]
  constructor
  · rintro ⟨hx,hy,hz⟩
    rcases lt_or_ge x.val (lowerEndpoint r) with h | h
    · exact Or.inl ⟨hx,h.le,Or.inl h⟩
    · exact Or.inr ⟨h,hy,hz⟩
  · rintro (⟨hx,hy,_⟩ | ⟨hx,hy,hz⟩)
    · exact ⟨hx,hy.trans h₂.le,Or.inl (hy.trans_lt h₂)⟩
    · exact ⟨h₁.le.trans hx,hy,hz⟩

@[simp] theorem region_root (i : Node 0) : region ⟨0,i⟩ = univ := by
  have hi : i.val = 0 := by have hi := i.isLt; simp at hi; omega
  ext x
  simp only [region, lowerEndpoint, upperEndpoint, hi, Nat.cast_zero, mesh, pow_zero,
    zero_mul, zero_add, mem_ofPred_eq, mem_univ, iff_true]
  exact ⟨x.property.1, x.property.2, x.property.2.lt_or_eq⟩

theorem region_cover (n : ℕ) : (⋃ i : Node n, region ⟨n,i⟩) = univ := by
  induction n with
  | zero =>
    exact univ_subset_iff.mp (fun x _ => mem_iUnion.mpr ⟨⟨0, by norm_num⟩, by simp⟩)
  | succ n ih =>
    refine univ_subset_iff.mp (fun x _ => ?_)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i : Node n, region ⟨n,i⟩ by rw [ih]; exact trivial)
    rw [region_children] at hi
    exact hi.elim (fun h => mem_iUnion.mpr ⟨leftChild i,h⟩)
      (fun h => mem_iUnion.mpr ⟨rightChild i,h⟩)

theorem unique_index {n : ℕ} {i j : Node n} {x : I} (hx : x ∈ region ⟨n,i⟩)
    (hy : x ∈ region ⟨n,j⟩) : i = j := by
  by_contra h
  exact disjoint_left.mp (region_disjoint n h) hx hy

private theorem address_exists (n : ℕ) (x : I) : ∃ i : Node n, x ∈ region ⟨n,i⟩ :=
  mem_iUnion.mp (show x ∈ ⋃ i : Node n, region ⟨n,i⟩ by rw [region_cover]; exact trivial)

/-- The unique cell index at a fixed level. -/
def address (n : ℕ) (x : I) : Node n := (address_exists n x).choose

theorem mem_address (n : ℕ) (x : I) : x ∈ region ⟨n,address n x⟩ :=
  (address_exists n x).choose_spec

theorem address_eq_iff (n : ℕ) (x : I) (i : Node n) :
    address n x = i ↔ x ∈ region ⟨n,i⟩ :=
  ⟨by rintro rfl; exact mem_address _ _, fun h => unique_index (mem_address _ _) h⟩

theorem address_preimage (n : ℕ) (i : Node n) :
    address n ⁻¹' {i} = region ⟨n,i⟩ := Set.ext (fun x => address_eq_iff n x i)

theorem address_mono (n : ℕ) : Monotone (address n) := by
  intro x y he
  exact le_of_not_gt (fun h => he.not_gt (region_lt h (mem_address n y) (mem_address n x)))

theorem measurable_address (n : ℕ) : Measurable (address n) := (address_mono n).measurable

def branch (x : I) (n : ℕ) : Cell := ⟨n, address n x⟩

@[simp] theorem level_branch (x : I) (n : ℕ) : (branch x n).1 = n := rfl
@[simp] theorem mem_branch (x : I) (n : ℕ) : x ∈ region (branch x n) := mem_address n x

theorem branch_eq {x : I} {c : Cell} (hx : x ∈ region c) : branch x c.1 = c := by
  rcases c with ⟨n,i⟩
  exact congrArg (Sigma.mk n) ((address_eq_iff n x i).mpr hx)

theorem region_nested {m n : ℕ} (hmn : m ≤ n) (x : I) :
    region (branch x n) ⊆ region (branch x m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih =>
    refine Set.Subset.trans ?_ ih
    change region (branch x (n+1)) ⊆ region ⟨n,address n x⟩
    have h := mem_address n x
    rw [region_children] at h
    rcases h with h | h
    · have he : branch x (n+1) = ⟨n+1, leftChild (address n x)⟩ := branch_eq h
      rw [he]
      exact subset_union_left.trans (region_children (address n x)).ge
    · have he : branch x (n+1) = ⟨n+1, rightChild (address n x)⟩ := branch_eq h
      rw [he]
      exact subset_union_right.trans (region_children (address n x)).ge

theorem region_subset_of_mem {c d : Cell} {x : I} (h : level c ≤ level d)
    (hc : x ∈ region c) (hd : x ∈ region d) : region d ⊆ region c := by
  have he := region_nested h x
  rwa [show branch x (level c) = c from branch_eq hc,
    show branch x (level d) = d from branch_eq hd] at he

theorem region_dichotomy {c d : Cell} (h : level c ≤ level d) :
    region d ⊆ region c ∨ Disjoint (region d) (region c) := by
  by_cases hd : Disjoint (region d) (region c)
  · exact Or.inr hd
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp hd
  exact Or.inl (region_subset_of_mem h hy hx)

theorem address_coarser {m n : ℕ} (hmn : m ≤ n) {x y : I}
    (h : address n x = address n y) : address m x = address m y := by
  apply (address_eq_iff _ _ _).mpr
  exact region_nested hmn y ((address_eq_iff _ _ _).mp h)

/-- Every cell meeting both sides of an order interval lies on the path
through one of its two endpoints. This includes open or half-open cuts. -/
theorem crossing {J : Set I} (hJ : OrdConnected J) {c : Cell}
    (hin : (region c ∩ J).Nonempty) (hout : (region c \ J).Nonempty) :
    c = branch (sInf J) c.1 ∨ c = branch (sSup J) c.1 := by
  obtain ⟨x,hx,hxJ⟩ := hin
  obtain ⟨y,hy,hyJ⟩ := hout
  rcases le_total y x with h | h
  · have hb : y ≤ sInf J := by
      apply le_sInf
      intro z hz
      exact le_of_not_gt (fun he => hyJ (hJ.out hz hxJ ⟨he.le,h⟩))
    exact Or.inl (branch_eq ((region_connected c).out hy hx ⟨hb,sInf_le hxJ⟩)).symm
  · have hb : sSup J ≤ y := by
      apply sSup_le
      intro z hz
      exact le_of_not_gt (fun he => hyJ (hJ.out hxJ hz ⟨h,he.le⟩))
    exact Or.inr (branch_eq ((region_connected c).out hx hy ⟨le_sSup hxJ,hb⟩)).symm

theorem crossing_measure {J : Set I} (hJ : OrdConnected J) {c : Cell}
    (hin : 0 < volume (region c ∩ J)) (hout : 0 < volume (region c \ J)) :
    c = branch (sInf J) c.1 ∨ c = branch (sSup J) c.1 :=
  crossing hJ (nonempty_of_measure_ne_zero hin.ne') (nonempty_of_measure_ne_zero hout.ne')

/-- For a cut of the form [0,t] there is at most one such path. -/
theorem crossing_cut {t : I} {c : Cell} (hin : (region c ∩ Iic t).Nonempty)
    (hout : (region c \ Iic t).Nonempty) : c = branch t c.1 := by
  obtain ⟨x,hx,hx'⟩ := hin
  obtain ⟨y,hy,hy'⟩ := hout
  exact (branch_eq ((region_connected c).out hx hy ⟨hx', (lt_of_not_ge hy').le⟩)).symm

end BL.Q8
