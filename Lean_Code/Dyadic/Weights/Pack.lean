import Lean_Code.Dyadic.Weights

/-!
# Grouping a positive coordinate sum into an average

The group of each summand is determined by the cumulative coefficient
mass strictly before it. This assigns all positive summands to the
prescribed number of groups without splitting a vector across groups.
-/

open Finset Classical
noncomputable section
namespace BL.Q8
namespace Pack

variable {ι : Type*} (s : Finset ι) (k : ι → ℕ) (a : ι → ℝ) (C : ℝ)

def earlier (x : ι) := s.filter (fun y => k y < k x)

def prefixMass (x : ι) := ∑ y ∈ earlier s k x, a y

def part (x : ι) := ⌊prefixMass s k a x / C⌋₊

def chunk (j : ℕ) := s.filter (fun x => part s k a C x = j)

variable (ha : ∀ i ∈ s, 0 ≤ a i) (hC : 0 < C) (hinj : Set.InjOn k (s : Set ι))

include ha in
theorem prefix_nonneg (x : ι) : 0 ≤ prefixMass s k a x :=
  sum_nonneg fun i hi => ha i (mem_filter.mp hi).1

include ha hC in
theorem part_order {x y : ι} (h : part s k a C x < part s k a C y) : k x < k y := by
  by_contra! hle
  have hm : prefixMass s k a y ≤ prefixMass s k a x := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => ha _ (mem_filter.mp hi).1)
    intro i hi
    obtain ⟨hi,hix⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hix.trans_le hle⟩
  exact h.not_ge (Nat.floor_le_floor (div_le_div_of_nonneg_right hm hC.le))

include ha hC in
theorem part_lt {r : ℕ} (ht : ∑ i ∈ s, a i ≤ r*C)
    (x : ι) (hx : x ∈ s) (hpos : 0 < a x) : part s k a C x < r := by
  have hnot : x ∉ earlier s k x := fun h => (mem_filter.mp h).2.false
  have hs : insert x (earlier s k x) ⊆ s :=
    insert_subset hx (filter_subset _ _)
  have he := (sum_le_sum_of_subset_of_nonneg (f := a) hs (fun i hi _ => ha i hi)).trans ht
  rw [sum_insert hnot] at he
  apply (Nat.floor_lt (div_nonneg (prefix_nonneg s k a ha x) hC.le)).mpr
  rw [div_lt_iff₀ hC]
  exact (lt_add_of_pos_left _ hpos).trans_le he


include ha hC hinj in
theorem chunk_mass (hb : ∀ i ∈ s, a i ≤ C) (j : ℕ) :
    ∑ i ∈ chunk s k a C j, a i ≤ 2*C := by
  let t := chunk s k a C j
  rcases t.eq_empty_or_nonempty with h | h
  · change ∑ i ∈ t, a i ≤ _
    rw [h,sum_empty]
    positivity
  obtain ⟨x,hx,hmin⟩ := exists_min_image t k h
  obtain ⟨y,hy,hmax⟩ := exists_max_image t k h
  have hxy : k x ≤ k y := hmin _ hy
  obtain ⟨hxs,hxj⟩ := mem_filter.mp hx
  obtain ⟨hys,hyj⟩ := mem_filter.mp hy
  have hdis : Disjoint (earlier s k x) t := disjoint_left.mpr
    fun i hi hi' => (mem_filter.mp hi).2.not_ge (hmin _ hi')
  have hsub : earlier s k x ∪ t ⊆ insert y (earlier s k y) := by
    apply union_subset
    · intro i hi
      obtain ⟨his,hix⟩ := mem_filter.mp hi
      exact mem_insert_of_mem (mem_filter.mpr ⟨his,hix.trans_le hxy⟩)
    · intro i hi
      have his := (mem_filter.mp hi).1
      rcases (hmax i hi).eq_or_lt with h' | h'
      · exact mem_insert.mpr (Or.inl (hinj his hys h'))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨his,h'⟩)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := a) hsub
    (fun i hi _ => ha i (insert_subset hys (filter_subset _ _) hi))
  rw [sum_union hdis, sum_insert (show y ∉ earlier s k y from
    fun h => (mem_filter.mp h).2.false)] at hsum
  have hlo : (j:ℝ) * C ≤ prefixMass s k a x := by
    rw [← hxj]
    exact (le_div_iff₀ hC).mp (Nat.floor_le (div_nonneg (prefix_nonneg s k a ha x) hC.le))
  have hhi : prefixMass s k a y < ((j:ℝ)+1) * C := by
    rw [← hyj]
    exact (div_lt_iff₀ hC).mp (Nat.lt_floor_add_one _)
  change prefixMass s k a x + (∑ i ∈ t, a i) ≤ a y + prefixMass s k a y at hsum
  change (∑ i ∈ t, a i) ≤ _
  linarith [hb y hys]


include ha hC hinj in
theorem pack (v : ι → Vec) (hp : ∀ i ∈ s, 0 ≤ v i)
    (hu : ∀ i ∈ s, gauge (v i) ≤ 1) (hv : ∀ i ∈ s, ∀ j ∈ s, k i < k j → Before (v i) (v j))
    {r : ℕ} (hr : 0 < r) (ht : ∑ i ∈ s, a i ≤ r*C)
    (hb : ∀ i ∈ s, a i ≤ C) :
    Average ((r:ℝ)⁻¹ • ∑ i ∈ s, a i • v i) r (2*C) := by
  let y (j : ℕ) := ∑ x ∈ chunk s k a C j, a x • v x
  have hsupp (i l : ℕ) (hl : l ∈ (y i).support) :
      ∃ x ∈ s, part s k a C x = i ∧ l ∈ (v x).support := by
    obtain ⟨x,hx,hxl⟩ := mem_biUnion.mp (Finsupp.support_finsetSum hl)
    obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
    exact ⟨x,hxs,hxi,Finsupp.support_smul hxl⟩
  refine ⟨hr,y,?_,?_,?_⟩
  · intro i _ j _ hij l hl m hm
    obtain ⟨x,hx,hxi,hxl⟩ := hsupp _ _ hl
    obtain ⟨z,hz,hzj,hzm⟩ := hsupp _ _ hm
    exact hv x hx z hz (part_order s k a C ha hC (by rw [hxi,hzj]; exact hij)) _ hxl _ hzm
  · intro i _
    constructor
    · exact sum_nonneg fun x hx =>
        smul_nonneg (ha x (mem_filter.mp hx).1) (hp _ (mem_filter.mp hx).1)
    · refine (gauge_sum ..).trans ((sum_le_sum ?_).trans (chunk_mass s k a C ha hC hinj hb i))
      intro x hx
      have hxs := (mem_filter.mp hx).1
      rw [gauge_smul,abs_of_nonneg (ha _ hxs)]
      exact mul_le_of_le_one_right (ha _ hxs) (hu _ hxs)
  · unfold y chunk
    simp only [sum_filter]
    rw [sum_comm (s := range r)]
    refine congrArg ((r:ℝ)⁻¹ • ·) (sum_congr rfl fun x hx => ?_)
    rw [sum_ite_eq]
    by_cases h : a x = 0
    · simp [h]
    · rw [if_pos (mem_range.mpr (part_lt s k a C ha hC ht _ hx
        ((ha _ hx).lt_of_ne (Ne.symm h))))]

end Pack
open BL.Q8.Build

/-- All the weights on a single group have the same number of constituents.
The expanded sum can be regrouped into a single average with that length. -/
theorem W_average_group (s : Finset Cell) (j : ℕ)
    (h : ∀ c ∈ s, group c.1 = j) (b : Cell → ℝ)
    {C : ℝ} (hC : 0 < C) (hb : ∑ c ∈ s, b c ^ 2 ≤ C) :
    Average (W s b) (count j) (2*C) := by
  let t := s ×ˢ range (count j)
  let k (z : Cell × ℕ) := slot z.1 z.2
  let a (z : Cell × ℕ) := b z.1 ^ 2
  let v (z : Cell × ℕ) := pieces z.1 z.2
  have hu (z : Cell × ℕ) (hz : z ∈ t) : group z.1.1 = j ∧ z.2 < count (group z.1.1) := by
    obtain ⟨hc,hi⟩ := mem_product.mp hz
    exact ⟨h _ hc,by rw [h _ hc]; exact mem_range.mp hi⟩
  have hinj : Set.InjOn k (t : Set (Cell × ℕ)) := by
    rintro ⟨c,i⟩ hi ⟨d,l⟩ hl heq
    have he := (hu _ hi).1.trans (hu _ hl).1.symm
    change slot c i = slot d l at heq
    rcases lt_trichotomy (key c) (key d) with hlt | hk | hgt
    · exact ((slot_lt he hlt (hu _ hi).2 l).ne heq).elim
    · have hcd := key_injective hk
      subst d
      have hil : i = l := Nat.add_left_cancel heq
      rw [hil]
    · exact ((slot_lt he.symm hgt (hu _ hl).2 i).ne heq.symm).elim
  have he : W s b = (count j : ℝ)⁻¹ • ∑ z ∈ t, a z • v z := by
    rw [W,sum_product,smul_sum]
    refine sum_congr rfl fun c hc => ?_
    unfold weight mean
    rw [h c hc, smul_comm, smul_sum (r := b c ^ 2)]
  rw [he]
  refine Pack.pack t k a C (fun z _ => sq_nonneg _) hC hinj v
    (fun z hz => piece_nonneg _ (hu _ hz).2)
    (fun z hz => (gauge_piece _ (hu _ hz).2).le) ?_ (count_pos _) ?_ ?_
  · intro x hx y hy hxy
    have hx' : k x < width j := (slot_mem (hu x hx).2).trans_eq (congrArg width (hu x hx).1)
    have hy' : k y < width j := (slot_mem (hu y hy).2).trans_eq (congrArg width (hu y hy).1)
    unfold v pieces
    rw [(hu _ hx).1,(hu _ hy).1]
    exact (atom_family j).successive _ (mem_range.mpr hx') _ (mem_range.mpr hy') hxy
  · rw [sum_product]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (count j)))
    rw [mul_sum]
    apply sum_le_sum
    intro c _
    change (∑ _ ∈ range (count j), b c ^ 2) ≤ _
    simp
  · intro z hz
    exact (single_le_sum (f := fun c => b c ^ 2) (fun _ _ => sq_nonneg _)
      (mem_product.mp hz).1).trans hb

end BL.Q8
end
