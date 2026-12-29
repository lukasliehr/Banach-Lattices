import Lean_Code.AB.Coding

/-! # The test subsets and their local suprema -/

open Filter Topology Set

noncomputable section

namespace BL.AB

def I (n : ℕ) : Set X := {x | d n < x.val ∧ x.val < 2 * d n}
def theta (n : Level) (x : X) := x.val / d n.val - 1

lemma I_open (n : ℕ) : IsOpen (I n) :=
  isOpen_Ioo.preimage (continuous_subtype_val (p := fun x : ℝ => x ∈ Icc 0 1))

lemma level_le (n : Level) : 2 * d n.val ≤ 1 := by
  have h := d_anti n.property
  norm_num [d] at h ⊢
  linarith

lemma I_unique {m n : Level} {x : X} (hm : x ∈ I m.val) (hn : x ∈ I n.val) : m = n := by
  apply Subtype.ext
  rcases lt_trichotomy m.val n.val with h|h|h
  · have hh := d_anti (show m.val + 1 ≤ n.val from h)
    rw [d_succ] at hh
    linarith [hm.1, hn.2]
  · exact h
  · have hh := d_anti (show n.val + 1 ≤ m.val from h)
    rw [d_succ] at hh
    linarith [hn.1, hm.2]

lemma theta_eq (n : Level) (x : X) : d n.val * (1 + theta n x) = x.val := by
  unfold theta
  field_simp [(d_pos n.val).ne']
  ring

def point (n : Level) (v : Code) : X :=
  ⟨d n.val * (1 + addr v), by
    constructor
    · exact mul_nonneg (d_pos _).le (by linarith [addr_pos v])
    · exact le_trans (show d n.val * (1 + addr v) ≤ 2 * d n.val from
        by nlinarith [addr_lt v, d_pos n.val]) (level_le n)⟩

@[simp] lemma theta_point (n : Level) (v : Code) : theta n (point n v) = addr v := by
  unfold theta point
  dsimp only
  field_simp [(d_pos n.val).ne']
  ring

lemma point_mem (n : Level) (v : Code) : point n v ∈ I n.val := by
  change d n.val < d n.val * (1 + addr v) ∧ d n.val * (1 + addr v) < 2 * d n.val
  constructor <;> nlinarith [addr_pos v, addr_lt v, d_pos n.val]

lemma point_dist (x : X) (n : Level) (v : Code) :
    dist x (point n v) ≤ |theta n x - addr v| := by
  rw [Subtype.dist_eq, Real.dist_eq]
  have he : x.val - (point n v).val = d n.val * (theta n x - addr v) := by
    change x.val - d n.val * (1 + addr v) = _
    linarith [theta_eq n x]
  rw [he, abs_mul, abs_of_pos (d_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (d_le_one _)

lemma point_open (n : Level) (v : Code) (l : ℕ) :
    ∃ U : Set X, IsOpen U ∧ point n v ∈ U ∧ U ⊆ I n.val ∧
      ∀ w : Code, point n w ∈ U → ∀ i < l, w i = v i := by
  obtain ⟨V, hV, hv, h⟩ := addr_open l v
  refine ⟨I n.val ∩ theta n ⁻¹' V, (I_open _).inter (hV.preimage (by unfold theta; fun_prop)),
    ⟨point_mem n v, ?_⟩, inter_subset_left, fun w hw => h w ?_⟩
  · simpa only [mem_preimage, theta_point] using hv
  · simpa only [mem_preimage, theta_point] using hw.2

lemma point_cont (n : Level) (v : Code) (f : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, ∀ w : Code, (∀ i < l, w i = v i) → f (point n v) - ε ≤ f (point n w) := by
  obtain ⟨δ, hδ, ht⟩ := Metric.continuous_iff.mp f.continuous (point n v) ε hε
  obtain ⟨l, hl⟩ := exists_d_lt hδ
  refine ⟨l, fun w hw => ?_⟩
  have h := point_dist (point n w) n v
  rw [theta_point] at h
  have hh := ht _ ((h.trans (addr_prefix l hw)).trans_lt hl)
  rw [Real.dist_eq, abs_lt] at hh
  linarith [hh.1]

lemma point_closure (n : Level) (x : X) (hl : d n.val ≤ x.val) (hu : x.val ≤ 2 * d n.val) :
    x ∈ closure (range (point n)) := by
  have ht : theta n x ∈ Icc (0 : ℝ) 1 := by
    unfold theta
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ (d_pos _)).mpr (by simpa using hl))
    · have h := (div_le_iff₀ (d_pos n.val)).mpr hu
      linarith
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨l, hl⟩ := exists_d_lt hε
  obtain ⟨v, hv⟩ := addr_dense _ ht l
  exact ⟨_, mem_range_self v, ((point_dist x n v).trans hv).trans_lt hl⟩

lemma point_local_dense (n : Level) : I n.val ⊆ closure (range (point n)) :=
  fun x hx => point_closure n x hx.1.le hx.2.le

lemma point_dense : Dense (⋃ n : Level, range (point n)) := by
  intro x
  rcases x.property.1.eq_or_lt with hx|hx
  · refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_d_lt hε
    let n : Level := ⟨k+1, Nat.succ_pos k⟩
    let v : Code := fun _ => 0
    refine ⟨point n v, mem_iUnion.mpr ⟨n, mem_range_self v⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, ← hx, zero_sub, abs_neg,
      abs_of_nonneg (point n v).property.1]
    have h := (point_mem n v).2
    change (point n v).val < 2 * d (k+1) at h
    rw [d_succ] at h
    linarith
  obtain ⟨k, hl, hu⟩ := dyadic_interval hx x.property.2
  let n : Level := ⟨k+1, Nat.succ_pos k⟩
  apply closure_mono (subset_iUnion (fun m : Level => range (point m)) n)
  apply point_closure n x hl.le
  change x.val ≤ 2 * d (k+1)
  rw [d_succ]
  linarith

lemma point_le {f g : E} (h : ∀ n v, f (point n v) ≤ g (point n v)) : f ≤ g := by
  have hs : (⋃ n : Level, range (point n)) ⊆ {x | f x ≤ g x} := by
    intro x hx
    obtain ⟨n, v, rfl⟩ := mem_iUnion.mp hx
    exact h n v
  exact ContinuousMap.le_def.mpr fun x =>
    closure_minimal hs (isClosed_le f.continuous g.continuous) (point_dense x)

/-- Supremum on an open interval, evaluated equivalently on the test points. -/
def localMax (n : Level) (f : E) :=
  sSup ((fun x => |f x|) '' I n.val)

lemma localMax_le (n : Level) (f : E) {c : ℝ} (h : ∀ v, |f (point n v)| ≤ c) :
    localMax n f ≤ c := by
  have hs : range (point n) ⊆ {x | |f x| ≤ c} := by rintro _ ⟨v,rfl⟩; exact h v
  apply csSup_le ((show (I n.val).Nonempty from ⟨_, point_mem n (fun _ => 0)⟩).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact closure_minimal hs (isClosed_le f.continuous.abs continuous_const) (point_local_dense n hx)

lemma le_localMax {n : Level} {x : X} (f : E) (hx : x ∈ I n.val) :
    |f x| ≤ localMax n f := by
  apply le_csSup _ (mem_image_of_mem _ hx)
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y

lemma point_le_max (n : Level) (f : E) (v : Code) : |f (point n v)| ≤ localMax n f :=
  le_localMax f (point_mem n v)

lemma localMax_nonneg (n : Level) (f : E) : 0 ≤ localMax n f :=
  (abs_nonneg _).trans (point_le_max n f (fun _ => 0))

lemma localMax_norm (n : Level) (f : E) : localMax n f ≤ ‖f‖ :=
  localMax_le n f fun v => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (point n v)

end BL.AB
