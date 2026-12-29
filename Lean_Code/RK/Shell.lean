import Lean_Code.RK.Overlap

/-! # Positive approximants to individual coordinates -/

open Filter Topology Set Finset
noncomputable section

namespace BL.RK.Y

variable {C : Type} {x : Y C}

def cut (t : Vertex C) (N : ℕ) (x : Y C) : Y C := mask (rows t (Set.Iio N)) x
def tail (t : Vertex C) (N : ℕ) (x : Y C) : Y C := x - cut t N x

theorem cut_raw (t : Vertex C) (N : ℕ) (x : Y C) : cut t N x ∈ raw C :=
  mask_raw _ (finite_rows t (Set.finite_Iio _))

@[simp] theorem tail_zero (t : Vertex C) (x : Y C) : tail t 0 x = x := by
  classical
  ext p
  have hh : p ∉ rows t (Set.Iio 0) := by
    rintro ⟨n,hn,_⟩
    exact Nat.not_lt_zero n hn
  simp only [tail,cut,sub_apply,mask_of_notMem hh,sub_zero]

theorem tail_pos (t : Vertex C) (N : ℕ) (hx : 0 ≤ x) : 0 ≤ tail t N x :=
  sub_nonneg.mpr (mask_le _ hx)

theorem tail_le (t : Vertex C) (N : ℕ) (hx : 0 ≤ x) : tail t N x ≤ x :=
  sub_le_self _ (mask_nonneg _ hx)

theorem tail_child (t : Vertex C) (N : ℕ) (x : Y C) (n : ℕ) (i : K n) :
    tail t N x (child t n i) = if N ≤ n then x (child t n i) else 0 := by
  classical
  by_cases hn : N ≤ n
  · simp [tail,cut,mask_apply,hn,not_lt.mpr hn]
  · simp [tail,cut,mask_apply,hn,lt_of_not_ge hn]

theorem tail_limit {t : Vertex C} (h : ∀ p ∉ rows t Set.univ, x p = 0) (p : Vertex C) :
    Tendsto (fun n => tail t n x p) atTop (𝓝 ((0 : Y C) p)) := by
  classical
  apply tendsto_const_nhds.congr'
  by_cases hp : p ∈ rows t Set.univ
  · obtain ⟨m,_,i,rfl⟩ := hp
    filter_upwards [eventually_gt_atTop m] with n hn
    simp [tail_child,not_le.mpr hn]
  · have hh (n : ℕ) : p ∉ rows t (Set.Iio n) := by
      rintro ⟨m,_,i,rfl⟩
      exact hp (child_rows.mpr ⟨rfl,mem_univ _⟩)
    exact Eventually.of_forall fun n => by simp [tail,cut,mask_of_notMem (hh n),h p hp]

theorem lift_eq_zero_of_depth {d : ℕ} (h : ∀ p : Vertex C, p.2.length ≤ d → x p = 0)
    (t : Vertex C) (ht : t.2.length ≤ d) : lift x t = 0 := by
  rcases t with ⟨c,xs⟩
  induction xs with
  | nil => simpa using h (c,[]) ht
  | cons a xs ih =>
    rcases a with ⟨n,i⟩
    change lift x (child (c,xs) n i) = 0
    simp only [lift_child,h (child (c,xs) n i) ht,ih ((Nat.le_succ _).trans ht),mul_zero,add_zero]

theorem lift_at_base {t : Vertex C} (h : ∀ p ∉ rows t Set.univ, x p = 0) :
    lift x t = 0 := by
  apply lift_eq_zero_of_depth (d := t.2.length) _ t le_rfl
  intro p hp
  apply h
  rintro ⟨m,_,i,rfl⟩
  simp [child] at hp

theorem shift_atom_support (p : Vertex C) : ∀ t ∉ rows p Set.univ, shift (atom p) t = 0 := by
  classical
  intro t ht
  rcases vertex_cases t with ⟨c,rfl⟩|⟨s,n,i,rfl⟩
  · exact rfl
  · simp only [child_rows,Set.mem_univ,and_true] at ht
    simp [ht]

def shell (p : Vertex C) (N : ℕ) : Y C := atom p + lift (tail p N (shift (atom p)))

theorem shell_eq (p : Vertex C) (N : ℕ) :
    shell p N = root p - lift (cut p N (shift (atom p))) := by
  rw [shell,tail,map_sub,lift_shift,root]
  abel

theorem shell_U (p : Vertex C) (N : ℕ) : shell p N ∈ U C := by
  rw [shell_eq]
  exact (U C).sub_mem (root_U _) (lift_mem_U (cut_raw p N _))

@[simp] theorem shell_zero (p : Vertex C) : shell p 0 = root p := by
  rw [shell,tail_zero,lift_shift,root]
  abel

theorem shell_pos (p : Vertex C) (N : ℕ) : 0 ≤ shell p N :=
  add_nonneg (atom_nonneg _) (lift_pos (tail_pos _ _ (shift_pos (atom_nonneg _))))

theorem shell_le (p : Vertex C) (N : ℕ) : shell p N ≤ shell p 0 := by
  rw [shell_zero,shell_eq]
  exact sub_le_self _ (lift_pos (mask_nonneg _ (shift_pos (atom_nonneg _))))

theorem shell_limit (p q : Vertex C) :
    Tendsto (fun n => shell p n q) atTop (𝓝 (atom p q)) := by
  simpa [shell] using (lift_pointwise (tail_limit (shift_atom_support p)) q).const_add (atom p q)

theorem shell_here (p : Vertex C) (N : ℕ) : shell p N p = 1 := by
  classical
  have ht : ∀ t ∉ rows p Set.univ, tail p N (shift (atom p)) t = 0 := by
    intro t ht
    have hh : t ∉ rows p (Set.Iio N) := by
      rintro ⟨n,_,i,rfl⟩
      exact ht (child_rows.mpr ⟨rfl,mem_univ _⟩)
    simp [tail,cut,mask_of_notMem hh,shift_atom_support p t ht]
  simp [shell,lift_at_base ht]

theorem shell_child (p : Vertex C) (N n : ℕ) (i : K n) :
    shell p N (child p n i) = if N ≤ n then scale n else 0 := by
  classical
  have hh := congrArg (fun x : Y C => x p) (show shell p N =
      atom p + lift (tail p N (shift (atom p))) from rfl)
  simp only [shell_here,add_apply,atom_apply,if_true] at hh
  have hz : lift (tail p N (shift (atom p))) p = 0 := by linarith
  simp [shell,lift_child,tail_child,hz,child_ne]

end BL.RK.Y
