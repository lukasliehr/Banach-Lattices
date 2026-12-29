import Lean_Code.RK.Masks

/-! # The lift of an array of increments

A parent of value x contributes x/(4 N) to each child in a row of size N.
The resulting shift is a contraction and its resolvent lifts a table of
increments. The inverse reads the local increments.
-/

open Filter Topology Set Finset
noncomputable section

namespace BL.RK

variable {C : Type}

def scale (n : ℕ) : ℝ := (4 : ℝ)⁻¹ * (P (n+1) : ℝ)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n :=
  mul_pos (by norm_num) (inv_pos.mpr (realP_pos _))

theorem scale_row (n : ℕ) : (P (n+1) : ℝ) * scale n = 1/4 := by
  unfold scale
  have hp := (realP_pos (n+1)).ne'
  field_simp

theorem scale_le (n : ℕ) : scale n ≤ 1/4 := by
  calc scale n
    _ ≤ (P (n+1) : ℝ) * scale n :=
      le_mul_of_one_le_left (scale_pos _).le (by exact_mod_cast P_pos (n+1))
    _ = _ := scale_row _

theorem scale_null : Tendsto scale atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (P (n+1) : ℝ)) atTop atTop := by
    simp only [P, Nat.cast_pow, Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 4)).comp
        (tendsto_add_atTop_nat 1))
  unfold scale
  simpa using (ht.inv_tendsto_atTop.const_mul (4:ℝ)⁻¹)

def fromRows (f : Vertex C → (n : ℕ) → K n → ℝ) : Vertex C → ℝ
  | (_,[]) => 0
  | (c,⟨n,i⟩ :: xs) => f (c,xs) n i

@[simp] theorem fromRows_child (f : Vertex C → (n : ℕ) → K n → ℝ)
    (t : Vertex C) (n : ℕ) (i : K n) : fromRows f (child t n i) = f t n i := rfl

namespace Y

def roll (f : Vertex C → (n : ℕ) → K n → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t n, ∑ i, |f t n i| ≤ a) : Y C :=
  mk (fromRows f) (bound_of_row ha (by intro; simpa [fromRows] using ha) h)

@[simp] theorem roll_root (f : Vertex C → (n : ℕ) → K n → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t n, ∑ i, |f t n i| ≤ a) (c : C) : roll f ha h (c,[]) = 0 := rfl

@[simp] theorem roll_child (f : Vertex C → (n : ℕ) → K n → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t n, ∑ i, |f t n i| ≤ a) (t : Vertex C) (n : ℕ) (i : K n) :
    roll f ha h (child t n i) = f t n i := rfl

theorem roll_norm (f : Vertex C → (n : ℕ) → K n → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t n, ∑ i, |f t n i| ≤ a) : ‖roll f ha h‖ ≤ a :=
  norm_le (bound_of_row ha (by intro; simpa using ha) h)

theorem shift_sum (x : Y C) (t : Vertex C) (n : ℕ) :
    ∑ _ : K n, |scale n * x t| = 1/4 * |x t| := by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_mul,
    abs_of_pos (scale_pos n),← mul_assoc,scale_row]

def shiftFun (x : Y C) : Y C :=
  roll (fun t n _ => scale n * x t) (show 0 ≤ 1/4 * ‖x‖ by positivity)
    (fun t n => (shift_sum x t n).le.trans
      (mul_le_mul_of_nonneg_left (x.apply_le t) (by norm_num)))

theorem shiftFun_norm (x : Y C) : ‖shiftFun x‖ ≤ 1/4 * ‖x‖ :=
  roll_norm ..

def shift : Y C →L[ℝ] Y C := LinearMap.mkContinuous
  { toFun := shiftFun
    map_add' := by
      intro x y
      ext t
      rcases vertex_cases t with ⟨c,rfl⟩|⟨s,n,i,rfl⟩ <;> simp [shiftFun,mul_add]
    map_smul' := by
      intro r x
      ext t
      rcases vertex_cases t with ⟨c,rfl⟩|⟨s,n,i,rfl⟩ <;>
        simp [shiftFun,mul_left_comm] } (1/4) shiftFun_norm

@[simp] theorem shift_root (x : Y C) (c : C) : shift x (c,[]) = 0 := rfl

@[simp] theorem shift_child (x : Y C) (t : Vertex C) (n : ℕ) (i : K n) :
    shift x (child t n i) = scale n * x t := rfl

theorem shift_row (x : Y C) (t : Vertex C) (n : ℕ) :
    rowSum (shift x) t n = 1/4 * |x t| := shift_sum _ _ _

theorem shift_norm (x : Y C) : ‖shift x‖ ≤ 1/4 * ‖x‖ := shiftFun_norm x

theorem shift_opNorm : ‖(shift : Y C →L[ℝ] Y C)‖ < 1 :=
  lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0:ℝ) ≤ 1/4) shift_norm)
    (by norm_num)

def delta : Y C ≃L[ℝ] Y C :=
  ContinuousLinearEquiv.ofUnit (Units.oneSub shift shift_opNorm)

def lift : Y C ≃L[ℝ] Y C := delta.symm

theorem delta_eq (x : Y C) : delta x = x - shift x := rfl

@[simp] theorem delta_root (x : Y C) (c : C) : delta x (c,[]) = x (c,[]) := by simp [delta_eq]

@[simp] theorem delta_child (x : Y C) (t : Vertex C) (n : ℕ) (i : K n) :
    delta x (child t n i) = x (child t n i) - scale n * x t := rfl

@[simp] theorem delta_lift (x : Y C) : delta (lift x) = x := delta.apply_symm_apply x
@[simp] theorem lift_delta (x : Y C) : lift (delta x) = x := delta.symm_apply_apply x

theorem lift_eq (x : Y C) : lift x = x + shift (lift x) :=
  sub_eq_iff_eq_add.mp (delta_lift x)

@[simp] theorem lift_root (x : Y C) (c : C) : lift x (c,[]) = x (c,[]) := by
  rw [lift_eq x,add_apply,shift_root,add_zero]

theorem lift_child (x : Y C) (t : Vertex C) (n : ℕ) (i : K n) :
    lift x (child t n i) = x (child t n i) + scale n * lift x t := by
  rw [lift_eq x,add_apply,shift_child]
  rw [← lift_eq x]

theorem shift_pos {x : Y C} (h : 0 ≤ x) : 0 ≤ shift x := by
  rw [nonneg]
  intro p
  rcases vertex_cases p with ⟨c,rfl⟩|⟨t,n,i,rfl⟩
  · exact le_rfl
  · exact mul_nonneg (scale_pos _).le (h t)

theorem shift_abs (x : Y C) : |shift x| = shift |x| := by
  ext p
  rcases vertex_cases p with ⟨c,rfl⟩|⟨t,n,i,rfl⟩ <;>
    simp [abs_mul,abs_of_pos (scale_pos _)]

theorem lift_pos {x : Y C} (h : 0 ≤ x) : 0 ≤ lift x := by
  rw [nonneg]
  rintro ⟨c,xs⟩
  induction xs with
  | nil => simpa using nonneg.mp h (c,[])
  | cons a xs ih =>
    rcases a with ⟨n,i⟩
    change 0 ≤ lift x (child (c,xs) n i)
    rw [lift_child]
    exact add_nonneg (h _) (mul_nonneg (scale_pos _).le ih)

theorem lift_mono : Monotone (lift : Y C → Y C) := by
  intro x y h
  have hh := lift_pos (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hh

theorem le_lift {x : Y C} (h : 0 ≤ x) : x ≤ lift x := by
  rw [lift_eq]
  exact le_add_of_nonneg_right (shift_pos (lift_pos h))

theorem lift_norm (x : Y C) : ‖lift x‖ ≤ 2 * ‖x‖ := by
  have h := norm_add_le x (shift (lift x))
  rw [← lift_eq] at h
  linarith [shift_norm (lift x), norm_nonneg x]

theorem lift_shift (x : Y C) : lift (shift x) = lift x - x := by
  have h := lift_delta x
  rw [delta_eq,map_sub] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact (sub_eq_iff_eq_add.mp h).symm

theorem lift_pointwise {ι : Type*} {l : Filter ι} {f : ι → Y C} {x : Y C}
    (h : ∀ p, Tendsto (fun j => f j p) l (𝓝 (x p))) (p : Vertex C) :
    Tendsto (fun j => lift (f j) p) l (𝓝 (lift x p)) := by
  rcases p with ⟨c,xs⟩
  induction xs with
  | nil => simpa using h (c,[])
  | cons a xs ih =>
    rcases a with ⟨n,i⟩
    change Tendsto (fun j => lift (f j) (child (c,xs) n i)) _ (𝓝 (lift x (child (c,xs) n i)))
    simp only [lift_child]
    exact (h _).add (ih.const_mul _)

theorem shift_pointwise {ι : Type*} {l : Filter ι} {f : ι → Y C} {x : Y C}
    (h : ∀ p, Tendsto (fun j => f j p) l (𝓝 (x p))) (p : Vertex C) :
    Tendsto (fun j => shift (f j) p) l (𝓝 (shift x p)) := by
  rcases vertex_cases p with ⟨c,rfl⟩|⟨t,n,i,rfl⟩
  · exact tendsto_const_nhds
  · exact (h t).const_mul (scale n)

/-- A positive scalar table which bounds the shift of the unit ball. -/
def base (C : Type) : Y C :=
  roll (fun _ n _ => scale n) (show (0:ℝ) ≤ 1/4 by norm_num) (by
    intro t n
    simp [abs_of_pos (scale_pos _), scale_row])

@[simp] theorem base_root (c : C) : base C (c,[]) = 0 := rfl
@[simp] theorem base_child (t : Vertex C) (n : ℕ) (i : K n) : base C (child t n i) = scale n := rfl

theorem base_nn : 0 ≤ base C := by
  rw [nonneg]
  intro p
  rcases vertex_cases p with ⟨c,rfl⟩|⟨t,n,i,rfl⟩
  · exact le_rfl
  · exact (scale_pos n).le

theorem abs_shift_le (x : Y C) : |shift x| ≤ ‖x‖ • base C := by
  rw [shift_abs,le_def]
  intro p
  rcases vertex_cases p with ⟨c,rfl⟩|⟨t,n,i,rfl⟩
  · simp
  · simp only [shift_child,smul_apply,abs_apply,base_child]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (x.apply_le _) (scale_pos _).le

end Y
end BL.RK
