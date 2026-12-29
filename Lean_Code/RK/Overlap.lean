import Lean_Code.RK.Raw

/-! # Disjointness modulo the finite-coordinate ideal -/

open Filter Topology Set Finset
noncomputable section

namespace BL.RK.Y

variable {C : Type} {x y z a b : Y C}

def Apart (x y : Y C) : Prop := |x| ⊓ |y| ∈ raw C

namespace Apart

theorem symm (h : Apart x y) : Apart y x := by rwa [Apart,inf_comm]

theorem of_raw (hx : x ∈ raw C) (y : Y C) : Apart x y :=
  raw_between (raw_abs hx) (le_inf (abs_nonneg _) (abs_nonneg _)) inf_le_left

theorem zero (y : Y C) : Apart 0 y := of_raw (Submodule.zero_mem _) _

theorem mono (h : Apart x y) (hle : |z| ≤ |x|) : Apart z y :=
  raw_between h (le_inf (abs_nonneg _) (abs_nonneg _)) (inf_le_inf hle le_rfl)

theorem add (h : Apart x z) (k : Apart y z) : Apart (x+y) z := by
  refine raw_between ((raw C).add_mem h k) (le_inf (abs_nonneg _) (abs_nonneg _)) ?_
  rw [le_def]
  intro p
  simp only [inf_apply,abs_apply,add_apply]
  have hx := abs_nonneg (x p)
  have hy := abs_nonneg (y p)
  have hz := abs_nonneg (z p)
  have ha := abs_add_le (x p) (y p)
  simp only [min_def]
  split_ifs <;> linarith

theorem scale_left (h : Apart x z) (r : ℝ) : Apart (r • x) z := by
  let c := max |r| 1
  refine raw_between ((raw C).smul_mem c h) (le_inf (abs_nonneg _) (abs_nonneg _)) ?_
  rw [le_def]
  intro p
  simp only [inf_apply,abs_apply,smul_apply,abs_mul]
  have h₁ : |r| * |x p| ≤ c * |x p| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h₂ : |z p| ≤ c * |z p| := le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _)
  rcases le_total |x p| |z p| with he | he
  · rw [min_eq_left he]
    exact (min_le_left _ _).trans h₁
  · rw [min_eq_right he]
    exact (min_le_right _ _).trans h₂

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Y C}
    (h : ∀ i ∈ s, Apart (f i) z) : Apart (∑ i ∈ s, f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero z
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem closed (z : Y C) : IsClosed {x | Apart x z} := by
  have hc : Continuous (fun x : Y C => |x| ⊓ |z|) :=
    (continuous_id.sup continuous_id.neg).inf continuous_const
  exact raw_closed.preimage hc

theorem abs_add (h : Apart x y) : |x+y| - (|x|+|y|) ∈ raw C := by
  refine raw_dom ((raw C).smul_mem (2:ℝ) h) ?_
  rw [le_def]
  intro p
  simp only [abs_apply,sub_apply,add_apply,smul_apply,inf_apply]
  have h₁ := abs_add_le (x p) (y p)
  have h₂ : |x p| ≤ |x p + y p| + |y p| := by
    simpa using abs_sub (x p + y p) (y p)
  have h₃ : |y p| ≤ |x p + y p| + |x p| := by
    simpa using abs_sub (x p + y p) (x p)
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),min_def]
  split <;> linarith

theorem abs_sum {ι : Type*} (s : Finset ι) (f : ι → Y C)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart (f i) (f j)) :
    |∑ i ∈ s, f i| - ∑ i ∈ s, |f i| ∈ raw C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have ha : Apart (f i) (∑ j ∈ s, f j) :=
      (sum s fun j hj => h j (mem_insert_of_mem hj) i (mem_insert_self ..)
        (fun e => hi (e ▸ hj))).symm
    have hh := ih (fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    convert (raw C).add_mem ha.abs_add hh using 1
    abel

end Apart

def Good (x : Y C) : Prop := Apart (delta x) (base C)

namespace Good

theorem of_U (h : x ∈ U C) : Good x := Apart.of_raw (mem_U.mp h) _

theorem add (h : Good x) (k : Good y) : Good (x+y) := by
  rw [Good,map_add]
  exact Apart.add h k

theorem smul (h : Good x) (r : ℝ) : Good (r • x) := by
  rw [Good,map_smul]
  exact Apart.scale_left h r

theorem closed : IsClosed {x : Y C | Good x} := (Apart.closed _).preimage delta.continuous

theorem abs_delta (h : Good x) : delta |x| - |delta x| ∈ raw C := by
  have ha : Apart (shift x) (delta x) :=
    ((Apart.symm h).scale_left ‖x‖).mono ((abs_shift_le x).trans (le_abs_self _))
  have he := ha.abs_add
  rw [delta_eq x,add_sub_cancel,shift_abs] at he
  rw [delta_eq |x|,sub_sub]
  exact he

theorem ideal (h : Good x) (hy : y ∈ U C) (hxy : |x| ≤ |y|) : x ∈ U C := by
  have ha := (Apart.symm h).scale_left (‖x‖ + ‖y‖)
  have he : |delta x| ≤ |delta y| + (‖x‖ + ‖y‖) • base C := by
    have hu : |x - shift x| ≤ |x| + |shift x| := by
      simpa [sub_eq_add_neg] using abs_add_le x (-(shift x))
    have hv := abs_add_le (delta y) (shift y)
    rw [delta_eq y, sub_add_cancel] at hv
    rw [delta_eq x,add_smul,add_comm (‖x‖ • _), ← add_assoc]
    exact hu.trans (add_le_add (hxy.trans (hv.trans (add_le_add le_rfl (abs_shift_le y))))
      (abs_shift_le x))
  rw [mem_U]
  refine raw_dom ((raw C).add_mem (raw_abs (mem_U.mp hy)) ha) ?_
  rw [le_def]
  intro p
  have ht := le_def.mp he p
  simp only [add_apply,inf_apply,abs_apply] at ht ⊢
  have hn := abs_nonneg (delta y p)
  have hpos := le_abs_self (((‖x‖+‖y‖) • base C) p)
  rw [min_def]
  split <;> linarith

end Good

theorem U_abs (hy : y ∈ U C) : |y| ∈ U C :=
  mem_U.mpr (by
    have h := (raw C).add_mem (Good.of_U hy).abs_delta (raw_abs (mem_U.mp hy))
    rwa [sub_add_cancel] at h)

theorem U_inf (hx : x ∈ U C) (hy : y ∈ U C) : x ⊓ y ∈ U C := by
  rw [inf_eq_half_smul_add_sub_abs_sub' ℝ]
  exact (U C).smul_mem _ ((U C).sub_mem ((U C).add_mem hx hy)
    (U_abs ((U C).sub_mem hy hx)))

theorem abs_smul_nn (r : ℝ) (hy : 0 ≤ y) : |r • y| = |r| • y := by
  ext p
  rw [abs_apply,smul_apply,abs_mul,abs_of_nonneg (nonneg.mp hy p),smul_apply]

theorem abs_expansion {ι : Type*} (f : ι → Y C)
    (hp : ∀ i, 0 ≤ f i) (hg : ∀ i, Apart (f i) (base C))
    (ha : ∀ i j, i ≠ j → Apart (f i) (f j))
    (u : Y C) (hu : u ∈ U C) (s : Finset ι) (c : ι → ℝ) :
    |u + ∑ i ∈ s, c i • lift (f i)| - ∑ i ∈ s, |c i| • lift (f i) ∈ U C := by
  let z := u + ∑ i ∈ s, c i • lift (f i)
  have hz : delta z = delta u + ∑ i ∈ s, c i • f i := by
    simp [z,map_add,map_sum,map_smul]
  have hb : Good z := by
    rw [Good,hz]
    exact (Apart.of_raw (mem_U.mp hu) _).add (Apart.sum s fun i _ => (hg i).scale_left _)
  have hh : |∑ i ∈ s, c i • f i| - ∑ i ∈ s, |c i| • f i ∈ raw C := by
    have ht := Apart.abs_sum s (fun i => c i • f i)
      (fun i _ j _ hij => (((ha i j hij).scale_left (c i)).symm.scale_left (c j)).symm)
    simpa only [abs_smul_nn _ (hp _)] using ht
  have hu' : |delta z| - |∑ i ∈ s, c i • f i| ∈ raw C := by
    apply raw_solid (mem_U.mp hu)
    rw [hz]
    simpa using abs_abs_sub_abs_le (delta u + ∑ i ∈ s, c i • f i) (∑ i ∈ s, c i • f i)
  rw [mem_U,map_sub,map_sum]
  simp only [map_smul,delta_lift]
  exact (show delta |z| - ∑ i ∈ s, |c i| • f i ∈ raw C from by
    convert (raw C).add_mem hb.abs_delta ((raw C).add_mem hu' hh) using 1
    abel)

end BL.RK.Y
