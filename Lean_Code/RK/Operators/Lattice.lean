import Lean_Code.RK.Operators.Representation

/-!
# Lattice operations on the regular operators

The image of the positive cone in the coordinate product is solid.
This realizes the positive part of every difference. The least and
greatest bound checks use the entire regular space.
-/
open Filter Topology Set
noncomputable section
namespace BL.RK.Op
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
  {I G : Type}
variable [DecidableEq I] [DecidableEq G] {d : Data E F I G}

variable {T S : E →L[ℝ] F} {a b : Coords I G F}

section Basic
omit [HasSolidNorm F] [HasSolidNorm E] [PosSMulMono ℝ F] [CompleteSpace F]

omit [IsOrderedAddMonoid E] in
theorem Pos.add (h : Pos T) (k : Pos S) : Pos (T + S) :=
  fun x hx => add_nonneg (h x hx) (k x hx)

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem Pos.reg (h : Pos T) : Reg T := ⟨T,0,h, fun _x _ => le_rfl,(sub_zero T).symm⟩

omit [IsOrderedAddMonoid E] in
theorem Reg.sub (h : Reg T) (k : Reg S) : Reg (T-S) := by
  obtain ⟨A,B,hA,hB,rfl⟩ := h
  obtain ⟨C,D,hC,hD,rfl⟩ := k
  exact ⟨A+D,B+C,hA.add hD,hB.add hC,by abel⟩

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem Rep.neg (ha : Rep d T a) : Rep d (-T) (-a) := by
  simpa only [zero_sub] using (rep_zero d).sub ha

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem Rep.add (ha : Rep d T a) (hb : Rep d S b) : Rep d (T+S) (a+b) := by
  simpa only [sub_neg_eq_add] using ha.sub hb.neg

end Basic

theorem Rep.smaller (ha : Rep d T a) (hb : 0 ≤ b) (hle : b ≤ a) :
    ∃ B, Rep d B b ∧ Pos B := by
  obtain ⟨A,D,_,hs,_,hU,hg⟩ := ha
  obtain ⟨C,hC⟩ := smaller_series d.ev d.evPos _ _ hb.2.2.1 hle.2.2.1 A hs
  obtain ⟨H,hH,hH'⟩ := d.smaller_residual D hU b.2.2.2 hb.2.2.2
    (fun i => (hle.2.2.2 i).trans_eq (hg i).symm)
  let B := b.1 • d.P₀ + b.2.1 • d.P₁ + C + H
  have hr : Rep d B b := ⟨C,H,fun _ => rfl,fun x _ => hC x,
    d.shell_limit C _ hb.2.2.1 (fun x _ => hC x),hH,hH'⟩
  exact ⟨B,hr,hr.pos.mpr hb⟩


theorem Rep.positive_part (ha : Rep d T a) (hT : Reg T) :
    ∃ B, Rep d B a⁺ ∧ Pos B := by
  obtain ⟨U,V,hU,hV,rfl⟩ := hT
  obtain ⟨u,hu,hu'⟩ := d.positive U hU
  obtain ⟨v,hv,hv'⟩ := d.positive V hV
  rw [ha.unique (hu.sub hv)]
  exact hu.smaller (posPart_nonneg _) (sup_le (sub_le_self _ hv') hu')

theorem Rep.meet (ha : Rep d T a) (hb : Rep d S b) (hT : Reg T) (hS : Reg S) :
    ∃ B, Rep d B (a ⊓ b) ∧ Reg B := by
  obtain ⟨C,hC,hC'⟩ := (ha.sub hb).positive_part (hT.sub hS)
  rw [inf_eq_sub_posPart_sub]
  exact ⟨_,ha.sub hC,hT.sub hC'.reg⟩

theorem Rep.join (ha : Rep d T a) (hb : Rep d S b) (hT : Reg T) (hS : Reg S) :
    ∃ B, Rep d B (a ⊔ b) ∧ Reg B := by
  obtain ⟨C,hC,hC'⟩ := (ha.sub hb).positive_part (hT.sub hS)
  have he : a ⊔ b = (a - b)⁺ + b := by rw [posPart_def,sup_add,sub_add_cancel,zero_add]
  rw [he]
  obtain ⟨U,V,hU,hV,rfl⟩ := hS
  exact ⟨_,hC.add hb,C+U,V,hC'.add hU,hV,by abel⟩


def Join (T S U : E →L[ℝ] F) := Reg U ∧ Le T U ∧ Le S U ∧
  ∀ V, Reg V → Le T V → Le S V → Le U V
def Meet (T S U : E →L[ℝ] F) := Reg U ∧ Le U T ∧ Le U S ∧
  ∀ V, Reg V → Le V T → Le V S → Le V U

omit [CompleteSpace F] in
theorem Rep.isJoin (ha : Rep d T a) (hb : Rep d S b) {U : E →L[ℝ] F}
    (hu : Rep d U (a ⊔ b)) (hr : Reg U) : Join T S U := by
  refine ⟨hr,(ha.le hu).mpr le_sup_left,(hb.le hu).mpr le_sup_right,fun V hV h1 h2 => ?_⟩
  obtain ⟨c,hc⟩ := d.regular V hV
  exact (hu.le hc).mpr (sup_le ((ha.le hc).mp h1) ((hb.le hc).mp h2))

omit [CompleteSpace F] in
theorem Rep.isMeet (ha : Rep d T a) (hb : Rep d S b) {U : E →L[ℝ] F}
    (hu : Rep d U (a ⊓ b)) (hr : Reg U) : Meet T S U := by
  refine ⟨hr,(hu.le ha).mpr inf_le_left,(hu.le hb).mpr inf_le_right,fun V hV h1 h2 => ?_⟩
  obtain ⟨c,hc⟩ := d.regular V hV
  exact (hc.le hu).mpr (le_inf ((hc.le ha).mp h1) ((hc.le hb).mp h2))

variable (d) in
include d in
theorem Data.lattice (S : E →L[ℝ] F) (hS : Reg S) (T : E →L[ℝ] F) (hT : Reg T) :
    (∃ U, Join S T U) ∧ (∃ L, Meet S T L) := by
  obtain ⟨a,ha⟩ := d.regular S hS
  obtain ⟨b,hb⟩ := d.regular T hT
  obtain ⟨U,hu,hU⟩ := ha.join hb hS hT
  obtain ⟨L,hl,hL⟩ := ha.meet hb hS hT
  exact ⟨⟨U,ha.isJoin hb hu hU⟩,⟨L,ha.isMeet hb hl hL⟩⟩

omit [CompleteSpace F] in
theorem Data.axes (d : Data E F I G) :
    Meet d.P₀ d.P₁ 0 ∧ Join (d.P₀-d.P₁) (-(d.P₀-d.P₁)) (d.P₀+d.P₁) ∧
      Join (d.P₀-d.P₁) 0 d.P₀ := by
  have hp := rep_left d
  have hq := rep_right d
  have hh := hp.sub hq
  have h0 : Pos d.P₀ := d.hP₀
  have h1 : Pos d.P₁ := d.hP₁
  refine ⟨hp.isMeet hq ?_ (Pos.reg (fun _ _ => le_rfl)),
    hh.isJoin hh.neg ?_ (h0.add h1).reg,hh.isJoin (rep_zero d) ?_ h0.reg⟩
  · convert rep_zero d using 1
    ext <;> norm_num
  · convert hp.add hq using 1
    ext <;> norm_num
  · convert hp using 1
    ext <;> norm_num

end BL.RK.Op
