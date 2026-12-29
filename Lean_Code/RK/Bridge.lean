import Lean_Code.RK.Request
import Lean_Code.RK.Operators
import Lean_Code.RK.Statement
import Lean_Code.RK.Fatou

/-! # The selected families give the two Banach lattices -/
open Filter Topology Set
open scoped Classical
noncomputable section
namespace BL.RK

open Y

namespace Family
variable {C I : Type} (A : Family C I)

def subU : Submodule ℝ A.X := (U C).comap A.space.subtype

def generator (i : I) : A.X := ⟨A.gen i,A.gen_space i⟩
def coeff (i : I) : A.X →L[ℝ] ℝ := (read (A.v i)).comp A.space.subtypeL
def coord (p : Vertex C) : A.X →L[ℝ] ℝ := (ev p).comp A.space.subtypeL
def sh (p : Vertex C) (n : ℕ) : A.X := ⟨shell p n,A.U_space (shell_U p n)⟩

theorem sub_val (s : Finset I) (c : I → ℝ) :
    (∑ i ∈ s, c i • A.generator i : A.X).val = ∑ i ∈ s, c i • A.gen i := by
  change A.space.subtype _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul A.space.subtype _ _

theorem dense_gen :
    Dense ((A.subU ⊔ Submodule.span ℝ (range A.generator) : Submodule ℝ A.X) : Set A.X) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hh : x.val ∈ closure (A.core : Set (Y C)) := x.property
  obtain ⟨_,hy,hd⟩ := Metric.mem_closure_iff.mp hh ε he
  obtain ⟨u,hu,s,c,h⟩ := A.expand hy
  let z : A.X := ⟨u,A.U_space hu⟩
  let v := ∑ i ∈ s, c i • A.generator i
  have hv : v ∈ Submodule.span ℝ (range A.generator) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i)))
  refine ⟨z+v, Submodule.add_mem_sup (show z ∈ A.subU from hu) hv, ?_⟩
  change dist x.val (u + v.val) < ε
  rw [show v.val = _ from A.sub_val s c,← h]
  exact hd

theorem abs_gen (u : A.X) (hu : u ∈ A.subU) (s : Finset I) (c : I → ℝ) :
    |u + ∑ i ∈ s, c i • A.generator i| - ∑ i ∈ s, |c i| • A.generator i ∈ A.subU := by
  change |u.val + (∑ i ∈ s, c i • A.generator i : A.X).val| -
    (∑ i ∈ s, |c i| • A.generator i : A.X).val ∈ U C
  rw [A.sub_val,A.sub_val]
  exact A.abs_remainder _ hu s c

theorem coord_limit [DecidableEq (Vertex C)] (p q : Vertex C) :
    Tendsto (fun n => A.coord q (A.sh p n)) atTop (𝓝 (if q = p then 1 else 0)) := by
  rw [← atom_apply p q]
  exact shell_limit p q

theorem no_atom (p : Vertex C) : atom p ∉ A.space := by
  intro hp
  have hh := (A.good (A.space.neg_mem hp)).child_bound p 0 (fun N =>
    ⟨N,le_rfl,fun i => by simp [child_ne]⟩)
  norm_num at hh

end Family


namespace System

variable (S : System)

theorem pos_proj (j : Fin 2) (x : S.E.X) (hx : 0 ≤ x) : 0 ≤ S.Proj j x :=
  proj_pos j hx

theorem norm_proj (j : Fin 2) : ‖S.Proj j‖ ≤ 1 :=
  (S.Proj j).opNorm_le_bound zero_le_one fun x => (one_mul ‖x‖).symm ▸ proj_norm j x.val

theorem abs_proj (j : Fin 2) (x : S.E.X) : S.Proj j |x| = |S.Proj j x| :=
  Subtype.ext (proj_abs j x.val)

theorem singular_shell (j k : Fin 2) (hjk : j ≠ k) :
    ∃ p, (∀ n, S.Proj k (S.E.sh p n) = 0) ∧
      ¬∃ y, Tendsto (fun n => S.Proj j (S.E.sh p n)) atTop (𝓝 y) := by
  let p : Vertex Src := (j.succ,[])
  have hk : ¬(p.1 = 0 ∨ p.1 = k.succ) := by simp [p,hjk]
  have hj : p.1 = 0 ∨ p.1 = j.succ := Or.inr rfl
  refine ⟨p,fun n => ?_,?_⟩
  · have h0 : proj k (root p) = 0 := by rw [proj_root,if_neg hk]
    apply le_antisymm _ (S.pos_proj k _ (shell_pos p n))
    have hl := (shell_le p n).trans_eq (shell_zero p)
    exact (Op.pos_mono (T := proj k) (fun _ hx => proj_pos k hx) hl).trans_eq h0
  · rintro ⟨y,hy⟩
    have he : y.val = proj j (atom p) := by
      apply Y.ext
      intro q
      exact tendsto_nhds_unique (((S.F.coord q).continuous.tendsto y).comp hy)
        (shell_limit p (pick j q))
    rw [proj_atom,if_pos hj] at he
    exact S.F.no_atom (pi p) (he ▸ y.property)

def focus : S.E.X := ⟨root (0,[]),S.E.U_space (root_U _)⟩

theorem focus_pos : 0 < S.focus := by
  refine lt_of_le_of_ne (show 0 ≤ S.focus from root_pos _) ?_
  intro h
  have hh := root_here ((0,[]) : Vertex Src)
  change 1 ≤ S.focus.val (0,[]) at hh
  rw [← h] at hh
  exact one_pos.not_ge hh

theorem image_pos (j : Fin 2) : 0 < S.Proj j S.focus := by
  refine lt_of_le_of_ne (S.pos_proj j _ S.focus_pos.le) ?_
  intro h
  have hh : 1 ≤ (S.Proj j S.focus).val (0,[]) := by
    change 1 ≤ proj j (root (0,[])) (0,[])
    rw [proj_root,if_pos (Or.inl rfl)]
    exact root_here _
  rw [← h] at hh
  exact one_pos.not_ge hh

theorem focus_else (c : Src) (h : c ≠ 0) (l : List Edge) : S.focus.val (c,l) = 0 := by
  change lift (atom (0,[])) (c,l) = 0
  induction l with
  | nil => simp [h]
  | cons e l ih =>
    obtain ⟨n,i⟩ := e
    change lift (atom (0,[])) (child (c,l) n i) = 0
    rw [lift_child,ih]
    simp [child]

theorem same_interval (x : S.E.X) (hx : |x| ≤ S.focus) : S.Proj 0 x = S.Proj 1 x := by
  have hz (c : Src) (h : c ≠ 0) (l : List Edge) : x.val (c,l) = 0 := by
    have he : |x.val (c,l)| ≤ S.focus.val (c,l) :=
      Y.le_def.mp (show |x.val| ≤ S.focus.val from hx) _
    rw [S.focus_else c h l] at he
    exact abs_nonpos_iff.mp he
  apply Subtype.ext
  apply Y.ext
  rintro ⟨c,l⟩
  fin_cases c
  · rfl
  · exact (hz 1 (by decide) l).trans (hz 2 (by decide) l).symm

end System

theorem System.statement (S : System)
  (hdec : ∀ (T : S.E.X →L[ℝ] S.F.X), (∀ x, 0 ≤ x → 0 ≤ T x) →
     ∃ (c₀ c₁ : ℝ) (h : Vertex Src → S.F.X) (D : S.E.X →L[ℝ] S.F.X),
       0 ≤ c₀ ∧ 0 ≤ c₁ ∧ (∀ p, 0 ≤ h p) ∧ (∀ x, 0 ≤ x → 0 ≤ D x) ∧
       (∀ x : S.E.X, x.val ∈ Y.U Src → D x = 0) ∧
       ∀ x : S.E.X, 0 ≤ x → HasSum (fun p => x.val p • h p)
          (T x - c₀ • S.Proj 0 x - c₁ • S.Proj 1 x - D x)) : BL.Targets.rk := by
  obtain ⟨hl,hi,hs,hp⟩ := operators (I := Vertex Src) (G := Rank) S.E.coord S.E.subU S.E.generator S.E.coeff
    S.E.sh (S.Proj 0) (S.Proj 1)
    (fun p x hx => Y.nonneg.mp (show 0 ≤ x.val from hx) p)
    (fun i => S.E.gen_pos i) (fun i x => S.E.read_abs i x.property)
    (fun i _ hx => read_U (S.E.v i) hx) (fun i j => S.E.read_gen i j)
    S.E.dense_gen S.E.abs_gen (fun p n => shell_U p n) (fun p n => shell_pos p n)
    (fun p n => shell_le p n) S.E.coord_limit (S.pos_proj 0) (S.pos_proj 1)
    (S.singular_shell 0 1 (by decide)) (S.singular_shell 1 0 (by decide)) hdec
  refine ⟨S.E.X,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,
    S.F.X,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,
    S.E.atomless, S.F.atomless, S.E.interval_separable, S.F.interval_separable,
    S.E.notSigma, S.F.notSigma, S.E.vanishes, S.F.vanishes, hl,
    S.Proj 0, Op.Pos.reg (S.pos_proj 0), S.Proj 1, Op.Pos.reg (S.pos_proj 1),
    S.focus, S.pos_proj 0, S.pos_proj 1, S.norm_proj 0, S.norm_proj 1,
    S.abs_proj 0, S.abs_proj 1, hi,hs,hp, S.focus_pos, ?_, S.image_pos 0,
    S.same_interval, ?_, ?_⟩
  · exact S.same_interval _ (abs_of_pos S.focus_pos).le
  · constructor
    · rintro _ ⟨y,hy,rfl⟩
      change S.Proj 0 y - S.Proj 1 y ≤ 0
      rw [S.same_interval y hy,sub_self]
    · intro z hz
      have hh := hz (mem_image_of_mem (fun y => (S.Proj 0 - S.Proj 1) y)
        (show (0 : S.E.X) ∈ {y | |y| ≤ S.focus} from by
          rw [mem_ofPred_eq,abs_zero]; exact S.focus_pos.le))
      simpa using hh
  · exact add_pos (S.image_pos 0) (S.image_pos 1)

end BL.RK
