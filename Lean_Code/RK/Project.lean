import Lean_Code.RK.Representation

/-! # The two coordinate maps and their common diagonal -/

open Filter Topology Set Finset
noncomputable section
namespace BL.RK

open Y

/-- Name 0 is the common tree, names 1 and 2 distinguish the copies. -/
def nameTo (c : Src) : Tgt := if c = 0 then 0 else 1
def select (j : Fin 2) (c : Tgt) : Src := if c = 0 then 0 else j.succ
def pi (p : Vertex Src) : Vertex Tgt := (nameTo p.1,p.2)
def pick (j : Fin 2) (q : Vertex Tgt) : Vertex Src := (select j q.1,q.2)

@[simp] theorem pi_child (t : Vertex Src) (n : ℕ) (i : K n) :
    pi (child t n i) = child (pi t) n i := rfl
@[simp] theorem pick_child (j : Fin 2) (t : Vertex Tgt) (n : ℕ) (i : K n) :
    pick j (child t n i) = child (pick j t) n i := rfl

@[simp] theorem pi_pick (j : Fin 2) (q : Vertex Tgt) : pi (pick j q) = q := by
  rcases q with ⟨c,l⟩
  fin_cases c <;> fin_cases j <;> rfl

theorem pick_pi (p : Vertex Src) : pick 0 (pi p) = p ∨ pick 1 (pi p) = p := by
  rcases p with ⟨c,l⟩
  fin_cases c
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

theorem pick_pi_iff (p : Vertex Src) (j : Fin 2) :
    pick j (pi p) = p ↔ p.1 = 0 ∨ p.1 = j.succ := by
  rcases p with ⟨c,l⟩
  simp only [pick,pi,Prod.mk.injEq,and_true]
  fin_cases c <;> fin_cases j <;> decide

theorem pick_eq_iff (p : Vertex Src) (j : Fin 2) (q : Vertex Tgt) :
    pick j q = p ↔ (p.1 = 0 ∨ p.1 = j.succ) ∧ q = pi p := by
  constructor
  · rintro rfl
    simp [← pick_pi_iff]
  · rintro ⟨h,rfl⟩
    exact (pick_pi_iff _ _).mpr h

def projFun (j : Fin 2) (x : Y Src) : Y Tgt :=
  Y.mk (fun t => x (pick j t)) (a := ‖x‖)
    ⟨norm_nonneg _,fun _ => x.apply_le _,fun t n => x.row_le (pick j t) n⟩

def proj (j : Fin 2) : Y Src →L[ℝ] Y Tgt := LinearMap.mkContinuous
  { toFun := projFun j
    map_add' := fun _ _ => Y.ext (fun _ => rfl)
    map_smul' := fun _ _ => Y.ext (fun _ => rfl)} 1 (fun x => by
      rw [one_mul]
      exact Y.norm_le (x := projFun j x) ⟨norm_nonneg _,fun _ => x.apply_le _,
        fun t n => x.row_le (pick j t) n⟩)

@[simp] theorem proj_apply (j : Fin 2) (x : Y Src) (q : Vertex Tgt) :
    proj j x q = x (pick j q) := rfl

theorem proj_norm (j : Fin 2) (x : Y Src) : ‖proj j x‖ ≤ ‖x‖ :=
  Y.norm_le ⟨norm_nonneg _,fun _ => x.apply_le _,fun t n => x.row_le (pick j t) n⟩

theorem proj_abs (j : Fin 2) (x : Y Src) : proj j |x| = |proj j x| := Y.ext fun _ => rfl

theorem proj_pos (j : Fin 2) {x : Y Src} (h : 0 ≤ x) : 0 ≤ proj j x :=
  Y.nonneg.mpr fun t => Y.nonneg.mp h (pick j t)

theorem proj_delta (j : Fin 2) (x : Y Src) : proj j (delta x) = delta (proj j x) := by
  apply Y.ext
  intro t
  rcases vertex_cases t with ⟨c,rfl⟩|⟨s,n,i,rfl⟩ <;> rfl

theorem proj_lift (j : Fin 2) (x : Y Src) : proj j (lift x) = lift (proj j x) := by
  apply delta.injective
  rw [← proj_delta,delta_lift,delta_lift]

theorem proj_raw (j : Fin 2) {x : Y Src} (h : x ∈ raw Src) : proj j x ∈ raw Tgt := by
  refine closure_minimal (s := (fd Src : Set (Y Src)))
    (t := (proj j) ⁻¹' (raw Tgt : Set (Y Tgt))) ?_
    (raw_closed.preimage (proj j).continuous) h
  rintro y ⟨S,hS,e⟩
  refine mem_raw_finite (hS.image pi) ?_
  intro p hp
  exact e (pick j p) (fun hh => hp ⟨_,hh,pi_pick _ _⟩)

theorem proj_U (j : Fin 2) {x : Y Src} (h : x ∈ U Src) : proj j x ∈ U Tgt := by
  rw [mem_U,← proj_delta]
  exact proj_raw j (mem_U.mp h)

theorem proj_atom (j : Fin 2) (p : Vertex Src) :
    proj j (atom p) = if p.1 = 0 ∨ p.1 = j.succ then atom (pi p) else 0 := by
  classical
  ext q
  by_cases h : p.1 = 0 ∨ p.1 = j.succ <;> simp [h,pick_eq_iff]

theorem proj_root (j : Fin 2) (p : Vertex Src) :
    proj j (root p) = if p.1 = 0 ∨ p.1 = j.succ then root (pi p) else 0 := by
  rw [root,proj_lift,proj_atom]
  split <;> simp [root]

theorem proj_normal (j : Fin 2) : Normal (proj j) := by
  intro ι l f x y hb ht q
  exact ht _

namespace Mat

variable (M : Mat Src Tgt)

def diag (p : Vertex Src) := M.entry p (pi p)
theorem diag_nn (p : Vertex Src) : 0 ≤ M.diag p := M.nn _ _
theorem diag_le (p : Vertex Src) : M.diag p ≤ ‖M.op‖ := M.entry_le _ _

def offCol (p : Vertex Src) := mask {q | pi p ≠ q} (M.op (atom p))
theorem offCol_pos (p : Vertex Src) : 0 ≤ M.offCol p := mask_nonneg _ (M.pos (atom_nonneg _))
theorem offCol_le (p : Vertex Src) : M.offCol p ≤ M.op (atom p) :=
  mask_le _ (M.pos (atom_nonneg _))

def off : Mat Src Tgt :=
  Col.matrix M.offCol ‖M.op‖ M.offCol_pos (M.dominated_cols M.offCol_pos M.offCol_le)

theorem off_atom (p : Vertex Src) : M.off.op (atom p) = M.offCol p :=
  Col.matrix_atom M.offCol ‖M.op‖ M.offCol_pos _ p

theorem off_zero (p : Vertex Src) : M.off.op (atom p) (pi p) = 0 := by
  rw [off_atom]
  exact mask_of_notMem (show pi p ∉ {q | pi p ≠ q} from fun h => h rfl) _

theorem off_le {x : Y Src} (hx : 0 ≤ x) : M.off.op x ≤ M.op x := by
  have hh : Normal (M.op - M.off.op) := Y.Normal.sub M.normal M.off.normal
  have h := hh.pos (fun p => by
    rw [_root_.sub_apply,off_atom,sub_nonneg]; exact M.offCol_le p) hx
  rwa [_root_.sub_apply,sub_nonneg] at h

theorem diag_atom (p : Vertex Src) :
    M.op (atom p) - M.off.op (atom p) = M.diag p • atom (pi p) := by
  classical
  rw [off_atom]
  ext q
  by_cases h : pi p = q
  · subst q
    simp [offCol,mask_apply,diag,entry]
  · simp [offCol,mask_apply,h,Ne.symm h]

end Mat
end BL.RK
