import Lean_Code.CM.Base.Evaluation

/-! Contractive insertion into a positive row. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Base

variable {m : ℕ}

def embedSc (x : Row m) (n l : ℕ) := if l = m+1 then Row.fst x n else 0

def embedAux (x : Row m) (h : Sel) (q : Orbit) (u : Pt) :=
  if cell h m ∈ (point q).val then
    Extend.extend (point q) (flag (cell h m)) u * Row.aux x q u
  else wt (rowOf h) q * loc (cell h m) (Row.fst x) u

theorem embed_trace (x : Row m) (h : Sel) (q : Orbit) :
    Trace (point q) (fun n => wt (rowOf h) q * embedSc x n (h n)) (embedAux x h q) := by
  by_cases hh : cell h m ∈ (point q).val
  · have he : wt (rowOf h) q = wt m q := by
      cases q with
      | none => rw [row_mem (show cell h m ∈ base.val from hh)]
      | some a => rfl
    have hg : Bounded (flag (cell h m)) := ⟨1,zero_le_one,flag_le _⟩
    refine ((Extend.trace _ hg).mul (Row.trace x q)).congr ?_ ?_
    · intro n
      by_cases hn : n ∈ cell h m
      · simp [embedSc,flag,hn,he,show h n = m+1 from hn]
      · simp [embedSc,flag,hn,he,show h n ≠ m+1 from hn]
    · exact fun _ => if_pos hh
  · refine ((loc_trace _ hh (Row.fst_bdd x)).scale (wt (rowOf h) q)).congr ?_ ?_
    · intro n
      by_cases hn : n ∈ cell h m
      · simp [embedSc,flag,hn,show h n = m+1 from hn]
      · simp [embedSc,flag,hn,show h n ≠ m+1 from hn]
    · exact fun _ => if_neg hh

theorem embed_bound (x : Row m) (i : Ω ⊕ Aux) :
    |pair (embedSc x) (embedAux x) i| ≤ 1 * ‖x‖ := by
  rw [one_mul]
  rcases i with ⟨n,l⟩|⟨h,q,u⟩
  · rw [pair,embedSc]
    split
    · exact Row.fst_le _ _
    · simp
  rw [pair,embedAux]
  split
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Extend.bound _ zero_le_one (flag_le _) _)).trans (Row.aux_le _ _ _)
  · rw [abs_mul,abs_of_nonneg (wt_nn _ _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (wt_le _ _)).trans
    unfold loc
    split
    · exact Free.tr_bound _ (norm_nonneg _) (Row.fst_le _)
    · simp

theorem embed_add (x y : Row m) (h : Sel) (q u) :
    embedAux (x+y) h q u = embedAux x h q u + embedAux y h q u := by
  have he : Row.fst (x+y) = fun n => Row.fst x n + Row.fst y n := rfl
  simp only [embedAux,loc,Row.aux_add,he,Free.tr_add _ (Row.fst_bdd x) (Row.fst_bdd y)]
  split_ifs <;> ring

theorem embed_mul (x : Row m) (c : ℝ) (h : Sel) (q u) :
    embedAux (c • x) h q u = c * embedAux x h q u := by
  have he : Row.fst (c • x) = fun n => c * Row.fst x n := rfl
  simp only [embedAux,loc,Row.aux_smul,he,Free.tr_mul _ _ (Row.fst_bdd x)]
  split_ifs <;> ring

def embed (m : ℕ) : Row m →L[ℝ] Y :=
  El.op space 1 zero_le_one (fun x => pair (embedSc x) (embedAux x))
    (by
      rintro x y (⟨n,l⟩|⟨h,q,u⟩)
      · simp only [pair,embedSc,Row.fst_add]; split <;> simp
      · exact embed_add _ _ _ _ _)
    (by
      rintro c x (⟨n,l⟩|⟨h,q,u⟩)
      · simp only [pair,embedSc,Row.fst_smul]; split <;> simp
      · exact embed_mul _ _ _ _ _)
    (fun x j => embed_trace x j.1 j.2)
    embed_bound

theorem embed_norm (m : ℕ) : ‖embed m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    El.bound _ (by positivity) (embed_bound x)

@[simp] theorem embed_sc (x : Row m) (n l) :
    sc (embed m x) n l = if l = m+1 then Row.fst x n else 0 := rfl

theorem embed_scalar (m) {b} (hb : Tendsto b atTop (𝓝 (0:ℝ))) :
    Scalar (embed m (Row.J m b hb)) := by
  intro h q u
  change embedAux (Row.J m b hb) h q u = 0
  have ht (r : Free) : r.tr b = 0 := (hb.mono_left r.property).limUnder_eq
  have hf : Row.fst (Row.J m b hb) = b := rfl
  simp [embedAux,loc,hf,ht]

end BL.CM.Base
