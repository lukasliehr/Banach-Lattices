import Lean_Code.AM.Selection.Prepare
import Lean_Code.AM.Selection.Diagonal

/-! # One stage of selection and the diagonal readout -/

open Filter Topology Set
noncomputable section

namespace BL.Q5.Select

private theorem dot_cont (y : V) : Continuous (fun x : V => x ⬝ᵥ y) := by
  simp only [dotProduct, Fin.sum_univ_two]
  fun_prop

private theorem own_limit {t : Test} {ξ : Branch} (P : Prepared t ξ) (y : Row)
    (hy : ∀ l, ‖y l‖ ≤ 1) (i : S) (v : V)
    (hval : ∀ n, y (P.r (stride i n)) = v)
    (hzero : Tendsto (fun n => pairing (P.err n) y - P.err n (P.r n) ⬝ᵥ y (P.r n))
      atTop (𝓝 0)) :
    Tendsto (fun n => pairing (t.a (P.r (stride i n))) y)
      atTop (𝓝 (pairing P.u y + P.z ⬝ᵥ v)) := by
  have hd : Tendsto (fun n => P.err n (P.r n) ⬝ᵥ v) atTop (𝓝 (P.z ⬝ᵥ v)) :=
    ((dot_cont v).tendsto _).comp P.diag
  refine (P.thin (stride i) (stride_inc i)).restore hy (L := P.z ⬝ᵥ v) ?_
  have h := (hzero.add hd).comp (stride_inc i).tendsto_atTop
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  change pairing (P.err (stride i n)) y -
      P.err (stride i n) (P.r (stride i n)) ⬝ᵥ y (P.r (stride i n)) +
      P.err (stride i n) (P.r (stride i n)) ⬝ᵥ v = pairing (P.err (stride i n)) y
  rw [hval, sub_add_cancel]

/-- At the given fresh branch, prepare convergence for all as-yet unspecified
later vectors except on a countable set. For those exceptional labels which
occur earlier, use the actual vector supplied in the history. -/
theorem stage (t : Test) (v : S → V) (hv : ∀ i, ‖v i‖ ≤ 1) (ξ : Branch)
    (past : Branch → Row) (hp : ∀ η l, ‖past η l‖ ≤ 1) :
    ∃ e : Entry, e.label = ξ ∧ Fits t v e ∧
      ∀ η ∈ e.bad, HasLimit fun n => pairing (t.a (e.r n)) (past η) := by
  obtain ⟨P⟩ := prepare t ξ
  obtain ⟨r,H,hr,hc,hfuture⟩ := exceptions P.bounded P.null
  let R := P.thin r hr
  obtain ⟨s,hs,hobs,hpast⟩ := R.past_limits H hc past hp
  let U := R.thin s hs
  obtain ⟨q,hq,hdiag⟩ := offDiagonal U.bounded U.null U.inc
  let W := U.thin q hq
  let e : Entry := ⟨ξ, H, hc, W.r, W.inc, W.sub⟩
  refine ⟨e, rfl, ⟨fun k => (hobs k).subseq hq, W.c0, ?_, ?_⟩,
    fun η hη => (hpast η hη).subseq hq⟩
  · intro η hη y hy hy0
    have ht := (hfuture η hη y hy hy0).comp (hs.comp hq).tendsto_atTop
    exact ⟨_, W.restore hy (L := 0) ht⟩
  · refine ⟨W.z, pairing W.u (e.vector v), W.ne, ?_⟩
    intro i
    have he (l : ℕ) (hl : l ∉ range (U.r ∘ q)) : e.vector v l = 0 :=
      Set.indicator_of_notMem hl _
    exact own_limit W (e.vector v) (e.vector_bound hv) i (v i)
      (e.vector_stride v i) (hdiag _ (e.vector_bound hv) he)

end BL.Q5.Select
