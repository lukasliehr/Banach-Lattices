import Lean_Code.Preduals.Atoms.Piece

/-!
# Integer tests on a compact set of atoms

Use open neighborhoods in the weak dual directly. The complement of
the closure of the wrong labels contains the given point. Compactness
leaves finitely many possible labels at each coordinate.
-/

open Filter Topology Set
open scoped BL
noncomputable section

namespace BL.A3.Atoms

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {U : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Selected D U L)

include h

theorem lift_atom {z : WeakDual ℝ Y} (hz : z ∈ atomic U) (hne : z ≠ 0) :
    ∃ x : D.E, emb U x = z ∧ Atom x ∧ ‖x‖ ≤ L := by
  obtain ⟨x,hx,_,hb⟩ := lift_ball h hz.1
  have ha := hz.2.resolve_left (fun h0 => hne (WeakDual.toStrongDual.injective
    (h0.trans (map_zero WeakDual.toStrongDual).symm)))
  rw [← hx] at ha
  exact ⟨x,hx,h.atom ha,hb⟩

private def wrong (D : Coordinate) (L : ℝ) (i : Index) (k : Option ℕ) :=
  {y : D.E | Atom y ∧ ‖y‖ ≤ L ∧ D.symbol y i ≠ k}

/-- Even an arbitrary fixed distortion cannot mask a change of symbol. -/
private theorem avoids {x : D.E} (hx : Atom x) (i : Index) :
    emb U x ∉ closure (emb U '' wrong D L i (D.symbol x i)) := by
  have hn := norm_pos_iff.mpr hx.2.1
  have hL := h.pos
  let ε := ‖x‖ / (2 * L * L)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨t,ht,ht'⟩ := D.symbol_sep x hx i ε he
  have hs : wrong D L i (D.symbol x i) ⊆ {y : D.E | ‖y‖ ≤ L ∧ D.p t y ≤ ε * L} := by
    rintro y ⟨hy,hyl,hyi⟩
    refine ⟨hyl,?_⟩
    rw [Coordinate.p,abs_of_nonneg hy.1,D.eval_apply]
    exact (ht' _ hy hyi).trans (mul_le_mul_of_nonneg_left hyl he.le)
  intro hcl
  obtain ⟨y,hy,hb⟩ := h.bound t L (ε * L) hL.le (mul_nonneg he.le hL.le)
    (emb U x) (closure_mono (Set.image_mono hs) hcl)
  have heq : y = x := emb_injective h hy
  rw [heq,Coordinate.p,abs_of_nonneg hx.1,D.eval_apply,ht] at hb
  have ha : L * (ε * L) = ‖x‖ / 2 := by unfold ε; field_simp
  exact (half_lt_self hn).not_ge (hb.trans_eq ha)

theorem missing {K : Set (WeakDual ℝ Y)} (hk : IsCompact K)
    (hka : K ⊆ atomic U) (hk0 : 0 ∉ K) (i : Index) :
    ∃ k : ℕ, ∀ x : D.E, emb U x ∈ K → D.symbol x i ≠ some k := by
  let O (q : Option ℕ) := (closure (emb U '' wrong D L i q))ᶜ
  have hop (q) : IsOpen (O q) := isClosed_closure.isOpen_compl
  have hcov : K ⊆ ⋃ q, O q := by
    intro z hz
    obtain ⟨x,rfl,hx,_⟩ := lift_atom h (hka hz) (by rintro rfl; exact hk0 hz)
    exact mem_iUnion.mpr ⟨D.symbol x i,avoids h hx i⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover O hop hcov
  obtain ⟨k,hk'⟩ := (s.finite_toSet.preimage
    (f := (some : ℕ → Option ℕ)) (Option.some_injective ℕ).injOn).exists_notMem
  refine ⟨k,?_⟩
  intro x hx he
  obtain ⟨y,hy,hat,hyn⟩ := lift_atom h (hka hx) (fun h0 => hk0 (h0 ▸ hx))
  have hyx : y = x := emb_injective h hy
  subst y
  obtain ⟨q,hq,hn⟩ := mem_iUnion₂.mp (hs hx)
  have hq' : D.symbol x i ≠ q := by
    rw [he]
    intro hq'
    exact hk' (show some k ∈ s from hq'.symm ▸ hq)
  exact hn (subset_closure ⟨x, ⟨hat,hyn,hq'⟩,rfl⟩)

theorem vanish_on_hull {K : Set (WeakDual ℝ Y)} (hka : K ⊆ atomic U) (hk0 : 0 ∉ K)
    {x : D.E} (hx : emb U x ∈ closure (convexHull ℝ (insert 0 K))) (t : D.H)
    (hz : ∀ y : D.E, emb U y ∈ K → Atom y → D.eval t y = 0) :
    D.eval t x = 0 := by
  let S := (Ici (0 : D.E) ∩ Metric.closedBall (0 : D.E) L) ∩
    ((D.eval t).ker : Set D.E)
  have hc : Convex ℝ S :=
    ((convex_Ici _).inter (convex_closedBall _ _)).inter (D.eval t).ker.convex
  have hsub : insert 0 K ⊆ emb U '' S := by
    rintro z (rfl | hzk)
    · refine ⟨0,⟨⟨le_rfl,?_⟩,Submodule.zero_mem _⟩,map_zero _⟩
      simpa using h.pos.le
    obtain ⟨y,he,ha,hy⟩ := lift_atom h (hka hzk) (by rintro rfl; exact hk0 hzk)
    refine ⟨y,⟨⟨ha.1,by simpa [Metric.mem_closedBall] using hy⟩,hz _ (he.symm ▸ hzk) ha⟩,he⟩
  have hu : S ⊆ {y : D.E | ‖y‖ ≤ L ∧ D.p t y ≤ 0} := by
    rintro y ⟨⟨hy,hn⟩,he⟩
    refine ⟨by simpa [Metric.mem_closedBall] using hn, ?_⟩
    rw [Coordinate.p,abs_of_nonneg (show 0 ≤ y from hy)]
    exact (show D.eval t y = 0 from he).le
  have hm := (convexHull_min hsub (hc.linear_image (emb U))).trans (Set.image_mono hu)
  obtain ⟨y,hy,hb⟩ := h.bound t L 0 h.pos.le le_rfl (emb U x) (closure_mono hm hx)
  rw [show y = x from emb_injective h hy,mul_zero] at hb
  apply abs_nonpos_iff.mp
  apply le_trans _ hb
  refine abs_le'.mpr ⟨D.eval_mono t (le_abs_self x),?_⟩
  rw [← map_neg]
  exact D.eval_mono t (neg_le_abs x)

end BL.A3.Atoms
