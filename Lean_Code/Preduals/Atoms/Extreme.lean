import Lean_Code.Preduals.Atoms.Ball

/-!
# Extreme points by a two-summand split

For each fixed predual vector y, every image of a positive element of
the unit ball is a convex combination of two functionals which preserve
modulus at y. The set of such combinations remains compact after enlarging
the endpoints to the compact closure. Hence its extreme points preserve
modulus at every y.
-/

open Set
open scoped BL
noncomputable section

namespace BL.A3.Atoms

variable {D : Coordinate} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y]
    {U : D.E →L[ℝ] StrongDual ℝ Y} {L : ℝ} (h : Selected D U L)

def resolves (U : D.E →L[ℝ] StrongDual ℝ Y) (y : Y) : Set (WeakDual ℝ Y) :=
  compactBall U ∩ {z | z |y| = |z y|}

omit [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] in
private theorem normalized {x : D.E} (hx : 0 ≤ x) {a : ℝ} (ha : ‖x‖ ≤ a) (y : Y)
    (hy : U x |y| = |U x y|) :
    ∃ z ∈ resolves U y, a • z = emb U x := by
  rcases (norm_nonneg x).trans ha |>.eq_or_lt with h0 | hp
  · have he := norm_le_zero_iff.mp (ha.trans_eq h0.symm)
    refine ⟨0,⟨zero_mem _,?_⟩,by simp [he]⟩
    change (0 : ℝ) = |(0 : ℝ)|
    simp
  have hn : ‖a⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp,mul_one]
    exact ha
  refine ⟨emb U (a⁻¹ • x),⟨image_mem _ (smul_nonneg (inv_nonneg.mpr hp.le) hx) hn,?_⟩,?_⟩
  · change U (a⁻¹ • x) |y| = |U (a⁻¹ • x) y|
    rw [map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,hy,abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hp.le)]
  · rw [map_smul,smul_inv_smul₀ hp.ne']

include h in
private theorem split_image (y : Y) {x : D.E} (hx : x ∈ positiveBall D) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ resolves U y, ∃ v ∈ resolves U y,
      t • u + (1 - t) • v = emb U x := by
  have hu := h.nonneg.mpr hx.1
  obtain ⟨f,g,he,hf,hg,hfy,hgy⟩ := F1.split_at (U x) (dual_mono_iff.mpr hu) y
  have hf' : 0 ≤ (f : StrongDual ℝ Y) := dual_mono_iff.mp hf
  have hg' : 0 ≤ (g : StrongDual ℝ Y) := dual_mono_iff.mp hg
  have hpart (u : StrongDual ℝ Y) (hpos : 0 ≤ u) (hle : u ≤ U x) :
      ∃ z, U z = u ∧ 0 ≤ z := by
    have hab : |u| ≤ |U x| := by rw [abs_of_nonneg hpos,abs_of_nonneg hu]; exact hle
    obtain ⟨z,hz⟩ := h.ideal (show U x ∈ U.range from ⟨x,rfl⟩) hab
    exact ⟨z,hz,h.nonneg.mp (hz.symm ▸ hpos)⟩
  obtain ⟨a,ha,ha'⟩ := hpart f hf' ((le_add_of_nonneg_right hg').trans_eq he)
  obtain ⟨b,hb,hb'⟩ := hpart g hg' ((le_add_of_nonneg_left hf').trans_eq he)
  have heq : a + b = x := h.injective (by rw [map_add,ha,hb,he])
  have hn : ‖a‖ + ‖b‖ ≤ 1 := by rw [← D.norm_add a b ha' hb',heq]; exact hx.2
  obtain ⟨u,hu',huu⟩ := normalized (U := U) ha' le_rfl y (by rwa [ha])
  obtain ⟨v,hv',hvv⟩ := normalized (U := U) hb' (show ‖b‖ ≤ 1 - ‖a‖ by linarith) y (by rwa [hb])
  refine ⟨‖a‖,⟨norm_nonneg _,(le_add_of_nonneg_right (norm_nonneg b)).trans hn⟩,
    u,hu',v,hv',?_⟩
  rw [huu,hvv,← map_add,heq]

/-- Atoms, including zero, in the compact closure. -/
def atomic (U : D.E →L[ℝ] StrongDual ℝ Y) : Set (WeakDual ℝ Y) :=
  compactBall U ∩ {z | z.toStrongDual = 0 ∨ IsLatticeAtom z.toStrongDual}

theorem compact_atomic (U : D.E →L[ℝ] StrongDual ℝ Y) : IsCompact (atomic U) :=
  (compact U).inter_right BL.weakStar_closed_atoms

theorem zero_atomic (U : D.E →L[ℝ] StrongDual ℝ Y) : (0 : WeakDual ℝ Y) ∈ atomic U :=
  ⟨zero_mem U,Or.inl rfl⟩

include h in
theorem extreme_atomic :
    (compactBall U).extremePoints ℝ ⊆ atomic U := by
  intro z hz
  refine ⟨hz.1,(dual_zero_or_atom_iff _).mpr ?_⟩
  intro y
  let R := resolves U y
  have hc : IsCompact R := (compact U).inter_right
    (isClosed_eq (WeakDual.eval_continuous |y|) (WeakDual.eval_continuous y).abs)
  let mix (p : ℝ × WeakDual ℝ Y × WeakDual ℝ Y) :=
    p.1 • p.2.1 + (1 - p.1) • p.2.2
  have hmix : Continuous mix := by unfold mix; fun_prop
  have hs : IsCompact (mix '' (Icc (0 : ℝ) 1 ×ˢ (R ×ˢ R))) :=
    (isCompact_Icc.prod (hc.prod hc)).image hmix
  have hsub : emb U '' positiveBall D ⊆ mix '' (Icc (0 : ℝ) 1 ×ˢ (R ×ˢ R)) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht,u,hu,v,hv,he⟩ := split_image h y hx
    exact ⟨(t,u,v),⟨ht,hu,hv⟩,he⟩
  obtain ⟨⟨t,u,v⟩,⟨ht,hu,hv⟩,he⟩ := closure_minimal hsub hs.isClosed hz.1
  have hz' : z ∈ segment ℝ u v := ⟨t,1-t,ht.1,sub_nonneg.mpr ht.2,by ring,he⟩
  rcases (mem_extremePoints_iff_forall_segment.mp hz).2 u hu.1 v hv.1 hz' with hzu | hzv
  · rw [← hzu]
    exact hu.2
  · rw [← hzv]
    exact hv.2

include h in
theorem atomic_hull :
    emb U D.state ∈ closure (convexHull ℝ (atomic U)) := by
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ Y) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ Y)))
  apply closure_mono (convexHull_mono (extreme_atomic h))
  rw [closure_convexHull_extremePoints (compact U) (convex U)]
  exact image_mem U D.state_pos D.state_norm.le

end BL.A3.Atoms
