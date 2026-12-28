import Lean_Code.Preduals.Coordinate.Tables

/-!
# The ordered dual of the union of tables

A positive additive map on the cone extends by differences. The restricted
supremum construction serves both for the lattice operations and for
detecting atoms using a single test.
-/

open Filter Topology Set
noncomputable section

namespace BL.A3.Grid

abbrev E := StrongDual ℝ Table

theorem norm_shift (x : Table) : 0 ≤ x + ‖x‖ • one := by
  rw [← neg_le_iff_add_nonneg, ← neg_smul]
  exact neg_norm_le _

theorem norm_scale (x : Table) : 0 ≤ ‖x‖ • one :=
  smul_nonneg (norm_nonneg _) one_nonneg

theorem dual_ext {f g : E} (h : ∀ x, 0 ≤ x → f x = g x) : f = g := by
  ext x
  have he := h _ (norm_shift x)
  rw [map_add, map_add, h _ (norm_scale x)] at he
  exact add_right_cancel he

scoped instance dualOrder : PartialOrder E where
  le f g := ∀ x, 0 ≤ x → f x ≤ g x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h h' x hx := (h x hx).trans (h' x hx)
  le_antisymm _ _ h h' := dual_ext (fun x hx => le_antisymm (h x hx) (h' x hx))

theorem dual_le {f g : E} : f ≤ g ↔ ∀ x, 0 ≤ x → f x ≤ g x := Iff.rfl
theorem dual_pos {f : E} : 0 ≤ f ↔ ∀ x, 0 ≤ x → 0 ≤ f x := Iff.rfl

theorem positive_mono {f : E} (hf : 0 ≤ f) : Monotone f := by
  intro x y he
  rw [← sub_nonneg, ← map_sub]
  exact dual_pos.mp hf _ (sub_nonneg.mpr he)

scoped instance dualOrdered : IsOrderedAddMonoid E where
  add_le_add_left _ _ h _ := dual_le.mpr (fun x hx => add_le_add_left (dual_le.mp h x hx) _)

scoped instance dualPositive : PosSMulMono ℝ E where
  smul_le_smul_of_nonneg_left := by
    intro c hc f g h
    exact dual_le.mpr (fun x hx => mul_le_mul_of_nonneg_left (dual_le.mp h x hx) hc)

private theorem cone_lift (p : Table → ℝ) (hp : ∀ x, 0 ≤ x → 0 ≤ p x)
    (ha : ∀ x y, 0 ≤ x → 0 ≤ y → p (x+y) = p x + p y)
    (C : ℝ) (hb : ∀ x, 0 ≤ x → p x ≤ C * ‖x‖) :
    ∃ f : E, 0 ≤ f ∧ ∀ x, 0 ≤ x → f x = p x := by
  let g (x : Table) := p (x + ‖x‖ • one) - p (‖x‖ • one)
  have he (x a b : Table) (ha' : 0 ≤ a) (hb' : 0 ≤ b) (h : x = a-b) :
      g x = p a - p b := by
    have hu : x + ‖x‖ • one + b = a + ‖x‖ • one := by rw [h]; abel
    unfold g
    rw [sub_eq_sub_iff_add_eq_add, ← ha _ _ (norm_shift x) hb', hu, ha _ _ ha' (norm_scale x)]
  have he' (x : Table) (hx : 0 ≤ x) : g x = p x := by
    unfold g
    rw [ha _ _ hx (norm_scale _), add_sub_cancel_right]
  let G : Table →+ ℝ := {
    toFun := g
    map_zero' := by simp [g]
    map_add' := by
      intro x y
      rw [he (x+y) _ _ (add_nonneg (norm_shift x) (norm_shift y))
        (add_nonneg (norm_scale x) (norm_scale y)) (by abel),
        ha _ _ (norm_shift _) (norm_shift _), ha _ _ (norm_scale _) (norm_scale _)]
      unfold g
      ring }
  have hm : Monotone G := by
    intro x y h
    rw [← sub_nonneg, ← map_sub]
    exact (hp _ (sub_nonneg.mpr h)).trans_eq (he' _ (sub_nonneg.mpr h)).symm
  have hcont : Continuous G := by
    apply AddMonoidHomClass.continuous_of_bound G C
    intro x
    have hl := hm (neg_norm_le x)
    rw [neg_smul, map_neg] at hl
    have h : |G x| ≤ G (‖x‖ • one) := abs_le.mpr ⟨hl, hm (le_norm x)⟩
    rw [Real.norm_eq_abs]
    refine h.trans ((he' _ (norm_scale _)).trans_le ?_)
    simpa only [norm_smul, Real.norm_of_nonneg (norm_nonneg _), one_norm, mul_one]
      using hb _ (norm_scale x)
  exact ⟨G.toRealLinearMap hcont, dual_pos.mpr (fun x hx => (hp x hx).trans_eq (he' x hx).symm), he'⟩

/-- Order ideals on the positive cone suffice. The admissibility condition
need not impose any topology on the cone. -/
theorem restrict_sup (f : E) (P : Table → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ x y, 0 ≤ x → x ≤ y → P y → P x) :
    ∃ g : E, 0 ≤ g ∧ ∀ x, 0 ≤ x → IsLUB (f '' {y | 0 ≤ y ∧ y ≤ x ∧ P y}) (g x) := by
  let A (x : Table) := f '' {y | 0 ≤ y ∧ y ≤ x ∧ P y}
  let p (x : Table) := sSup (A x)
  have hn {x : Table} (hx : 0 ≤ x) : (A x).Nonempty := ⟨_, 0, ⟨le_rfl, hx, hz⟩, rfl⟩
  have hub (x : Table) : ‖f‖ * ‖x‖ ∈ upperBounds (A x) := by
    rintro _ ⟨y, ⟨hy, hyx, _⟩, rfl⟩
    have hn' : ‖y‖ ≤ ‖x‖ := (norm_iff _ _).mpr
      ⟨(show (-‖x‖) • one ≤ 0 by rw [neg_smul]; exact neg_nonpos.mpr (norm_scale x)).trans hy,
        hyx.trans (le_norm x)⟩
    exact (Real.le_norm_self _).trans (f.le_opNorm_of_le hn')
  have hlub {x : Table} (hx : 0 ≤ x) : IsLUB (A x) (p x) :=
    isLUB_csSup (hn hx) ⟨_, hub x⟩
  have hle {x y : Table} (hy : 0 ≤ y) (hyx : y ≤ x) (hp : P y) : f y ≤ p x :=
    (hlub (hy.trans hyx)).1 ⟨y, ⟨hy, hyx, hp⟩, rfl⟩
  have hpos (x) (hx : 0 ≤ x) : 0 ≤ p x := by simpa using hle le_rfl hx hz
  have hpa (x y) (hx : 0 ≤ x) (hy : 0 ≤ y) : p (x+y) = p x + p y := by
    apply le_antisymm
    · apply (hlub (add_nonneg hx hy)).2
      rintro _ ⟨z, ⟨hz', hxy, hp⟩, rfl⟩
      obtain ⟨w, hw, hwx, hwz, hwy⟩ := split hx hy hz' hxy
      have h₁ := hle hw hwx (hs _ _ hw hwz hp)
      have h₂ := hle (sub_nonneg.mpr hwz) hwy
        (hs _ _ (sub_nonneg.mpr hwz) (sub_le_self z hw) hp)
      rw [map_sub] at h₂
      linarith
    · rw [← le_sub_iff_add_le]
      apply (hlub hx).2
      rintro _ ⟨a, ⟨ha', hax, hpa⟩, rfl⟩
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      apply (hlub hy).2
      rintro _ ⟨b, ⟨hb', hby, hpb⟩, rfl⟩
      rw [le_sub_iff_add_le', ← map_add]
      exact hle (add_nonneg ha' hb') (add_le_add hax hby) (ha _ _ hpa hpb)
  obtain ⟨g, hg, he⟩ := cone_lift p hpos hpa ‖f‖ (fun x hx => (hlub hx).2 (hub x))
  exact ⟨g, hg, fun x hx => by rw [he x hx]; exact hlub hx⟩

private theorem positivePart (f : E) :
    ∃ g : E, 0 ≤ g ∧ ∀ x, 0 ≤ x → IsLUB (f '' Icc 0 x) (g x) := by
  obtain ⟨g, hg, h⟩ := restrict_sup f (fun _ => True) trivial
    (by intros; trivial) (by intros; trivial)
  refine ⟨g, hg, fun x hx => ?_⟩
  simpa only [and_true, Set.Icc] using h x hx

private def join (f g : E) := (positivePart (f-g)).choose + g

theorem join_lub (f g : E) (x : Table) (hx : 0 ≤ x) :
    IsLUB ((fun y => f y + g (x-y)) '' Icc 0 x) (join f g x) := by
  have he := (positivePart (f-g)).choose_spec.2 x hx
  unfold join
  rw [add_apply]
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    have hc := he.1 (mem_image_of_mem _ hy)
    rw [sub_apply] at hc
    simp only [map_sub]
    linarith
  · intro r hr
    rw [← le_sub_iff_add_le]
    apply he.2
    rintro _ ⟨y, hy, rfl⟩
    have hc := hr (mem_image_of_mem _ hy)
    change f y + g (x-y) ≤ r at hc
    rw [map_sub] at hc
    rw [sub_apply]
    linarith

scoped instance dualSup : SemilatticeSup E where
  sup := join
  le_sup_left f g := dual_le.mpr (fun x hx => by
    have h := (join_lub f g x hx).1 (mem_image_of_mem _ (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩))
    simpa using h)
  le_sup_right f g := dual_le.mpr (fun x hx => by
    have h := (join_lub f g x hx).1 (mem_image_of_mem _ (show (0 : Table) ∈ Icc 0 x from ⟨le_rfl, hx⟩))
    simpa using h)
  sup_le f g w hf hg := dual_le.mpr (fun x hx => by
    apply (join_lub f g x hx).2
    rintro _ ⟨y, hy, rfl⟩
    exact (add_le_add (dual_le.mp hf y hy.1) (dual_le.mp hg _ (sub_nonneg.mpr hy.2))).trans_eq
      (by rw [← map_add, add_sub_cancel]))

scoped instance dualLattice : Lattice E where
  inf f g := -((-f) ⊔ (-g))
  inf_le_left _ _ := neg_le.mpr le_sup_left
  inf_le_right _ _ := neg_le.mpr le_sup_right
  le_inf _ _ _ hg hw := le_neg.mpr (sup_le (neg_le_neg hg) (neg_le_neg hw))

theorem abs_lub (f : E) (x : Table) (hx : 0 ≤ x) :
    IsLUB (f '' Icc (-x) x) (|f| x) := by
  have h : IsLUB ((fun y => f y + (-f) (x-y)) '' Icc 0 x) (|f| x) :=
    join_lub f (-f) x hx
  suffices he : f '' Icc (-x) x = (fun y => f y + (-f) (x-y)) '' Icc 0 x by rwa [he]
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    let z := (1/2 : ℝ) • (x+y)
    have hz : z ∈ Icc (0 : Table) x := by
      constructor
      · exact smul_nonneg (by norm_num) (neg_le_iff_add_nonneg'.mp hy.1)
      · refine (smul_le_smul_of_nonneg_left (add_le_add_right hy.2 x)
          (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq ?_
        module
    refine ⟨z, hz, ?_⟩
    dsimp only [z]
    rw [neg_apply, map_sub, map_smul, map_add, smul_eq_mul]
    ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y-(x-y), ?_, ?_⟩
    · constructor
      · exact (neg_le_neg (sub_le_self x hy.1)).trans
          (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left hy.1)
      · exact (sub_le_self _ (sub_nonneg.mpr hy.2)).trans hy.2
    · rw [map_sub, sub_eq_add_neg]
      rfl

theorem norm_abs_one (f : E) : |f| one = ‖f‖ := by
  have h := abs_lub f one one_nonneg
  have he (y : Table) : ‖y‖ ≤ 1 ↔ y ∈ Icc (-one) one := by
    rw [norm_iff, neg_smul, one_smul]
    exact Iff.rfl
  apply le_antisymm
  · apply h.2
    rintro _ ⟨y, hy, rfl⟩
    exact (Real.le_norm_self _).trans (by simpa using f.le_opNorm_of_le ((he y).mpr hy))
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (dual_pos.mp (abs_nonneg f) _ one_nonneg)
    intro y hy
    rw [Real.norm_eq_abs, abs_le']
    exact ⟨h.1 (mem_image_of_mem _ ((he _).mp hy.le)), by
      rw [← map_neg]
      exact h.1 (mem_image_of_mem _ ((he _).mp (by rw [norm_neg, hy])))⟩

scoped instance dualSolid : HasSolidNorm E where
  solid := by
    intro f g h
    rw [← norm_abs_one, ← norm_abs_one g]
    exact dual_le.mp h one one_nonneg

theorem norm_positive {f : E} (hf : 0 ≤ f) : f one = ‖f‖ := by
  simpa only [abs_of_nonneg hf] using norm_abs_one f

abbrev Test := ↥(Icc (0 : Table) one)

theorem test_norm (h : Test) : ‖h.val‖ ≤ 1 := by
  rw [norm_iff, neg_smul, one_smul]
  exact ⟨(neg_nonpos.mpr one_nonneg).trans h.property.1, h.property.2⟩

theorem test_pos (f : E) : 0 ≤ f ↔ ∀ h : Test, 0 ≤ f h.val := by
  refine ⟨fun hf h => dual_pos.mp hf _ h.property.1, fun h => dual_pos.mpr ?_⟩
  intro x hx
  by_cases hz : x = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have hle : ‖x‖⁻¹ • x ≤ one :=
    (smul_le_smul_of_nonneg_left (le_norm x) (inv_nonneg.mpr hp.le)).trans_eq
      (by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul])
  have ht := h ⟨_, smul_nonneg (inv_nonneg.mpr hp.le) hx, hle⟩
  dsimp only at ht
  rw [map_smul, smul_eq_mul] at ht
  exact nonneg_of_mul_nonneg_right ht (inv_pos.mpr hp)

end BL.A3.Grid
