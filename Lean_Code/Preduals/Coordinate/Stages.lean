import Lean_Code.Preduals.Coordinate.Labels

/-!
# Identification of each stage with a finite cube

Integer slots run from zero to m-1 and word slots have length m.
The averaging equations uniquely recover all other evaluations from
these finite rows, preserving the supremum norm and the order.
-/

open Filter Topology Set
open scoped Classical
noncomputable section

namespace BL.A3.Grid

abbrev Slot (m : ℕ) := Fin m ⊕ Word m
abbrev Rows (J : Finset Index) (m : ℕ) := ↥J → Slot m

def decode {m : ℕ} : Slot m → Letter
  | .inl k => .inl k.val
  | .inr w => .inr (extend w)

def encode (m : ℕ) : Letter → Slot m
  | .inl k => if h : k < m then .inl ⟨k,h⟩ else .inr (fun _ => false)
  | .inr b => .inr (initial m b)

theorem code_inverse {m : ℕ} (a : Slot m) : encode m (decode a) = a := by
  rcases a with k | b <;> simp [encode, decode]

def row (J : Finset Index) (m : ℕ) (s : Point) : Rows J m := fun i => encode m (s i)

def point {J : Finset Index} {m : ℕ} (r : Rows J m) : Point :=
  fun i => if h : i ∈ J then decode (r ⟨i,h⟩) else .inl 0

def Boundary (J : Finset Index) (m : ℕ) (s : Point) : Prop :=
  ∀ i ∈ J, ¬late m (s i)

variable {J : Finset Index} {m : ℕ} {f g : Point → ℝ}

theorem point_boundary (r : Rows J m) : Boundary J m (point r) := by
  intro i hi
  rw [point, dif_pos hi]
  rcases r ⟨i,hi⟩ with k | w <;> simp [decode, late]

theorem row_point (r : Rows J m) : row J m (point r) = r := by
  funext i
  simp [row, point, i.property, code_inverse]

theorem Stage.at_boundary (hf : Stage J m f) {s : Point} (hs : Boundary J m s) :
    f s = f (point (row J m s)) := by
  apply hf.agree
  intro i hi
  rw [point, dif_pos hi, row]
  have hn := hs i hi
  rcases he : s i with k | b
  · have hk : k < m := not_le.mp (by simpa [he, late] using hn)
    exact Or.inl (by simp [encode, hk, decode])
  · exact Or.inr ⟨b, extend (initial m b), rfl, rfl, (initial_extend _).symm⟩

/-- All values are determined by the row values, with positive coefficients. -/
theorem Stage.compare (hf : Stage J m f) (hg : Stage J m g)
    (h : ∀ r : Rows J m, f (point r) ≤ g (point r)) : f ≤ g := by
  have aux (L : Finset Index) (s : Point) (hs : ∀ i ∈ J, i ∉ L → ¬late m (s i)) :
      f s ≤ g s := by
    induction L using Finset.induction_on generalizing s with
    | empty =>
      have hb : Boundary J m s := fun i hi => hs i hi (by simp)
      rw [hf.at_boundary hb, hg.at_boundary hb]
      exact h _
    | @insert i L hi ih =>
      by_cases hl : late m (s i)
      · have hk : ∃ k, s i = .inl k ∧ m ≤ k := by
          cases he : s i with
          | inl k => exact ⟨k, rfl, by simpa [he, late] using hl⟩
          | inr b => simp [he, late] at hl
        obtain ⟨k, hk, hmk⟩ := hk
        have hd : Function.update s i (.inl k) = s := by rw [← hk, Function.update_eq_self]
        have h₁ := hf.stable i s k hmk
        have h₂ := hg.stable i s k hmk
        rw [hd] at h₁ h₂
        rw [h₁, h₂]
        refine Finset.expect_le_expect (fun w _ => ih _ ?_)
        intro j hj hj'
        by_cases hji : j = i
        · subst j; simp [late]
        · rw [Function.update_of_ne hji]
          exact hs j hj (by simp [hji, hj'])
      · refine ih _ (fun j hj hj' => ?_)
        by_cases hji : j = i
        · rwa [hji]
        · exact hs j hj (by simp [hji,hj'])
  exact fun s => aux J s (fun _ h₁ h₂ => (h₂ h₁).elim)

theorem Stage.determined (hf : Stage J m f) (hg : Stage J m g)
    (h : ∀ r : Rows J m, f (point r) = g (point r)) : f = g :=
  le_antisymm (hf.compare hg (fun r => (h r).le)) (hg.compare hf (fun r => (h r).ge))

private theorem exists_row_extension (a : Rows J m → ℝ) :
    ∃ f : Point → ℝ, Stage J m f ∧ ∀ r : Rows J m, f (point r) = a r := by
  have aux (L : Finset Index) (hl : L ⊆ J) :
      ∃ f : Point → ℝ, Depends J f ∧ Reads m f ∧
        (∀ i ∈ L, fixAt m i f = f) ∧ ∀ r : Rows J m, f (point r) = a r := by
    induction L using Finset.induction_on with
    | empty =>
      refine ⟨fun s => a (row J m s), ?_, ?_, by simp, fun r => congrArg a (row_point r)⟩
      · intro s t h
        exact congrArg a (funext fun j => congrArg (encode m) (h j j.property))
      · intro s i b c h
        apply congrArg a
        ext j
        by_cases hj : j.val = i
        · simp [row, hj, encode, h]
        · simp [row, Function.update_of_ne hj]
    | @insert i L hi ih =>
      obtain ⟨v,hv,hr,he,hp⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hl)
      have hi' := hl (Finset.mem_insert_self _ _)
      refine ⟨fixAt m i v, fixAt_dep hv hi', fixAt_reads hr i, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hL
        · exact (fixed_iff _).mpr (stable_fixAt _ _ _)
        · rw [fixAt_comm m (show j ≠ i by rintro rfl; exact hi hL), he j hL]
      · intro r
        rw [fixAt, if_neg (point_boundary r i hi'), hp]
  obtain ⟨v,hv,hr,he,hp⟩ := aux J (Finset.Subset.refl _)
  refine ⟨v, ⟨hv,hr,fun i => ?_⟩,hp⟩
  by_cases hi : i ∈ J
  · exact (fixed_iff _).mp (he i hi)
  · exact stable_outside hv hi

private theorem row_norm (hf : Stage J m f) {r : ℝ} (h : ∀ p : Rows J m, |f (point p)| ≤ r) :
    ∀ s, |f s| ≤ r := by
  have hl := (stage_const J m (-r)).compare hf (fun p => (abs_le.mp (h p)).1)
  have hu := hf.compare (stage_const J m r) (fun p => (abs_le.mp (h p)).2)
  exact fun s => abs_le.mpr ⟨hl s, hu s⟩

private theorem extension (a : Rows J m → ℝ) :
    ∃ x : Table, Stage J m (val x) ∧ ∀ r : Rows J m, val x (point r) = a r := by
  obtain ⟨f, hf, he⟩ := exists_row_extension a
  have hb (p : Rows J m) : |f (point p)| ≤ ‖a‖ := by
    rw [he, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  exact ⟨pack f hf _ (row_norm hf hb), hf, he⟩

private def extTable (a : Rows J m → ℝ) := (extension a).choose

private theorem ext_stage (a : Rows J m → ℝ) : Stage J m (val (extTable a)) :=
  (extension a).choose_spec.1

private theorem ext_point (a : Rows J m → ℝ) (p : Rows J m) :
    val (extTable a) (point p) = a p := (extension a).choose_spec.2 p

def stage (J : Finset Index) (m : ℕ) : (Rows J m → ℝ) →ₗᵢ[ℝ] Table where
  toFun := extTable
  map_add' a b := by
    have h := (ext_stage (a+b)).determined ((ext_stage a).add (ext_stage b))
      (by intro r; simp [ext_point])
    exact val_inj (congrFun h)
  map_smul' c a := by
    have h := (ext_stage (c • a)).determined ((ext_stage a).smul c)
      (by intro r; simp [ext_point])
    exact val_inj (congrFun h)
  norm_map' a := by
    have hb (p : Rows J m) : |val (extTable a) (point p)| ≤ ‖a‖ := by
      rw [ext_point, ← Real.norm_eq_abs]
      exact norm_le_pi_norm _ _
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg a)).mpr
        (fun s => (Real.norm_eq_abs _).trans_le (row_norm (ext_stage a) hb s))
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => ?_)
      rw [Real.norm_eq_abs, ← ext_point a i]
      exact val_abs_le _ _

theorem stage_le_iff (a b : Rows J m → ℝ) : stage J m a ≤ stage J m b ↔ a ≤ b := by
  constructor
  · intro h p
    have he := le_iff.mp h (point p)
    simpa only [show stage J m a = extTable a from rfl, show stage J m b = extTable b from rfl,
      ext_point] using he
  · intro h
    exact le_iff.mpr ((ext_stage a).compare (ext_stage b)
      (fun p => (ext_point a p).trans_le ((h p).trans_eq (ext_point b p).symm)))

theorem stage_one (J : Finset Index) (m : ℕ) : stage J m 1 = one :=
  val_inj (congrFun ((ext_stage (J := J) (m := m) 1).determined (stage_const _ _ 1)
    (fun p => ext_point _ p)))

theorem stage_range (J : Finset Index) (m : ℕ) (x : Table) :
    x ∈ LinearMap.range (stage J m).toLinearMap ↔ Stage J m (val x) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ext_stage a
  · intro h
    let a := fun p : Rows J m => val x (point p)
    exact ⟨a, val_inj (congrFun ((ext_stage a).determined h (ext_point a)))⟩

theorem table_has_stage (x : Table) :
    ∃ J m, x ∈ LinearMap.range (stage J m).toLinearMap := by
  obtain ⟨J,m,h⟩ := x.property
  exact ⟨J,m,(stage_range _ _ _).mpr h⟩

theorem stage_mono {J K : Finset Index} {m n : ℕ} (h : J ⊆ K) (hn : m ≤ n) :
    LinearMap.range (stage J m).toLinearMap ≤ LinearMap.range (stage K n).toLinearMap := by
  intro x hx
  rw [stage_range] at hx ⊢
  exact hx.mono h hn

/-- Bounded compatible evaluations on finite grids give a unique element
of the dual of the table space, hence also of the dual of its completion. -/
theorem compatible (f : ∀ (J : Finset Index) (m : ℕ), (Rows J m → ℝ) →L[ℝ] ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ J m, ‖f J m‖ ≤ M)
    (hc : ∀ J m K n, J ⊆ K → m ≤ n → ∀ a b,
      stage J m a = stage K n b → f J m a = f K n b) :
    ∃! x : E, ‖x‖ ≤ M ∧ ∀ J m a, x (stage J m a) = f J m a := by
  have he (J m K n) (a : Rows J m → ℝ) (b : Rows K n → ℝ)
      (h : stage J m a = stage K n b) : f J m a = f K n b := by
    obtain ⟨z,hz⟩ := stage_mono (K := J ∪ K) (n := max m n)
      (J := J) (m := m) Finset.subset_union_left (le_max_left m n)
      (show stage J m a ∈ LinearMap.range (stage J m).toLinearMap from ⟨a,rfl⟩)
    exact (hc J m _ _ Finset.subset_union_left (le_max_left _ _) a z hz.symm).trans
      (hc K n _ _ Finset.subset_union_right (le_max_right _ _) b z (hz.trans h).symm).symm
  have hx (x : Table) : ∃ (J : Finset Index) (m : ℕ) (a : Rows J m → ℝ), stage J m a = x := by
    obtain ⟨J,m,a,ha⟩ := table_has_stage x
    exact ⟨J,m,a,ha⟩
  choose L k z hz using (fun x => hx x)
  let g (x : Table) := f (L x) (k x) (z x)
  have hg (J m a) : g (stage J m a) = f J m a := he _ _ _ _ _ _ (hz _)
  let G : Table →ₗ[ℝ] ℝ := {
    toFun := g
    map_add' := by
      intro x y
      obtain ⟨J,m,h₁,h₂,_⟩ := common x y 0
      obtain ⟨a,ha⟩ := (stage_range J m x).mpr h₁
      obtain ⟨b,hb⟩ := (stage_range J m y).mpr h₂
      change stage J m a = x at ha
      change stage J m b = y at hb
      rw [← ha, ← hb, ← map_add, hg, hg, hg, map_add]
    map_smul' := by
      intro c x
      obtain ⟨J,m,a,rfl⟩ := hx x
      rw [← map_smul, hg, hg, map_smul, RingHom.id_apply] }
  have hb' (x : Table) : ‖G x‖ ≤ M * ‖x‖ := by
    obtain ⟨J,m,a,rfl⟩ := hx x
    change ‖g _‖ ≤ _
    rw [hg, (stage J m).norm_map]
    exact (f J m).le_of_opNorm_le (hb J m) a
  refine ⟨G.mkContinuous M hb', ⟨ContinuousLinearMap.opNorm_le_bound _ hM hb', hg⟩, ?_⟩
  intro y hy
  ext x
  obtain ⟨J,m,a,rfl⟩ := hx x
  exact (hy.2 _ _ _).trans (hg J m a).symm

end BL.A3.Grid
