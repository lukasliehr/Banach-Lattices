import Lean_Code.RK.Fatou

/-! # Positive matrices on the ambient spaces

Normality here is a dominated convergence statement at each output vertex.
It includes the directed family of all finite coordinate restrictions.
-/

open Filter Topology Set Finset
noncomputable section
namespace BL.RK

variable {C D : Type}

namespace Y

theorem mask_tendsto {x : Y C} (h : x ∈ raw C) :
    Tendsto (fun s : Finset (Vertex C) => mask s x) atTop (𝓝 x) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨S,hS,e⟩ := (mem_raw_iff x).mp h _ he
  filter_upwards [eventually_ge_atTop hS.toFinset] with s hs
  rw [dist_comm,dist_eq_norm,sub_eq_iff_eq_add'.mpr (mask_add_compl (s : Set (Vertex C)) x).symm]
  exact (cut_mono (show S ⊆ (s : Set (Vertex C)) from fun p hp => hs (hS.mem_toFinset.mpr hp))
    (fun _ _ => le_rfl)).trans_lt e

theorem mask_add (S : Set (Vertex C)) (x y : Y C) :
    mask S (x+y) = mask S x + mask S y := by
  classical
  ext p
  by_cases hp : p ∈ S <;> simp [mask_apply,hp]

theorem mask_smul (S : Set (Vertex C)) (r : ℝ) (x : Y C) :
    mask S (r • x) = r • mask S x := by
  classical
  ext p
  by_cases hp : p ∈ S <;> simp [mask_apply,hp]

def Normal (T : Y C →L[ℝ] Y D) : Prop :=
  ∀ {ι : Type} {l : Filter ι} (f : ι → Y C) (x y : Y C),
    (∀ i, |f i| ≤ y) →
    (∀ p, Tendsto (fun i => f i p) l (𝓝 (x p))) →
    ∀ q, Tendsto (fun i => T (f i) q) l (𝓝 (T x q))

theorem Normal.finite {T : Y C →L[ℝ] Y D} (h : Normal T) (x : Y C) (q : Vertex D) :
    Tendsto (fun s : Finset (Vertex C) => T (mask s x) q) atTop (𝓝 (T x q)) :=
  h _ x |x| (fun _ => mask_abs_le _ _) (pointwise_mask x) q

theorem Normal.series {T : Y C →L[ℝ] Y D} (h : Normal T) (x : Y C) (q : Vertex D) :
    HasSum (fun p => x p * T (atom p) q) (T x q) := by
  change Tendsto (fun s : Finset (Vertex C) => ∑ p ∈ s, x p * T (atom p) q) atTop _
  simpa only [mask_finset,map_sum,map_smul,sum_apply,smul_apply] using h.finite x q

theorem Normal.pos {T : Y C →L[ℝ] Y D} (h : Normal T)
    (ht : ∀ p, 0 ≤ T (atom p)) {x : Y C} (hx : 0 ≤ x) : 0 ≤ T x := by
  rw [nonneg]
  intro q
  exact ge_of_tendsto (h.series x q) (Eventually.of_forall fun s =>
    sum_nonneg fun p _ => mul_nonneg (nonneg.mp hx p) (nonneg.mp (ht p) q))

theorem Normal.sub {S T : Y C →L[ℝ] Y D} (hS : Normal S) (hT : Normal T) :
    Normal (S-T) := by
  intro ι l f x y hb ht q
  exact (hS _ _ _ hb ht q).sub (hT _ _ _ hb ht q)

theorem Normal.deltaComp {T : Y C →L[ℝ] Y D} (hT : Normal T) :
    Normal (T.comp delta.toContinuousLinearMap) := by
  intro ι l f x y hb ht q
  apply hT (fun i => delta (f i)) (delta x) (y + shift y) _ _ q
  · intro i
    have hh := shift_pos (sub_nonneg.mpr (hb i))
    rw [map_sub,sub_nonneg,← shift_abs] at hh
    rw [delta_eq,sub_eq_add_neg]
    exact (abs_add_le ..).trans (add_le_add (hb _) (by rwa [abs_neg]))
  · intro p
    rw [delta_eq,sub_apply]
    simp only [delta_eq,sub_apply]
    exact (ht p).sub (shift_pointwise ht p)

end Y

open Y

structure Mat (C D : Type) where
  op : Y C →L[ℝ] Y D
  pos : ∀ {x}, 0 ≤ x → 0 ≤ op x
  normal : Normal op

namespace Mat

variable (M : Mat C D)

def entry (p : Vertex C) (q : Vertex D) := M.op (atom p) q

theorem nn (p : Vertex C) (q : Vertex D) : 0 ≤ M.entry p q :=
  Y.nonneg.mp (M.pos (atom_nonneg p)) q

theorem entry_le (p : Vertex C) (q : Vertex D) : M.entry p q ≤ ‖M.op‖ := by
  exact (le_abs_self _).trans (((M.op _).apply_le q).trans
    ((M.op.le_opNorm _).trans (by rw [atom_norm,mul_one])))

theorem mono : Monotone M.op := by
  intro x y he
  have hh := M.pos (sub_nonneg.mpr he)
  rwa [map_sub,sub_nonneg] at hh

theorem abs_le (x : Y C) : |M.op x| ≤ M.op |x| := by
  refine abs_le'.mpr ⟨M.mono (le_abs_self _),?_⟩
  simpa using M.mono (neg_le_abs x)

@[ext] theorem ext {M N : Mat C D} (h : ∀ p q, M.entry p q = N.entry p q) : M = N := by
  have he : M.op = N.op := by
    ext x q
    unfold entry at h
    apply HasSum.unique (Y.Normal.series M.normal x q)
    simpa only [h] using Y.Normal.series N.normal x q
  cases M
  cases N
  congr

namespace Col

variable (h : Vertex C → Y D) (K : ℝ)

def Bdd := ∀ (x : Y C) (s : Finset (Vertex C)), ‖∑ p ∈ s, x p • h p‖ ≤ K * ‖x‖

variable (hp : ∀ p, 0 ≤ h p) (hb : Bdd h K)
include hp hb

theorem summable (x : Y C) (q : Vertex D) : Summable (fun p => x p * h p q) := by
  have hs : Summable (fun p => |x p| * h p q) := by
    apply summable_of_sum_le (c := K * ‖|x|‖) (fun p =>
      mul_nonneg (abs_nonneg _) (Y.nonneg.mp (hp p) _))
    intro s
    have hu := (apply_le _ q).trans (hb |x| s)
    simp only [Y.sum_apply,Y.smul_apply,Y.abs_apply] at hu
    exact (le_abs_self _).trans hu
  exact Summable.of_norm_bounded hs fun p => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Y.nonneg.mp (hp p) q)]

theorem norm_bound (x : Y C) :
    Bound (fun q => ∑' p, x p * h p q) (K * ‖x‖) := by
  apply Bound.limit (l := atTop)
    (f := fun s : Finset (Vertex C) => (∑ p ∈ s, x p • h p).val)
  · intro q
    simp only [Y.sum_apply,Y.smul_apply]
    exact (summable h K hp hb x q).hasSum
  · exact Eventually.of_forall fun s => (bounded _).trans (hb x s)

def value (x : Y C) : Y D :=
  Y.mk (fun q => ∑' p, x p * h p q) (norm_bound h K hp hb x)

theorem series (x : Y C) (q : Vertex D) :
    HasSum (fun p => x p * h p q) (value h K hp hb x q) := (summable h K hp hb x q).hasSum

def op : Y C →L[ℝ] Y D := LinearMap.mkContinuous
  { toFun := value h K hp hb
    map_add' := by
      intro x y
      apply Y.ext
      intro q
      rw [Y.add_apply]
      apply HasSum.unique (series h K hp hb (x+y) q)
      simpa only [Y.add_apply,add_mul] using
        (series h K hp hb x q).add (series h K hp hb y q)
    map_smul' := by
      intro r x
      apply Y.ext
      intro q
      change value h K hp hb (r • x) q = r * value h K hp hb x q
      apply HasSum.unique (series h K hp hb _ q)
      simpa only [Y.smul_apply,mul_assoc] using (series h K hp hb x q).mul_left r }
  K (fun x => Y.norm_le (x := value h K hp hb x) (norm_bound h K hp hb x))

theorem op_normal : Normal (op h K hp hb) := by
  intro ι l f x y hle ht q
  exact tendsto_tsum_of_dominated_convergence (summable h K hp hb y q)
    (fun p => (ht p).mul_const (h p q)) (Eventually.of_forall fun j p => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Y.nonneg.mp (hp p) q)]
      exact mul_le_mul_of_nonneg_right (Y.le_def.mp (hle j) p) (Y.nonneg.mp (hp p) q))

theorem op_atom (p : Vertex C) : op h K hp hb (atom p) = h p := by
  classical
  apply Y.ext
  intro q
  change value h K hp hb (atom p) q = h p q
  rw [← (series h K hp hb _ q).tsum_eq]
  simp [ite_mul]

def matrix : Mat C D where
  op := op h K hp hb
  pos := Y.Normal.pos (op_normal h K hp hb) (fun p => by rw [op_atom]; exact hp _)
  normal := op_normal h K hp hb

theorem matrix_atom (p : Vertex C) : (matrix h K hp hb).op (atom p) = h p :=
  op_atom ..

end Col

theorem dominated_cols {h : Vertex C → Y D} (hp : ∀ p, 0 ≤ h p)
    (hh : ∀ p, h p ≤ M.op (atom p)) : Col.Bdd h ‖M.op‖ := by
  intro x s
  have hh' : |∑ p ∈ s, x p • h p| ≤ M.op |x| := by
    refine le_trans (BL.abs_sum_le _ _) ?_
    have h₁ := M.mono (mask_le (s : Set (Vertex C)) (abs_nonneg x))
    rw [mask_finset,map_sum] at h₁
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) h₁
    rw [abs_smul_nn _ (hp p),map_smul,Y.abs_apply]
    exact smul_le_smul_of_nonneg_left (hh p) (abs_nonneg _)
  simpa only [norm_abs_eq_norm] using
    (norm_le_norm_of_abs_le_abs (hh'.trans (le_abs_self _))).trans (M.op.le_opNorm |x|)

open Cardinal in
theorem card [Countable C] [Countable D] : #(Mat C D) ≤ 𝔠 := by
  have he : Function.Injective (fun M : Mat C D => fun p : Vertex C × Vertex D =>
      M.entry p.1 p.2) := by
    intro M N h
    exact Mat.ext fun p q => congrFun h (p,q)
  refine (mk_le_of_injective he).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_real]
  exact (power_le_power_left (by exact continuum_ne_zero)
    (mk_le_aleph0)).trans_eq continuum_power_aleph0

end Mat
end BL.RK
