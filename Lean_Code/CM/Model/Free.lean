import Lean_Code.CM.Model.Space

/-! Block sums of free ultrafilters, the forward orbit and scalar limits. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM

abbrev Free := {q : Ultrafilter ℕ // q.toFilter ≤ atTop}

namespace Free
def filt (r : Free) := r.val.toFilter

instance (r : Free) : (filt r).NeBot := (Ultrafilter.neBot r.val)

theorem late {r : Free} {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
    ∀ᶠ n in filt r, p n := hp.filter_mono r.property

theorem large {r : Free} {s : Set ℕ} (h : s ∈ r.val) : s.Infinite := by
  intro hf
  have he := hf.eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at he
  obtain ⟨i,hi,hi'⟩ := Filter.Eventually.exists
    (Filter.Eventually.and (show ∀ᶠ n in filt r, n ∈ s from h) (late he))
  exact hi' hi

theorem of_infinite {s : Set ℕ} (h : s.Infinite) : ∃ r : Free, s ∈ r.val := by
  let f := Nat.nth (fun n => n ∈ s)
  have ht : Tendsto f atTop atTop := (Nat.nth_strictMono (p := fun n => n ∈ s) h).tendsto_atTop
  refine ⟨⟨Ultrafilter.map f (hyperfilter ℕ), ht.mono_left Nat.hyperfilter_le_atTop⟩, ?_⟩
  exact Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall
    (fun n => Nat.nth_mem_of_infinite (p := fun n => n ∈ s) h n))

def tr (r : Free) (f : ℕ → ℝ) := limUnder (filt r) f

theorem tends (r : Free) {f} (hb : Bounded f) : Tendsto f (filt r) (𝓝 (tr r f)) := by
  obtain ⟨C,_,hb⟩ := hb
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (Ultrafilter.map f r.val) (by
      rw [le_principal_iff]
      exact Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun i => abs_le.mp (hb i)))
  have ht : Tendsto f (filt r) (𝓝 a) := ha
  rwa [tr,ht.limUnder_eq]

theorem tr_bound (r : Free) {C : ℝ} (hC : 0 ≤ C) {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ C) :
    |tr r f| ≤ C :=
  le_of_tendsto (tends r ⟨C,hC,hf⟩).abs (Filter.Eventually.of_forall hf)

theorem tr_add (r : Free) {f g} (hf : Bounded f) (hg : Bounded g) :
    tr r (fun i => f i + g i) = tr r f + tr r g :=
  ((tends r hf).add (tends r hg)).limUnder_eq

theorem tr_mul (r : Free) (c : ℝ) {f} (hf : Bounded f) :
    tr r (fun i => c * f i) = c * tr r f :=
  ((tends r hf).const_mul c).limUnder_eq

theorem tr_eq {r : Free} {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ n in filt r, f n = a) : tr r f = a :=
  (show Tendsto f (filt r) (𝓝 a) from tendsto_const_nhds.congr' (h.mono fun _ eq => eq.symm)).limUnder_eq

end Free

def block (i : ℕ) := {n : ℕ | (Nat.unpair n).1 = i}

theorem blocks (n : ℕ) : ∃! i, n ∈ block i :=
  ⟨(Nat.unpair n).1,rfl,fun _ h => Eq.symm h⟩

theorem block_disjoint : Pairwise (fun i j => Disjoint (block i) (block j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj =>
    hij ((Eq.symm hi).trans hj)

def blockPoint (i : ℕ) : Free :=
  ⟨Ultrafilter.map (Nat.pair i) (hyperfilter ℕ),
    (tendsto_atTop_mono (Nat.right_le_pair i) tendsto_id).mono_left Nat.hyperfilter_le_atTop⟩

theorem block_mem (i : ℕ) : block i ∈ (blockPoint i).val :=
  Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun n => by
    change (Nat.unpair (Nat.pair i n)).1 = i
    rw [Nat.unpair_pair])

def base : Free :=
  ⟨Ultrafilter.bind (hyperfilter ℕ) (fun i => (blockPoint i).val),
    by
      intro A h
      change ∀ᶠ i in (hyperfilter ℕ).toFilter, A ∈ (blockPoint i).val
      exact Filter.Eventually.of_forall fun i => (blockPoint i).property h⟩

theorem mem_base {s : Set ℕ} : s ∈ base.val ↔
    {i | s ∈ (blockPoint i).val} ∈ hyperfilter ℕ := Iff.rfl

theorem base_block {s : Set ℕ} (h : s ∈ base.val) (k : ℕ) :
    ∃ i ≥ k, (block i ∩ s).Infinite := by
  obtain ⟨i,hi,hk⟩ := Filter.Eventually.exists
    ((show ∀ᶠ i in (hyperfilter ℕ).toFilter, s ∈ (blockPoint i).val from mem_base.mp h).and
      ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop))
  exact ⟨i,hk,Free.large (r := blockPoint i) (inter_mem (block_mem i) hi)⟩

abbrev Forward := {j : ℕ → ℕ // ∀ n, n ≤ j n}

def push (j : Forward) (q : Free) : Free :=
  ⟨Ultrafilter.map j.val q.val, (tendsto_atTop_mono j.property tendsto_id).mono_left q.property⟩

def Off := {j : Forward // push j base ≠ base}
abbrev Orbit := Option Off

def point : Orbit → Free
  | none => base
  | some a => push a.val base

def offCode : Off ↪ (ℕ → ℕ) :=
  ⟨fun a => a.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

theorem off_ne (a : Off) : (point (some a)).val ≠ base.val :=
  fun h => a.property (Subtype.ext h)

def imageIdx (j : Forward) (q : Orbit) : Orbit :=
  let v : Forward := match q with
    | none => j
    | some a => ⟨j.val ∘ a.val.val, fun i => (a.val.property i).trans (j.property _)⟩
  if h : push v base = base then none else some ⟨v,h⟩

theorem point_imageIdx (j : Forward) (q : Orbit) :
    point (imageIdx j q) = push j (point q) := by
  let v : Forward := match q with
    | none => j
    | some a => ⟨j.val ∘ a.val.val, fun i => (a.val.property i).trans (j.property _)⟩
  have hv : push v base = push j (point q) := by
    cases q with
    | none => rfl
    | some a => exact Subtype.ext (Ultrafilter.map_map _ _ _).symm
  rw [← hv]
  change point (if h : push v base = base then none else some ⟨v,h⟩) = _
  split
  · exact Eq.symm ‹push v base = base›
  · rfl

end BL.CM
