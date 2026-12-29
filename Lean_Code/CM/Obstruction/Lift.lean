import Lean_Code.CM.Obstruction.Labels

/-! A bounded lift that is linear away from the exceptional band. -/

open Filter Topology Set Classical
noncomputable section
namespace BL.CM.Probe.Packet
variable {m : ℕ} {P : Row m →L[ℝ] Row 0} (s : Packet P)

def src (b : Bin.X) (i : ℕ) :=
  if h : ∃ n, i ∈ s.A n then El.val b h.choose else 0

theorem src_of_mem (b : Bin.X) {n i} (hn : i ∈ s.A n) : s.src b i = El.val b n := by
  have he : ∃ j, i ∈ s.A j := ⟨n,hn⟩
  have hl : he.choose = n := by
    by_contra h
    exact Set.disjoint_left.mp (s.hd h) he.choose_spec hn
  rw [src,dif_pos he,hl]

theorem src_bound (b : Bin.X) (i) : |s.src b i| ≤ ‖b‖ := by
  unfold src
  split
  · exact El.le _ _
  · simp

theorem src_bdd (b : Bin.X) : Bounded (s.src b) := ⟨_,norm_nonneg _,s.src_bound b⟩

theorem src_add (b c : Bin.X) : s.src (b+c) = fun i => s.src b i + s.src c i := by
  funext i
  simp only [src]
  split <;> simp

theorem src_smul (b : Bin.X) (c : ℝ) : s.src (c • b) = fun i => c * s.src b i := by
  funext i
  simp only [src]
  split <;> simp

theorem src_e (n : ℕ) : s.src (Bin.e n) = flag (s.A n) := by
  funext i
  by_cases hn : i ∈ s.A n
  · rw [s.src_of_mem _ hn]
    simp [flag,hn]
  unfold src
  split
  next h =>
    have he : h.choose ≠ n := fun he => hn (he ▸ h.choose_spec)
    simp [flag,he,hn]
  next => simp [flag,hn]

theorem tr_src (b : Bin.X) {r : Free} {n} (hn : s.A n ∈ r.val) :
    r.tr (s.src b) = El.val b n :=
  Free.tr_eq ((show ∀ᶠ i in r.filt, i ∈ s.A n from hn).mono (fun _ hi => s.src_of_mem b hi))

theorem tr_zero (b : Bin.X) {r : Free} (h : whole s.A ∉ r.val) :
    r.tr (s.src b) = 0 := by
  apply Free.tr_eq
  filter_upwards [show ∀ᶠ i in r.filt, i ∉ whole s.A from
    Ultrafilter.compl_mem_iff_notMem.mpr h] with i hi
  rw [src,dif_neg (fun he => hi (mem_iUnion.mpr he))]

theorem tr_eq (b : Bin.X) {q : Orbit} (hq : s.ok q) {r : Free} (hr : s.axis q ∉ r.val) :
    (point q).tr (s.src b) = r.tr (s.src b) := by
  have hu := s.axis_out hq
  unfold axis at hr hu
  split at hr
  next h =>
    rw [s.tr_src b h.choose_spec, s.tr_src b (Ultrafilter.compl_notMem_iff.mp hr)]
  next h =>
    rw [dif_neg h] at hu
    rw [s.tr_zero b hu,s.tr_zero b hr]

def common (b : Bin.X) (q : Orbit) (u : Pt) :=
  (if s.axis q ∈ u.2 then 0 else (point q).tr (s.src b)) +
  (if s.axis q ∈ u.1.val ∧ s.pick q u.1 ∈ u.2 then u.1.tr (s.src b) else 0)

theorem common_bound (b : Bin.X) (q : Orbit) (u : Pt) : |s.common b q u| ≤ 2*‖b‖ := by
  unfold common
  rw [two_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  all_goals split
  all_goals first | exact Free.tr_bound _ (norm_nonneg _) (s.src_bound b) | simp

theorem common_trace (b : Bin.X) (q : Orbit) (hq : s.ok q) :
    Trace (point q) (s.src b) (s.common b q) := by
  intro r L ha
  refine ⟨_,r.tends (s.src_bdd b), tendsto_const_nhds.congr' ?_⟩
  rcases ha.1 with h|h
  · subst r
    filter_upwards [s.pick_zero hq ha] with u hu
    simp [common,hu.1,hu.2]
  filter_upwards [h, ha.2 _ (s.axis_out hq),ha.2 _ (s.pick_out hq r)] with u he ha hp
  by_cases hr : s.axis q ∈ r.val
  · simp [common,he,ha,hp,hr,s.pick_cover hr]
  · simp [common,he,ha,hp,hr,s.tr_eq b hq hr]

theorem common_add (b c : Bin.X) (q : Orbit) (u : Pt) :
    s.common (b+c) q u = s.common b q u + s.common c q u := by
  simp only [common,s.src_add,Free.tr_add _ (s.src_bdd b) (s.src_bdd c)]
  split_ifs <;> ring

theorem common_smul (b : Bin.X) (c : ℝ) (q : Orbit) (u : Pt) :
    s.common (c • b) q u = c * s.common b q u := by
  simp only [common,s.src_smul,Free.tr_mul _ _ (s.src_bdd b)]
  split_ifs <;> ring

theorem common_e (n : ℕ) (a : Off) (ha : a ∉ s.G n \ s.R n) (u : Pt) :
    s.common (Bin.e n) (some a) u = bit s.b (s.A n) (some a) u := by
  have h (r : Free) :
      r.tr (s.src (Bin.e n)) = if s.A n ∈ r.val then 1 else 0 := by
    rw [s.src_e]
    exact (flag_tends _ _).limUnder_eq
  simp only [common,h,bit]
  by_cases hn : s.A n ∈ (point (some a)).val
  · rw [s.axis_eq hn]
    by_cases hr : s.A n ∈ u.1.val
    · simp [hn,Ultrafilter.compl_mem_iff_notMem,hr]
    · simp [hn,hr]
  by_cases hr : s.A n ∈ u.1.val
  · have hm : s.axis (some a) ∈ u.1.val := mem_of_superset hr (s.axis_cover hn)
    simp [hr,hn,s.pick_eq hr hn,hm,mark,inside,ha]
  · simp [hr,hn]

def put (b : Bin.X) (q : Orbit) (u : Pt) :=
  if s.ok q then s.common b q u else Extend.extend (point q) (s.src b) u

theorem put_bound (b : Bin.X) (q : Orbit) (u : Pt) : |s.put b q u| ≤ 2*‖b‖ := by
  unfold put
  split
  · exact s.common_bound _ _ _
  · exact (Extend.bound _ (norm_nonneg _) (s.src_bound b) _).trans (by linarith [norm_nonneg b])

theorem put_trace (b : Bin.X) (q : Orbit) : Trace (point q) (s.src b) (s.put b q) := by
  by_cases h : s.ok q
  · exact (s.common_trace b q h).congr (fun _ => rfl) (fun _ => if_pos h)
  · exact (Extend.trace _ (s.src_bdd b)).congr (fun _ => rfl) (fun _ => if_neg h)

def lift (b : Bin.X) : Row m :=
  Row.make m (s.src b) (fun q u => wt m q * s.put b q u)
    (fun q => (s.put_trace b q).scale _) (C := 2*‖b‖) (by positivity)
    (fun i => (s.src_bound b i).trans (by linarith [norm_nonneg b]))
    (by
      intro q u
      rw [abs_mul,abs_of_nonneg (wt_nn _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le _ _)).trans (s.put_bound _ _ _))

@[simp] theorem lift_fst (b : Bin.X) (i : ℕ) : Row.fst (s.lift b) i = s.src b i := rfl
@[simp] theorem lift_aux (b : Bin.X) (q u) :
    Row.aux (s.lift b) q u = wt m q * s.put b q u := rfl

theorem lift_bound (b : Bin.X) : ‖s.lift b‖ ≤ 2*‖b‖ := by
  apply Row.order_bound _ (by positivity)
  · exact fun i => (s.src_bound b i).trans (by linarith [norm_nonneg b])
  · intro q u
    rw [lift_aux,abs_mul,abs_of_nonneg (wt_nn _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le _ _)).trans (s.put_bound _ _ _)

theorem add_mem (b c : Bin.X) : s.lift (b+c) - (s.lift b + s.lift c) ∈ band m (exceptional s.A) := by
  refine mem_band.mpr ⟨fun i => by simp [src_add], fun q hq u => ?_⟩
  simp [put,show s.ok q from hq,s.common_add,mul_add]

theorem smul_mem (b : Bin.X) (c : ℝ) : s.lift (c • b) - c • s.lift b ∈ band m (exceptional s.A) := by
  refine mem_band.mpr ⟨fun i => by simp [src_smul], fun q hq u => ?_⟩
  simp [put,show s.ok q from hq,s.common_smul,mul_left_comm (wt _ _) c]

end BL.CM.Probe.Packet
