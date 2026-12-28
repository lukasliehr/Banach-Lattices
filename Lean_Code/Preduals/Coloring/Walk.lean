import Lean_Code.Preduals.Coloring.Fibers

/-! # Finite walks stabilizing at points of large cofinality -/

open Set Cardinal Order
noncomputable section
namespace BL.A3.Walks

variable {K L : Type} [LinearOrder K] [WellFoundedLT K] [Tall K]
  [LinearOrder L] [WellFoundedLT L] [Tall L]

/-- At each step, pick the candidate with least code in an injection
of the current initial segment into L. This avoids a separate ladder
system. Only a small set of earlier codes can disrupt a given choice. -/
private theorem step_exists (hK : #K = succ #L) :
    ∃ p : ∀ b a : K, a < b → Iio b,
      (∀ b a h, a ≤ (p b a h).val) ∧
      ∀ b z (h : z < b), z ∈ Points L K → ∃ t < z,
        ∀ a, t < a → ∀ ha : a < z, p b a (ha.trans h) = p b z h := by
  classical
  have emb (b : K) : Nonempty (Iio b ↪ L) :=
    (Order.lt_succ_iff.mp ((small_prefix b).trans_eq hK) : #(Iio b) ≤ #L)
  let e (b : K) := (emb b).some
  have pick (b a : K) (h : a < b) :
      ∃ x : Iio b, a ≤ x.val ∧ ∀ y : Iio b, a ≤ y.val → e b x ≤ e b y := by
    let s := {i : L | ∃ y : Iio b, a ≤ y.val ∧ e b y = i}
    obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := wellFounded_lt.has_min s ⟨_,⟨a,h⟩,le_rfl,rfl⟩
    exact ⟨x,hx,fun y hy => le_of_not_gt (hm _ ⟨y,hy,rfl⟩)⟩
  let p b a h := (pick b a h).choose
  have lo b a h := (pick b a h).choose_spec.1
  have minp b a h := (pick b a h).choose_spec.2
  refine ⟨p,lo,?_⟩
  intro b z h hz
  let s := {y : Iio b | y.val < z ∧ e b y < e b (p b z h)}
  have hsmall : #s < #L := by
    let g (y : s) : Iio (e b (p b z h)) := ⟨e b y.val,y.property.2⟩
    have hg : Function.Injective g := fun _ _ he =>
      Subtype.ext ((e b).injective (congrArg Subtype.val he))
    exact (mk_le_of_injective hg).trans_lt (small_prefix _)
  let g (y : s) : Iio z := ⟨y.val.val,y.property.1⟩
  obtain ⟨t,ht⟩ := bound_map (hsmall.trans_eq (show cof (Iio z) = #L from hz).symm) g
  refine ⟨t,t.property,?_⟩
  intro a hta ha
  apply (e b).injective
  apply le_antisymm (minp b a (ha.trans h) _ (ha.le.trans (lo b z h)))
  by_contra! hlt
  have hsmall' : (p b a (ha.trans h)).val < z :=
    lt_of_not_ge fun hge => hlt.not_ge (minp b z h _ hge)
  have he := ht ⟨p b a (ha.trans h),hsmall',hlt⟩
  exact he.not_ge (hta.le.trans (lo b a (ha.trans h)))

private def steps (p : ∀ b a : K, a < b → Iio b) (b a : K) : List K :=
  wellFounded_lt.fix (C := fun _ : K => List K)
    (fun x rec => if h : a < x then x :: rec (p x a h) (p x a h).property else []) b

omit [Tall K] in
private theorem steps_lt (p : ∀ b a : K, a < b → Iio b) (b a : K) (h : a < b) :
    steps p b a = b :: steps p (p b a h) a := by
  unfold steps
  rw [WellFounded.fix_eq, dif_pos h]

omit [Tall K] in
private theorem steps_self (p : ∀ b a : K, a < b → Iio b) (a : K) :
    steps p a a = [] := by
  unfold steps
  rw [WellFounded.fix_eq, dif_neg (lt_irrefl _)]

structure Paths (K L : Type) [LinearOrder K] where
  walk : K → K → List K
  head : ∀ b a, a < b → ∃ t, walk b a = b :: t
  cut : K → K → K
  small : ∀ b z, z < b → z ∈ Points L K → cut b z < z
  cat : ∀ b z a, z < b → z ∈ Points L K → cut b z < a → a < z →
    walk b a = walk b z ++ walk z a

theorem paths (hK : #K = succ #L) : Nonempty (Paths K L) := by
  classical
  obtain ⟨p,hlo,hstable⟩ := step_exists hK
  have claim (z : K) (hz : z ∈ Points L K) (b : K) (hb : z ≤ b) :
      ∃ t < z, ∀ a, t < a → a < z → steps p b a = steps p b z ++ steps p z a := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      rcases hb.eq_or_lt with rfl | h
      · obtain ⟨x⟩ := point_nonempty hz
        exact ⟨x,x.property,fun a _ _ => by rw [steps_self,List.nil_append]⟩
      obtain ⟨u,hu,hu'⟩ := hstable b z h hz
      obtain ⟨v,hv,hv'⟩ := ih (p b z h).val (p b z h).property (hlo b z h)
      refine ⟨max u v,max_lt hu hv,?_⟩
      intro a ha haz
      obtain ⟨hua,hva⟩ := max_lt_iff.mp ha
      rw [steps_lt p b a (haz.trans h), hu' a hua haz, steps_lt p b z h,
        hv' a hva haz, List.cons_append]
  have aux (b z : K) : ∃ t, z < b → z ∈ Points L K →
        t < z ∧ ∀ a, t < a → a < z → steps p b a = steps p b z ++ steps p z a := by
    by_cases h : z < b ∧ z ∈ Points L K
    · obtain ⟨t,ht⟩ := claim z h.2 b h.1.le
      exact ⟨t,fun _ _ => ht⟩
    · exact ⟨z,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose cut hc using aux
  exact ⟨⟨steps p,fun b a h => ⟨_,steps_lt _ _ _ h⟩,cut,
    fun b z h hz => (hc b z h hz).1,fun b z a h hz => (hc b z h hz).2 a⟩⟩

theorem Paths.long (W : Paths K L) (hl : #L < #K)
    {A B : Set K} (ha : IsCofinal A) (hb : IsCofinal B) (m : ℕ) :
    ∃ a ∈ A, ∃ b ∈ B, a < b ∧ m < (W.walk b a).length := by
  induction m generalizing A with
  | zero =>
    obtain ⟨a,h⟩ := ha.nonempty
    obtain ⟨b,hb',hab⟩ := higher hb a
    obtain ⟨t,ht⟩ := W.head b a hab
    exact ⟨a,h,b,hb',hab,by rw [ht]; simp⟩
  | succ m ih =>
    obtain ⟨z,⟨hz,hza⟩,b,hb',hzb,hm⟩ :=
      ih (station_cof (station_inter (stationary_points L hl) (acc_club ha)))
    obtain ⟨a,ha',hca,haz⟩ := hza _ (W.small b z hzb hz)
    obtain ⟨t,ht⟩ := W.head z a haz
    refine ⟨a,ha',b,hb',haz.trans hzb,?_⟩
    rw [W.cat b z a hzb hz hca haz, ht, List.length_append, List.length_cons]
    omega

end BL.A3.Walks
