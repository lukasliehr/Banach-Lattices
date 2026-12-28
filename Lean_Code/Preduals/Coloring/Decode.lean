import Lean_Code.Preduals.Coloring.Patterns

/-! # Decoding a distinguished vertex from a walk -/

open Set
noncomputable section
namespace BL.A3.Walks

variable {K U : Type} [LinearOrder U] (H : K → U)

/-- A right-hand vertex is low when some left-hand height dominates it. -/
private def Low (l : List K) (z : K) := ∃ x ∈ l, H z ≤ H x

/-- The selected height is the smallest left height above every low
right height. -/
private def Level (l r : List K) (a : U) : Prop :=
  Hit H l a ∧ (∀ y ∈ r, Low H l y → H y < a) ∧
  ∀ x ∈ l, H x < a → ∃ y ∈ r, Low H l y ∧ H x ≤ H y

private theorem Level.le {H : K → U} {l r : List K} {a b : U}
    (ha : Level H l r a) (hb : Level H l r b) : a ≤ b := by
  by_contra! h
  obtain ⟨x,hx,he⟩ := hb.1
  obtain ⟨y,hy,hl,hxy⟩ := ha.2.2 x hx (he.trans_lt h)
  exact (hb.2.1 _ hy hl).not_ge (he.symm.le.trans hxy)

private def countLow (l : List K) : List K → ℕ := by
  classical
  exact List.foldr (fun z k => if Low H l z then k+1 else 0) 0

private theorem countLow_eq (l s : List K) (z : K) (t : List K)
    (hs : ∀ x ∈ s, Low H l x) (hz : ¬ Low H l z) :
    countLow H l (s ++ z :: t) = s.length := by
  classical
  unfold countLow
  induction s with
  | nil => simp [hz]
  | cons a s ih =>
    rw [List.cons_append,List.foldr_cons,if_pos (hs a (by simp)),
      ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)),List.length_cons]

variable [Nonempty K] [Nonempty U]

private def read (code : U → ℕ) (l r : List K) : K := by
  classical
  let a := if h : ∃ a, Level H l r a then h.choose else Classical.arbitrary U
  exact (r.drop (countLow H l r - code a)).headD (Classical.arbitrary K)

def decode (code : U → ℕ) (w : List K) : K :=
  read H code (w.take (w.length / 2)) (w.drop (w.length / 2))

private theorem read_eq (code : U → ℕ) {l r : List K} {a : U}
    (ha : Level H l r a) (n : ℕ) (hn : countLow H l r = n + code a) :
    read H code l r = (r.drop n).headD (Classical.arbitrary K) := by
  classical
  have he : ∃ a, Level H l r a := ⟨a,ha⟩
  have hh : he.choose = a := le_antisymm (he.choose_spec.le ha) (ha.le he.choose_spec)
  unfold read
  simp only [dif_pos he, hh, hn, Nat.add_sub_cancel]

/-- The two middle lists are the parts of the long walk on either
side of the midpoint. The three high groups occur in u, q and p. -/
private theorem decoded_halves (code : U → ℕ)
    (v u m m' q p w : List K) (a b c d : U) (P : Shape U)
    (hL : Hit H u b)
    (hs : ∀ x ∈ u, H x < b → H x ≤ a)
    (hp : Mark H p P d) (hp' : P.1 ≤ a)
    (hQ : Hit H q c)
    (hv : ∀ x ∈ v, H x ≤ a) (hm : ∀ x ∈ m, H x ≤ a)
    (hm' : ∀ x ∈ m', H x ≤ a) (hw : ∀ x ∈ w, H x ≤ a)
    (hac : a < c) (hqb : ∀ x ∈ q, H x < b) (hud : ∀ x ∈ u, H x < d)
    (hj : code b = q.length + P.2.2) (z : K) (hz : ∃ t, q = z :: t) :
    read H code (v ++ u ++ m) (m' ++ q ++ p ++ w) = z := by
  let l := v ++ u ++ m
  let r := m' ++ q ++ p ++ w
  obtain ⟨x,hx,hxb⟩ := hL
  obtain ⟨y,hy,hyc⟩ := hQ
  have hcb : c < b := hyc.symm.trans_lt (hqb y hy)
  have hbd : b < d := hxb.symm.trans_lt (hud x hx)
  have hab := hac.trans hcb
  have hxl : x ∈ l := by simp [l,hx]
  have hyr : y ∈ r := by simp [r,hy]
  have under (k : K) (hk : k ∈ l) : H k < d := by
    simp only [l,List.mem_append] at hk
    rcases hk with (h|h)|h
    · exact (hv _ h).trans_lt (hab.trans hbd)
    · exact hud _ h
    · exact (hm _ h).trans_lt (hab.trans hbd)
  have low (k : K) (h : H k < b) : Low H l k := ⟨x,hxl,h.le.trans_eq hxb.symm⟩
  have level : Level H l r b := by
    refine ⟨⟨x,hxl,hxb⟩, ?_, ?_⟩
    · rintro k hk ⟨i,hi,hki⟩
      simp only [r,List.mem_append] at hk
      rcases hk with ((h|h)|h)|h
      · exact (hm' _ h).trans_lt hab
      · exact hqb _ h
      · exact ((hp.2.2.1 _ h (hki.trans_lt (under _ hi))).trans hp').trans_lt hab
      · exact (hw _ h).trans_lt hab
    · intro k hk hkb
      refine ⟨y,hyr,low y (hqb _ hy),?_⟩
      have hka : H k ≤ a := by
        simp only [l,List.mem_append] at hk
        rcases hk with (h|h)|h
        · exact hv _ h
        · exact hs _ h hkb
        · exact hm _ h
      exact hka.trans (hac.le.trans_eq hyc.symm)
  obtain ⟨s,k,t,he,hlen,hsmall,hbig⟩ := hp.2.2.2
  have hfirst : countLow H l r = m'.length + code b := by
    have hg : ¬Low H l k := by
      rintro ⟨j,hj',hkj⟩
      exact (under _ hj').not_ge (hbig.trans hkj)
    have ht (i : K) (hi : i ∈ m' ++ q ++ s) : Low H l i := by
      simp only [List.mem_append] at hi
      apply low
      rcases hi with (h|h)|h
      · exact (hm' _ h).trans_lt hab
      · exact hqb _ h
      · exact ((hsmall _ h).trans hp').trans_lt hab
    have er : r = (m' ++ q ++ s) ++ k :: (t ++ w) := by
      simp [r,he,List.append_assoc]
    rw [er,countLow_eq _ _ _ _ _ ht hg,List.length_append,List.length_append,hlen,hj,add_assoc]
  change read H code l r = _
  rw [read_eq _ _ level _ hfirst]
  obtain ⟨qs,hqs⟩ := hz
  have er : r = m' ++ z :: (qs ++ p ++ w) := by simp [r,hqs,List.append_assoc]
  rw [er,List.drop_left]
  rfl

theorem decoded (code : U → ℕ) (v u m q p w : List K) (a b c d : U) (P : Shape U)
    (hlen : v.length + u.length + q.length + p.length + w.length + 2 < m.length)
    (hL : Hit H u b) (hs : ∀ x ∈ u, H x < b → H x ≤ a)
    (hp : Mark H p P d) (hp' : P.1 ≤ a)
    (hQ : Hit H q c)
    (hv : ∀ x ∈ v, H x ≤ a) (hm : ∀ x ∈ m, H x ≤ a)
    (hw : ∀ x ∈ w, H x ≤ a)
    (hac : a < c) (hqb : ∀ x ∈ q, H x < b) (hud : ∀ x ∈ u, H x < d)
    (hj : code b = q.length + P.2.2) (z : K) (hz : ∃ t, q = z :: t) :
    decode H code (v ++ u ++ m ++ q ++ p ++ w) = z := by
  let W := v ++ u ++ m ++ q ++ p ++ w
  let n := W.length / 2 - (v.length + u.length)
  let l := v ++ u ++ m.take n
  let r := m.drop n ++ q ++ p ++ w
  have he : W = l ++ r := by
    unfold W l r
    simp only [List.append_assoc]
    rw [← List.append_assoc (m.take n), List.take_append_drop]
  have hl : l.length = W.length / 2 := by
    simp only [l,n,W,List.length_append,List.length_take]
    omega
  have hlen' : l.length = (l++r).length / 2 := by rwa [← he]
  change decode H code W = _
  rw [he,decode,List.take_left' hlen',List.drop_left' hlen']
  exact decoded_halves H code v u _ _ q p w a b c d P hL hs hp hp' hQ hv
    (fun x hx => hm x (List.take_subset _ _ hx))
    (fun x hx => hm x (List.drop_subset _ _ hx)) hw hac hqb hud hj z hz

end BL.A3.Walks
