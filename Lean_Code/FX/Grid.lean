import Mathlib

/-! # A family of linear hypergraphs with a simultaneous labelling property

The extra coordinate of a row recursively indexes all possible labellings of
the preceding family. A large constant fibre, chosen by Cantor's theorem,
permits us to choose the labelling before the vertex colours.
-/

open Function
noncomputable section
namespace BL.FX

private theorem largeFiber (B W : Type) (f : Set (B × W) → B) :
    ∃ (b : B) (g : W ↪ Set (B × W)), ∀ w, f (g w) = b := by
  classical
  by_contra hn
  have aux (b : B) : Nonempty ({x // f x = b} ↪ W) := by
    rcases Embedding.total {x // f x = b} W with he | hne
    · exact he
    · let e := hne.some
      exact (hn ⟨b, ⟨fun w => (e w).1, fun _ _ h => e.injective (Subtype.ext h)⟩,
        fun w => (e w).2⟩).elim
  let e (b : B) := (aux b).some
  let h (x : Set (B × W)) : B × W := (f x, e (f x) ⟨x, rfl⟩)
  apply cantor_injective h
  intro x y he
  have hx : f x = f y := congrArg Prod.fst he
  have hxy : e (f x) ⟨x, rfl⟩ = e (f x) ⟨y, hx.symm⟩ := by
    calc
      _ = e (f y) ⟨y, rfl⟩ := congrArg Prod.snd he
      _ = _ := by generalize f x = b at *; subst b; rfl
  exact congrArg Subtype.val ((e _).injective hxy)

/-- Distinct rows have at most one common vertex. -/
structure Grid (I : Type) where
  E : Type
  V : Type
  atV : E → I → V
  inj : ∀ a, Injective (atV a)
  unique : ∀ {a b i j i' j'}, i ≠ j → atV a i = atV b i' → atV a j = atV b j' → a = b

namespace Grid
variable {I : Type}

def Rich (G : Grid I) (A B Q : Type) : Prop :=
  ∀ c : G.E → B, ∃ tag : G.E → Q, ∀ p : G.V → A, ∃ (b : B) (d : I → A),
    ∀ q : Q, ∃ e : G.E, c e = b ∧ tag e = q ∧ ∀ i, p (G.atV e i) = d i

def extendGrid (G : Grid I) (U : Type) : Grid (Option I) where
  E := G.E × U
  V := G.E ⊕ U × G.V
  atV a := fun
    | none => Sum.inl a.1
    | some i => Sum.inr (a.2, G.atV a.1 i)
  inj := by
    intro a i j he
    cases i <;> cases j <;> simp_all [G.inj a.1 |>.eq_iff]
  unique := by
    rintro ⟨a,u⟩ ⟨b,v⟩ i j k l hne he hf
    cases i <;> cases j <;> cases k <;> cases l <;> simp_all
    exact G.unique hne he.2 hf

private theorem rich_succ (G : Grid I) (A B Q : Type) [Nonempty Q]
    (h : G.Rich A (B × A) Q) :
    ∃ G' : Grid (Option I), G'.Rich A B Q := by
  let W := G.E → Q
  let U := Set ((G.E → B) × W)
  refine ⟨G.extendGrid U, ?_⟩
  change ∀ c : G.E × U → B, ∃ tag : G.E × U → Q, ∀ p : G.E ⊕ U × G.V → A,
    ∃ (b : B) (d : Option I → A), ∀ q : Q, ∃ e : G.E × U,
      c e = b ∧ tag e = q ∧ ∀ i, p ((G.extendGrid U).atV e i) = d i
  intro c
  obtain ⟨b,slot,hs⟩ := largeFiber (G.E → B) W (fun u e => c (e,u))
  let lab : U → W := Function.extend slot id (fun _ _ => Classical.arbitrary Q)
  refine ⟨fun e => lab e.2 e.1, ?_⟩
  intro p
  obtain ⟨w,hw⟩ := h (fun e => (b e, p (.inl e)))
  obtain ⟨⟨b₀,a₀⟩,d,hd⟩ := hw (fun v => p (.inr (slot w,v)))
  refine ⟨b₀,(Option.elim · a₀ d), ?_⟩
  intro q
  obtain ⟨e,he,hq,hp⟩ := hd q
  refine ⟨(e,slot w), ?_, ?_, ?_⟩
  · exact (congrFun (hs w) e).trans (congrArg Prod.fst he)
  · change lab (slot w) e = q
    rw [show lab (slot w) = w from slot.injective.extend_apply id _ w]
    exact hq
  · intro i
    cases i with
    | none => exact congrArg Prod.snd he
    | some i => exact hp i

/-- The palette and the edge labels can both be arbitrary small types. -/
theorem exists_rich (n : ℕ) (A B Q : Type) [Nonempty Q] :
    ∃ (I : Type) (_ : Fintype I) (G : Grid I), Fintype.card I = n ∧ G.Rich A B Q := by
  induction n generalizing B with
  | zero =>
    let G : Grid Empty := ⟨Set (B × Q), Unit, fun _ => Empty.elim,
      fun _ i => i.elim, fun {_ _ i} => i.elim⟩
    refine ⟨Empty,inferInstance,G, Fintype.card_empty, ?_⟩
    intro c
    obtain ⟨b,g,hg⟩ := largeFiber B Q c
    refine ⟨Function.extend g id (fun _ => Classical.arbitrary Q), fun _ =>
      ⟨b,Empty.elim,fun q => ⟨g q,hg q,g.injective.extend_apply id _ q,fun i => i.elim⟩⟩⟩
  | succ n ih =>
    obtain ⟨I,_,G,hI,h⟩ := ih (B × A)
    obtain ⟨G',h'⟩ := rich_succ G A B Q h
    exact ⟨Option I, inferInstance, G', by rw [Fintype.card_option,hI], h'⟩

end Grid
end BL.FX
