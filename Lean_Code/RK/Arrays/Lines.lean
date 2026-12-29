import Lean_Code.RK.Defs

/-!
# An averaging selection on a finite row

Partition a fourth power of a finite field into affine lines. Every
slope admits a line of at least the mean score. Lines of different
slopes can share at most one point, regardless of the two score tables.
-/

open Finset
open scoped Classical
noncomputable section

namespace BL.RK

structure Selector {α : Type} [DecidableEq α] (s : Finset α) (a : ℕ) where
  pick : (Fin a → Bool) → (α → ℝ) → Finset α
  subset : ∀ b f, pick b f ⊆ s
  card : ∀ b f, (pick b f).card = 2 ^ a
  average : ∀ b f, (∑ i ∈ s, f i) / s.card ≤ (∑ i ∈ pick b f, f i) / (pick b f).card
  inter : ∀ {b d}, b ≠ d → ∀ f g, (pick b f ∩ pick d g).card ≤ 1

namespace Lines
variable {F α : Type} [DecidableEq α] [Field F] [Fintype F] {s : Finset α}

def lineEquiv (m : F) : ((F × F × F) × F) ≃ (F × F × F × F) where
  toFun p := (p.2, m*p.2+p.1.1,p.1.2)
  invFun q := ((q.2.1-m*q.1,q.2.2),q.1)
  left_inv p := by simp
  right_inv q := by simp

variable (e : (F × F × F × F) ≃ ↥s)

def point (m : F) (z : F × F × F) (x : F) : α := (e (lineEquiv m (z,x))).val

omit [Fintype F] [DecidableEq α] in
theorem point_inj (m : F) (z : F × F × F) : Function.Injective (point e m z) :=
  fun _ _ he => congrArg Prod.snd ((lineEquiv m).injective
    (e.injective (Subtype.ext he)))

def line (m : F) (z : F × F × F) : Finset α := univ.image (point e m z)

theorem line_card (m : F) (z : F × F × F) : (line e m z).card = Fintype.card F :=
  (card_image_of_injective _ (point_inj e m z)).trans card_univ

theorem line_sub (m : F) (z : F × F × F) : line e m z ⊆ s := by
  intro i hi
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  exact (e _).property


theorem line_inter {m n : F} (h : m ≠ n) (z w : F × F × F) :
    (line e m z ∩ line e n w).card ≤ 1 := by
  have he {x y : F} (hxy : point e m z x = point e n w y) :
      (m-n)*x = w.1-z.1 := by
    have hh := e.injective (Subtype.ext hxy)
    have h1 : x = y := congrArg Prod.fst hh
    subst y
    have h2 : m*x+z.1 = n*x+w.1 := congrArg (fun p => p.2.1) hh
    linear_combination h2
  rw [card_le_one]
  intro a ha b hb
  simp only [line,mem_inter,mem_image] at ha hb
  obtain ⟨⟨x,_,rfl⟩,⟨y,_,hy⟩⟩ := ha
  obtain ⟨⟨x',_,rfl⟩,⟨y',_,hy'⟩⟩ := hb
  exact congrArg (point e m z)
    (mul_left_cancel₀ (sub_ne_zero.mpr h) ((he hy.symm).trans (he hy'.symm).symm))

theorem total (m : F) (f : α → ℝ) :
    ∑ z, ∑ i ∈ line e m z, f i = ∑ i ∈ s, f i := by
  let g (i : ↥s) := f i.val
  have hh := ((lineEquiv m).trans e).sum_comp g
  rw [Fintype.sum_prod_type] at hh
  refine Eq.trans ?_ (hh.trans (sum_attach s f))
  exact sum_congr rfl fun z _ => sum_image (point_inj e m z).injOn


def best (m : F) (f : α → ℝ) :=
  (exists_max_image univ (fun z => ∑ i ∈ line e m z, f i) univ_nonempty).choose

theorem best_average (m : F) (f : α → ℝ) :
    (∑ i ∈ s, f i) / s.card ≤
      (∑ i ∈ line e m (best e m f), f i) / (line e m (best e m f)).card := by
  let t := line e m (best e m f)
  have he : (∑ i ∈ s, f i) ≤ (Fintype.card (F × F × F) : ℝ) * (∑ i ∈ t, f i) := by
    rw [← total e m f, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum (exists_max_image univ
      (fun z => ∑ i ∈ line e m z, f i) univ_nonempty).choose_spec.2
  have hs : s.card = Fintype.card (F × F × F) * Fintype.card F := by
    rw [← Fintype.card_prod, Fintype.card_congr ((lineEquiv m).trans e), Fintype.card_coe]
  rw [hs, Nat.cast_mul, line_card,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (Fintype.card F))).trans_eq
    (by unfold t; ring)

end Lines

def selector {α : Type} [DecidableEq α] (s : Finset α) (a : ℕ) (ha : a ≠ 0)
    (hs : s.card = (2^a)^4) : Selector s a := by
  let F := GaloisField 2 a
  letI : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 2^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a ha
  let e : (F × F × F × F) ≃ ↥s := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, hc, Fintype.card_coe, hs]
    ring)
  let d : (Fin a → Bool) ≃ F := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,hc])
  exact {
    pick := fun b f => Lines.line e (d b) (Lines.best e (d b) f)
    subset := fun _ _ => Lines.line_sub ..
    card := fun _ _ => (Lines.line_card ..).trans hc
    average := fun _ _ => Lines.best_average ..
    inter := fun h _ _ => Lines.line_inter _ (d.injective.ne h) _ _ }

end BL.RK
