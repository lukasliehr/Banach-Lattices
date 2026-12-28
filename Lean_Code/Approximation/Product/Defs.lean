import Lean_Code.Approximation.Walsh

/-!
# The product probability space and the rectangles

At level n a label is read on coordinate n. The sign is evaluated
on the following coordinate. A prefix at n includes coordinate n.
-/

open MeasureTheory
noncomputable section

namespace BL.A1

abbrev Ω := ∀ n : ℕ, G n
abbrev Prefix (n : ℕ) := ∀ i : Fin (n + 1), G i.val
abbrev Rect (n : ℕ) := Label n × H n
abbrev RectIndex := Σ n, Rect n

def law (n : ℕ) : Measure (G n) := ProbabilityTheory.uniformOn Set.univ

instance law_probability (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

def μ : Measure Ω := Measure.infinitePi law

instance product_probability : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

def pref (n : ℕ) (x : Ω) : Prefix n := fun i => x i.val

def cell (n : ℕ) (p : Prefix n) : Set Ω := {x | pref n x = p}

def parent {n : ℕ} (p : Prefix (n+1)) : Prefix n := fun i => p i.castSucc
def last {n : ℕ} (p : Prefix n) : G n := p (Fin.last n)

/-- Append one coordinate to a prefix. -/
def appendEquiv (n : ℕ) : Prefix n × G (n+1) ≃ Prefix (n+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun i : Fin (n+2) => G i.val))

def append {n : ℕ} (p : Prefix n) (y : G (n+1)) : Prefix (n+1) :=
  appendEquiv n (p, y)

@[simp] theorem parent_pref (n : ℕ) (x : Ω) : parent (pref (n+1) x) = pref n x := rfl
@[simp] theorem last_pref (n : ℕ) (x : Ω) : last (pref n x) = x n := rfl

@[simp] theorem parent_append {n : ℕ} (p : Prefix n) (y : G (n+1)) :
    parent (append p y) = p :=
  congrArg Prod.fst ((appendEquiv n).symm_apply_apply (p, y))

@[simp] theorem last_append {n : ℕ} (p : Prefix n) (y : G (n+1)) :
    last (append p y) = y :=
  congrArg Prod.snd ((appendEquiv n).symm_apply_apply (p, y))

@[simp] theorem append_parent_last {n : ℕ} (p : Prefix (n+1)) :
    append (parent p) (last p) = p := (appendEquiv n).apply_symm_apply p

variable (C : ∀ n, Codes n)

def σ (n : ℕ) (t : Label n) (x : G (n+1)) : ℝ :=
  (if t.2 then -1 else 1) * Walsh.χ ((C (n+1)).b t.1) x

def E (n : ℕ) (j : Rect n) : Set Ω := {x | (C n).π j.1 (x n) = j.2}
def A (n : ℕ) (j : Rect n) : Set Ω :=
  E C n j ∩ {x | σ C n j.1 (x (n+1)) = 1}
def B (n : ℕ) (j : Rect n) : Set Ω :=
  E C n j ∩ {x | σ C n j.1 (x (n+1)) = -1}

def leftAt (n : ℕ) (j : Rect n) (p : Prefix (n+1)) : Prop :=
  (C n).π j.1 (last (parent p)) = j.2 ∧ σ C n j.1 (last p) = 1

def rightAt (n : ℕ) (j : Rect n) (p : Prefix (n+1)) : Prop :=
  (C n).π j.1 (last (parent p)) = j.2 ∧ σ C n j.1 (last p) = -1

def a (n : ℕ) (j : Rect n) (p : Prefix (n+1)) : ℝ := by
  classical
  exact if leftAt C n j p then 1 else 0

def b (n : ℕ) (j : Rect n) (p : Prefix (n+1)) : ℝ := by
  classical
  exact if rightAt C n j p then 16 / d (n+1) else 0

@[simp] theorem leftAt_pref (n : ℕ) (j : Rect n) (x : Ω) :
    leftAt C n j (pref (n+1) x) ↔ x ∈ A C n j := Iff.rfl

@[simp] theorem rightAt_pref (n : ℕ) (j : Rect n) (x : Ω) :
    rightAt C n j (pref (n+1) x) ↔ x ∈ B C n j := Iff.rfl

end BL.A1
