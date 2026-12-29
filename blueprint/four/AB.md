# Fremlin AB · original proof plan

> Lean proof available in [`BL.AB.main`](../../Lean_Code/AB/Main.lean). See the [implementation guide](README.md#lean-constructions) for the actual proof route. These design notes preserve the earlier mathematical plan and its suggested interfaces.

The [annotated chapter](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/blueprint/src/four/ab.tex) expands [the fourth solution](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L2112) into 53 nodes. The names under `BL.AB` are proposed declarations. The chapter gives mathematical proofs. [AB.json](AB.json) records literal declarations in the checked-out library and existing project sources.

## Public interface

Use `import Lean_Code.Core.Order` for the existing solid supremum norm on continuous maps. Preserve the existing instances on the carrier. Use predicates on functions to compare several norms simultaneously. The signatures below describe the intended definitions and theorem types. In Lean, use `open Filter Topology` and `open scoped NNReal`. The abbreviated signatures are specifications, with bodies and the declaration keywords omitted.

```lean
X             := ↥(Set.Icc (0 : ℝ) 1)
E             := C(X, ℝ)
Gauge         := E → ℝ
Level         := {n : ℕ // 1 ≤ n}
S             : Gauge
latticeSeminorm, latticeNorm, completeNorm : Gauge → Prop
equivalent    : Gauge → Gauge → Prop
up, posUp     : Set E → E → Prop
seqUp         : (ℕ → E) → E → Prop
weakFatou, seqWeak, signedWeak : Gauge → ℝ → Prop
intervals     : Level → Set X
bump          : Level → E
localMax      : Level → Gauge
piece         : ℝ → Level → ℕ → Gauge
globalNorm    : ℝ → ℕ → Gauge
minorant      : ℝ → Gauge
```

* `S f = ‖f‖`. The four fields of `latticeSeminorm r` are nonnegativity, the triangle inequality, equality `r (c • f) = |c| * r f` and `∀ f g, |f| ≤ |g| → r f ≤ r g`. Add `∀ f, r f = 0 → f = 0` for `latticeNorm r`. Write `equivalent p r` for `∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ f, a * p f ≤ r f ∧ r f ≤ b * p f`.
* `completeNorm r` means that for every `u : ℕ → E` satisfying `∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, r (u i - u j) < ε` there is `f : E` with `Tendsto (fun i ↦ r (u i - f)) atTop (𝓝 0)`. For a lattice norm this is precisely sequential completeness for the metric `r (f - g)`. The self-contained series argument at `ab:complete` uses this form.
* `up A f` means `A.Nonempty ∧ DirectedOn (· ≤ ·) A ∧ IsLUB A f`. Add `∀ a ∈ A, 0 ≤ a` for `posUp`. Use `seqUp u f := Monotone u ∧ posUp (Set.range u) f`. The range lemma can be stated for arbitrary `ι : Type v` with `[Preorder ι] [Nonempty ι] [IsDirectedOrder ι]`. All sets of bounds in the chapter then live in `Set ℝ` regardless of the index universe.
* `weakFatou r K` means `1 ≤ K ∧ ∀ A f, posUp A f → ∀ M : ℝ, (∀ a ∈ A, r a ≤ M) → r f ≤ K * M`. Use `up` for `signedWeak`. Use `seqUp u f` and `∀ i, r (u i) ≤ M` for `seqWeak`. Define `familySup r A := sSup (r '' A)`. Introduce this value only with nonemptiness and a real upper bound, as in `ab:ranges`.
* `intervals n` is the preimage of `Set.Ioo (d n.val) (2 * d n.val)` under `Subtype.val`, with `d i = (1/2 : ℝ)^i`. Use `D L i = (L⁻¹)^i` and real parameter `L`. Define `localMax n f` as `sSup ((fun x ↦ |f x|) '' intervals n)`, `minorant L f` as `sSup (Set.range (fun n : Level ↦ D L n.val * localMax n f))`, and `globalNorm L j f` by the same supremum with terms `piece L n j f`. Definitions are total real-valued functions. All estimates involving costs have `hL : 1 < L`.

### Proposed result of `BL.AB.main`

For `(L : ℝ) (hL : 1 < L)` the conclusion can have the following shape. Here `minors p W` denotes `{r : Gauge | latticeNorm r ∧ W r 1 ∧ r ≤ p}` and `W : Gauge → ℝ → Prop`. The order on gauges is pointwise.

```lean
let q := minorant L
∃ p : Gauge,
  latticeNorm p ∧ ¬ completeNorm p ∧
  IsLeast {K : ℝ | weakFatou p K} L ∧
  IsLeast {K : ℝ | seqWeak p K} L ∧
  IsLeast {K : ℝ | signedWeak p K} L ∧
  (¬ ∃ r : Gauge, latticeNorm r ∧ seqWeak r 1 ∧ equivalent p r) ∧
  (¬ ∃ r : Gauge, latticeNorm r ∧ weakFatou r 1 ∧ equivalent p r) ∧
  IsGreatest (minors p weakFatou) q ∧
  IsGreatest (minors p seqWeak) q ∧
  (∀ f, q f = sSup (Set.range (fun n : Level ↦ D L n.val * localMax n f))) ∧
  ∀ n : Level, 0 ≤ bump n ∧ bump n ≤ 1 ∧
    (∀ x : X, x ∉ intervals n → bump n x = 0) ∧
    p (bump n) = 1 ∧ q (bump n) = D L n.val
```

The same witness `globalNorm L 0` serves in every conjunct. The explicit expression for `q` unfolds to the interval formula. Keeping `bump` explicit makes the test functions independent of `L`. The types use `1 : E` for the constant one.

## Suggested module boundaries

Place the future files under `Lean_Code/AB/` in namespace `BL.AB`. A node may expand to helper definitions, specifications and one aggregate result. The following ranges use the declaration suffixes of the chapter in source order.

| Proposed module | Nodes | Imports within AB | Main output |
| --- | --- | --- | --- |
| `Order` | `latticeNorm` through `complete` | None | Predicates, positive and signed families, local bounds, equivalence forced by completeness |
| `Coding` | `intervals` through `coordinates` | `Order` | Positions, density, prefix traces and distance bound |
| `Tree` | `tree` through `costs` | `Coding` | Reverse paths, indicators, cost identities |
| `Covers` | `cover` through `bumpValues` | `Tree` | Local seminorms, global norms and plateaux |
| `Parents` | `parent` through `lower` | `Covers` | Uniform finite tests, closed tail intersections, lower estimate for all directed families |
| `Cutoffs` | `openSet` through `upper` | `Covers` | Increasing continuous approximants with a uniform cost bound |
| `Step` | `step` through `optimal` | `Parents` and `Cutoffs` | The two real infima, transfer of domination, optimal constants |
| `Main` | `localFatou` through `main` | `Step` | Limiting norm, greatest minorant, inequivalence and incompleteness |

## Data and intermediate results

### Coding

Use `Tail := ℕ → ℕ`, `Code := Fin 8 × Tail` and the real-valued expressions `BL.AB.prefix : Tail → ℕ → ℝ → ℝ`, `tailValue : Tail → ℝ`, `block : Fin 8 → ℝ → ℝ`. For the existence part of `tailPoint` first prove
`∀ v : Tail, ∃! y : ℝ, ∀ l, y ∈ BL.AB.prefix v l '' Set.Icc (0 : ℝ) 1`.
Define `tailValue` by choice from this theorem. The recurrence follows by membership at every depth. Quantify over all tails before induction on the depth, since the successor step calls the induction hypothesis on the shifted tail. Express `dyadic s` by `∃ j : ℕ, ∃ a : ℤ, (2 : ℝ)^j * s = (a : ℝ)`. A convenient domain for the inverse iteration is `{s : ℝ // s ∈ Set.Ioo 0 1 ∧ ¬ dyadic s}`.

Define `points n : Code → X` by the real formula and the bounds `0 < d n.val` and `2 * d n.val ≤ 1`. Write `G n := Set.range (points n)`. The useful `coordinates` statements are

```lean
Function.Injective (points n)
intervals n ⊆ closure (G n)
Dense (⋃ n : Level, G n)
∀ k v l, ∃ U : Set X, IsOpen U ∧ U ⊆ intervals n ∧
  ∀ t : Code, points n t ∈ U ↔ t.1 = k ∧ ∀ i < l, t.2 i = v i
∀ k v w l, (∀ i < l, w i = v i) →
  dist (points n (k,w)) (points n (k,v)) ≤ d n.val * d l / 8
```

In the open-set statement, choose `U` as the preimage under `Subtype.val` of the real open interval between the two affine endpoint values. The absolute slope bound works for either orientation. The proof of density by finite approximations covers both endpoints and avoids any measurability assumptions on codes.

### Trees and finite covers

```lean
Tree n        := {t : List ℕ // t.length ≤ n.val}
Entries n     := List (Tree n × ℝ≥0)
root          : (n : Level) → Tree n
parentOf      : {n : Level} → Tree n → Tree n
down          : {n : Level} → Tree n → ℕ → Tree n
mark          : List ℕ → Code → ℝ
weight        : ℝ → (n : Level) → ℕ → Tree n → ℝ
cover         : {n : Level} → Entries n → E → Prop
cost          : ℝ → {n : Level} → ℕ → Entries n → ℝ
parent        : {n : Level} → Entries n → Tree n → ℝ
knownParents  : (n : Level) → ℕ → Finset (Tree n)
```

* Define `parentOf` by list tail. Use `m :: t.val` in `down t m` when `t.val.length < n.val` and return `t` at a leaf. Define `mark` by recursion on raw lists and use `mark t.val ω` for bounded vertices. Test `ω.2 (Encodable.encode u) ≤ m` at the edge `m :: u`. A prefix length can be computed recursively as zero at the root and the maximum of the parent length bound and the parent encoding plus one.
* Compute costs and evaluations with `List.map` and `List.sum`. For `L : Entries n` use `cover L f := ∀ ω, |f (points n ω)| ≤ (L.map (fun p ↦ (p.2 : ℝ) * mark p.1.val ω)).sum`. Then `piece L₀ n j f` is `sInf {c : ℝ | ∃ l : Entries n, cover l f ∧ cost L₀ j l = c}`. Here `L₀` is the real parameter. Keep coefficients in `ℝ≥0` and cast each into real sums. Near minimizers require both a covering list and a lower bound for the cost set. Use the root singleton and the minimum weight. The local seminorm proof can use concatenation and a coefficient map multiplying by `⟨|c|, abs_nonneg c⟩`.
* In `parent l u` sum `if parentOf p.1 = u then (p.2 : ℝ) else 0` over the list. For `knownParents n k` insert the root into the inverse image of the natural indices below `k`. The injection on the subtype is the composition of `Encodable.encode` with `Subtype.val`. Use `Set.Finite.preimage` and convert the finite set to a finset. The proof of `transfer` uses list induction and the sum of a single equality indicator over a finset.
* The main use of `test` has quantifier order
  `∀ a ω η, 0 < η → ∃ k, ∀ b l, a ≤ b → cover l b → a (points n ω) - η ≤ ∑ u ∈ knownParents n k, parent l u * mark u.val ω`,
  with `a b : E`, `ω : Code` and `l : Entries n`. The uniform prefix length comes from continuity of `a`. Increase every later coordinate to at least one plus the largest path entry in the list. The code space is a full product, so this one operation gives another valid code.

### Compactness, truncation and the reverse sequence

In `cluster` take an arbitrary `Y : Type` with `[TopologicalSpace Y] [CompactSpace Y]` and `v : ↥A → Y`. For each `a : ↥A` use the closed set `closure (v '' Set.Ici a)`. Directedness of `A` gives `Directed (· ⊇ ·)` for these closed sets, in the orientation required by `IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`. The conclusion can be recorded as
`∃ y : Y, ∀ a : ↥A, ∀ B : Set Y, IsClosed B → (∀ b : ↥A, a ≤ b → v b ∈ B) → y ∈ B`.

At `simultaneous` specialize to
`Y := Tree n → Set.Icc (0 : ℝ) (B / D L n.val)`.
The coordinates of each transferred list belong to the intervals by `transfer`. The projection to `ℝ` is a continuous evaluation followed by `Subtype.val`. Both types of inequality are closed by finite addition and `isClosed_le`. Extract nonnegative coordinates `c : Tree n → ℝ≥0` after taking the common point. To prove `truncate`, take the supremum of the range of `fun P : Finset (Tree n) ↦ ∑ u ∈ P, (c u : ℝ)`. It is bounded by `B / D L n.val` and has the empty finset as a witness to nonemptiness. A nearly maximizing `P` works for every finite test. Convert `P` into the list `P.toList.map (fun u ↦ (u, c u))` and append the root. The support at this stage is finite, so the common inequality passes to the least upper bound by the open trace and `localBound`.

For `openSet n t` remove from `intervals n` the closure in `X` of `points n '' {ω | mark t.val ω = 0}`. Define the real-valued `cutoff` first. After proving continuity package it as an element of `E`. The complement always contains `(0 : X)`. Use `Metric.infDist_le_infDist_of_subset` with the **later** complement as the smaller nonempty set. To show eventual equality at an active code, choose `m₀` that activates the child, then a natural number greater than the reciprocal of the positive distance at `m₀`. For each finite list take the maximum of the finitely many thresholds. For `approximants` the family of lists has dependent type `(n : Level) → Entries n`. Sum continuous maps over `Finset.range m` via the level `⟨i+1, Nat.succ_pos i⟩`. For `approxCost` use `List.map (fun p ↦ (down p.1 m, p.2))` at a level at most `m` and the empty list elsewhere.

### The two infima

For fixed `L j f` put `r := globalNorm L j`. Use the following sets of real numbers.

```lean
familyValues := {M : ℝ | ∃ A : Set E, posUp A |f| ∧ familySup r A = M}
seqValues    := {M : ℝ | ∃ u : ℕ → E,
                  seqUp u |f| ∧ familySup r (Set.range u) = M}
```

With `hL : 1 < L` the intermediate goals are

```lean
lower : ∀ A f M, posUp A f → (∀ a ∈ A, r a ≤ M) →
          globalNorm L (j+1) f ≤ M
upper : ∀ f ε, 0 < ε → ∃ u : ℕ → E,
          seqUp u |f| ∧ ∀ i, r (u i) ≤ globalNorm L (j+1) f + ε
step  : IsGLB familyValues (globalNorm L (j+1) f) ∧
        IsGLB seqValues (globalNorm L (j+1) f)
```

Both sets are nonempty using the constant sequence. Convert `IsGLB` to the displayed `sInf` identities via `IsGLB.csInf_eq`. The sequential conclusion of `step` alone suffices for `domination`. The directed-family `lower` proves the upper bound on the optimal constant. For `limit`, prove `Antitone (fun j ↦ globalNorm L j f)` and convergence to `minorant L f` for each `f` with the real squeeze inequality in the chapter. The stronger estimate in `greatest` quantifies over all `C > 0`. It therefore applies immediately to the upper comparison in `equivalent`.

## Audit and remaining formalization work

The arguments in the fourth solution support all the stated conclusions. The chapter makes the following choices and resolves the steps most sensitive to formalization.

1. **Signed families.** A family bounded above in the lattice may be unbounded in norm. For example, the constant functions with values `-(n : ℝ)` for natural `n` have maximum zero. The statement using arbitrary common real bounds covers bounded images and represents the extended-real inequality for unbounded images. Positive families always have bounded images by solidity. The signed reduction uses `u⁺ + f⁻` and the nonemptiness of the family to prove the exact supremum.
2. **Actual run lengths.** The affine construction implements the three-bit block and the run lengths starting with the third bit. An even block ends in zero. The interval `(d (m+1), d m)` corresponds to `m` more zero digits followed by a one. The reflected orientation in `F_m` switches the distinguished bit for the next run. Odd blocks reverse the initial orientation. The proof uses the affine formulas directly, including both directions of the nondyadic range assertion.
3. **Order limits.** The least continuous upper bound can exceed a pointwise supremum. The local cap lemma uses a continuous tent vanishing outside the prescribed open set. The reverse sequence attains the target eventually at each test point. Continuity of any upper bound extends the result to all of `X`.
4. **Moving coefficients.** The prefix and its finite parent set are fixed before the covering list is chosen. The point that suppresses the other children may depend on the list. Compactness uses closed tail intersections. Uniform truncation uses the supremum of finite mass sums, so no interchange of an infinite series with a net is required. The extra root coefficient accounts for the discarded tail.
5. **Completeness.** A positive series with small successive `r`-norms and unbounded summand supremum norms rules out completeness unless the two norms are equivalent. This supplies the general implication in the manuscript without installing a second normed-space instance.
6. **Library boundary.** [AB.json](AB.json) gives source anchors, including the multiplicative forms that generate `Finset.sum_union`, `Finset.sum_sdiff`, `Finset.sum_map_toList`, `Finset.sum_ite_eq`, `continuous_finsetSum` and `ContinuousMap.abs_apply` by `to_additive`. Supremum lemmas generate the corresponding infimum lemmas by `to_dual`. The existing `BL.continuousMapSolid` concerns the original norm. Solidity of each new function still follows from the covering estimates.
