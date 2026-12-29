# Fremlin X · original proof plan

> Lean proof available in [`BL.FX.main`](../../Lean_Code/FX/Main.lean). See the [implementation guide](README.md#lean-constructions) for the actual proof route. These design notes preserve the earlier mathematical plan and its suggested interfaces.

The [annotated chapter](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/blueprint/src/four/fx.tex) develops [the third solution](https://github.com/lukasliehr/Banach-Lattices/blob/3f901fa446e66a1bb520b90f2352b3236560ed53/four-solutions.tex#L1572) in 61 nodes. The proposed declarations live in `BL.FX`. [FX.json](FX.json) records literal text checked in this checkout, including the project dual order, the germ quotient, Baire category, countable measurable suprema, cardinal arithmetic and operator norms.

## Public statements

Use the real Banach lattice arguments `[NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [Lattice G] [IsOrderedAddMonoid G] [PosSMulMono ℝ G] [HasSolidNorm G]`. Import `Lean_Code.Dyadic.Reflexive.Defs` for `BL.Q8.Dual`, `BL.Q8.Bidual` and `BL.Q8.incl`, or import `Lean_Code.Core.Dual` and use the same three abbreviations locally. Use `open scoped BL` for the dual order. Write `J G` for `NormedSpace.inclusionInDoubleDual ℝ G`. Retractions and factor maps are real continuous linear maps. The order continuity test starts with an algebraic real linear functional. The following are proposed types and defining equations.

```lean
PosDir (s : Set G) :=
  s.Nonempty ∧ DirectedOn (· ≤ ·) s ∧ ∀ x ∈ s, 0 ≤ x

Ball (G) :=
  ∀ s : Set G, PosDir s → (∀ x ∈ s, ‖x‖ ≤ 1) →
    ∃ y, IsLUB s y ∧ 0 ≤ y ∧ ‖y‖ ≤ 1

Levi (G) :=
  ∀ s : Set G, PosDir s → BddAbove ((fun x ↦ ‖x‖) '' s) →
    ∃ y, IsLUB s y

Fatou (G) :=
  ∀ s : Set G, PosDir s → ∀ y, IsLUB s y →
    IsLUB ((fun x ↦ ‖x‖) '' s) ‖y‖

WeakUnit (u : G) := 0 ≤ u ∧ ∀ x : G, 0 ≤ x → x ⊓ u = 0 → x = 0
Retr (P : Bidual G →L[ℝ] G) := ∀ x, P (J G x) = x
Positive (P : Bidual G →L[ℝ] G) := ∀ z, 0 ≤ z → 0 ≤ P z
Good (G) := BL.IsDedekindComplete G ∧ Ball G ∧ Levi G ∧ Fatou G
```

Keep the witness types concrete in the public results so the same space occurs in every conjunct. Use `K := {k : ℕ // 2 ≤ k}`, `Ek : K → Type`, `Total := Bounded Ek` and `Triangle : Type`. The proposed results are as follows.

```lean
short :
  Good Triangle ∧
  ∀ P : Bidual Triangle →L[ℝ] Triangle, Retr P → (7 : ℝ) / 6 ≤ ‖P‖

nodual :
  ∀ φ : Triangle →ₗ[ℝ] ℝ, DecreasingTest φ → φ = 0

constants (k : K) :
  Good (Ek k) ∧
  (∀ P : Bidual (Ek k) →L[ℝ] Ek k, Retr P → (k.val : ℝ) ≤ ‖P‖) ∧
  ∃ P : Bidual (Ek k) →L[ℝ] Ek k, Retr P ∧ Positive P ∧ ‖P‖ = (k.val : ℝ)

main.{v} :
  Good Total ∧ (∃ u : Total, WeakUnit u) ∧
  (¬ ∃ P : Bidual Total →L[ℝ] Total, Retr P) ∧
  ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z],
    ¬ BL.IsComplementedIn Total (Dual Z)
```

The last quantifier allows an arbitrary normed predual. `Total` is independent of `v`. For an existential formulation, quantify over `G : Type` and the seven instances first, substitute `G` throughout the body of `main`, then choose `Total` with its instances. The phrase “uncomplemented in the bidual” concerns the canonical range. The retraction formulation names the embedding explicitly. `fx:adjoint` converts to and from an idempotent on the bidual with that range, preserving both positivity and norm.

## Module order

Place the future files in `Lean_Code/FX/`. The identifier after `fx:` gives the intended primary declaration suffix. Helper statements can be split by the dependencies in the chapter.

| File | Main nodes | Inputs from FX | Output |
| --- | --- | --- | --- |
| `Basic` | `framework` through `adjoint` | None | Directed sets, scaling, adjoints, canonical projection correspondence |
| `Cube` | `bits` through `extract`, `clopens` | None | Finite prescriptions, countable disjoint families, clopen matching |
| `Borel` | `germs` through `borel` | `Basic`, `Cube` | Order unit norm, nonempty bounded suprema, completeness, masks |
| `Tail` | `actions` through `tail`, `ultra`, `charge` | `Borel` | Pullbacks, scalar ultralimits and finitely additive charges |
| `Rows` | `bounded` through `rowlevi` | `Borel` | Dependent bounded products, comparison norm and directed suprema |
| `Triangle` | `triangle` through `nodual` | `Rows`, `Tail` | Seven sixths and the signed order continuous dual |
| `Faces` | `subsets` through `geometry` | `Rows`, `Tail` | Free set induction, labels and `Ek` |
| `Compression` | `regular` through `localize` | `Borel` | Positive decomposition and order limits for clopen partitions |
| `Diagonal` | `average`, `diagonal` | `Rows`, `Compression` | A simultaneous family of module maps and its finite estimate |
| `Lower` | `covers` through `lower` | `Faces`, `Diagonal` | Unused coordinate, test inputs and lower norm bound |
| `Upper` | `unit` through `upper` | `Rows` | Graph extension and positive attainment |
| `Main` | `constants` through `main` | `Lower`, `Upper` | Exact constants, weak unit, canonical and dual obstructions |

The short argument ends at `short` without any free set theorem or localization. `nodual` is a separate consequence for the same witness. The proof of `main` uses `constants` and needs neither of these two separate routes.

## Internal declarations and proof obligations

### Borel germs

Open `TopologicalSpace` for `Clopens` and `Filter` for `Tendsto`. Use `D := ℕ → Bool`, `Ω (A : Type) := (ℕ ⊕ A) → D` and `Bit A := (ℕ ⊕ A) × ℕ`. Represent a cylinder by `Σ F : Finset (Bit A), (↥F → Bool)`. Its set is a finite intersection of evaluation level sets. Keeping the code as data is essential for listing the coordinates used by a cylinder. A useful version of `extract` returns a countable subset `s : Set (Code A)` and a tag map `s → I`. This avoids requiring a global inhabitant of an empty index type. For `ccc` fix one support size at a time. Restriction to the remaining bits is an equivalence with the assignments extending a given code. Use `Fintype.card_fun` and the bound on finite disjoint unions, then `Set.Infinite.exists_subset_card_eq`.

Use `Filter.Germ (residual (Ω A)) ℝ`. Take the submodule of germs having a representative `u : Ω A → ℝ` with `@Measurable _ _ (borel (Ω A)) _ u` and `∃ b : ℝ, ∀ ω, |u ω| ≤ b`. The topological Borel structure on the cube must be specified. The default measurable space on a product may fail to contain all open sets at uncountable weight. Within representative proofs use a local `letI : MeasurableSpace (Ω A) := borel (Ω A)` and the corresponding `BorelSpace` witness. Membership of a representative and compatibility with residual equality are separate lemmas. Use `Filter.Germ.coe_eq` and `Filter.Germ.coe_le` to reduce to eventually equal functions and eventual inequalities. Use `Subtype.lattice` on the submodule after proving closure under max and min. Prove scalar monotonicity on representatives.

The estimate `‖x‖ ≤ b ↔ |x| ≤ b • one` for `0 ≤ b` goes through the real infimum, countably many bounds just above it, and `CountableInterFilter` for `residual`. Build `AddGroupNorm` before `NormedSpace ℝ` as in `BL.Q8.Spec.Space.spaceNorm`. For `sups`, retain countably many tags at each rational level and one initial member. Every comparison with an omitted function is made separately. Use `Measurable.iSup` on the clipped countable family. The two fixed bounding functions supply pointwise boundedness even on exceptional sets. For `complete` take tail suprema and their infimum in the lattice before invoking `Metric.complete_of_cauchySeq_tendsto`.

The restriction and change-of-variables interfaces are

```lean
mask : Clopens (Ω A) → X A →L[ℝ] X A
pull : (Ω A ≃ₜ Ω A) → X A →L[ℝ] X A
tailHomeo : ℕ → (D ≃ₜ D) → (Ω A ≃ₜ Ω A)
moving : ℕ → Clopens D → X A
z : Clopens D → Bidual (X A)
```

Prove that `mask C` is a `BL.IsBandProjection`, or prove its modulus identity on representatives. Prove separately that it takes any nonempty `IsLUB s y` to `IsLUB ((mask C) '' s) (mask C y)` by adding the complementary restriction of `y`. This gives exactly the statement needed for rows. For pullback along a homeomorphism use `Homeomorph.residual_map_eq` together with `Filter.Germ.compTendsto`. For `ultra` use `Filter.hyperfilter ℕ` and `Nat.hyperfilter_le_atTop`. The scalar compact interval criterion gives

```lean
∀ (a : ℕ → G), BddAbove (Set.range fun n ↦ ‖a n‖) →
  ∃! z : Bidual G, ∀ φ : Dual G,
    Tendsto (fun n ↦ φ (a n)) (Filter.hyperfilter ℕ).toFilter (𝓝 (z φ))
```

Choose the witness, use scalar uniqueness to commute with finite sums and second adjoints, and use `LinearMap.mkContinuous` for the norm bound. The adjoint itself is given by `φ ↦ φ.comp T` and `ContinuousLinearMap.opNorm_comp_le`. All limits precede application of a retraction.

### Comparison spaces

`Bounded G` is the carrier of `lp G ⊤` equipped with coordinate order in the FX scope. Use `memℓp_infty_iff`, `lp.norm_eq_ciSup`, `lp.norm_apply_le_norm`, `lp.evalCLM` and `lp.singleContinuousLinearMap`. A type synonym with the same norm and explicitly transported operations also works. The underlying `PreLp` intentionally lacks the product topology. For the new norm use a distinct carrier `Space R` to avoid overlapping norm instances.

```lean
Rows (A V I : Type) (k : ℕ)
  width   : 1 ≤ k
  vertex  : I → (Fin k ↪ V)
  region  : I → Clopens (Ω A)
  change  : I → Fin k → (Ω A ≃ₜ Ω A)

Y A V          := Bounded (fun _ : V ↦ X A)
Space R        := Y A V
row R          : I → Space R → X A
insert R       : V → X A →L[ℝ] Space R
read R         : V → Space R →L[ℝ] X A
```

Assume `[Nonempty V]`. Prove the row criterion on the supremum containing the singleton old norm. To show that coordinate suprema belong to the bounded product, use both an initial member and an upper bound. The proof of `rowlevi` needs two distinct finite inductions, one for a common upper bound within the directed family and one for replacing any selected set of row entries by their suprema.

For the triangle take `A := Empty` and `V := Option ((ℕ × Fin 2) × Bool)`. Index rows by `(ℕ × Fin 2) × Fin 3`. For the signed test define `DecreasingTest φ` on `φ : G →ₗ[ℝ] ℝ` as the set condition in `fx:oc`. The test already implies boundedness by `fx:ocbound`. Apply `BL.abs_eval_le` to the given functional on the coordinate lattice. This uses the modulus merely as a positive majorant. It avoids any assertion that taking the dual modulus preserves order continuity.

For `Ek k` take `Λ := (Cardinal.aleph.{0} (k.val : Ordinal)).out` and `Subsets Λ r := {s : Finset Λ // s.card = r}`. Use `Cardinal.mk_out` and `(Finset.equivFinOfCardEq H.property).symm`. The face enumeration is arbitrary and fixed once. For the induction in `free` keep the carrier as a quantified parameter, so one can pass to a subtype of smaller cardinality. Use `Cardinal.mk_finset_of_infinite`, `Cardinal.mk_iUnion_le`, `Cardinal.mk_union_le` and infinite cardinal arithmetic. Use `A := Subsets Λ k.val`, `V := Subsets Λ (k.val - 1)` and `I := A × (ℕ × (Fin k.val → ProperClopen))`, where `ProperClopen` stores a clopen in `D` and proofs that it and its complement are nonempty.

### Localization and attainment

Use the following internal predicates with `[Nonempty I] [Preorder I] [IsDirectedOrder I]` for the limit and with `R : Rows A V I' k` for the diagonal estimate.

```lean
Limit (x : I → X A) (a : X A) :=
  ∃ u : I → X A, Antitone u ∧ IsGLB (Set.range u) 0 ∧
    ∀ i, |x i - a| ≤ u i

Piece (F : Finset (Clopens (Ω A))) := ↥F → Bool
cell (F) : Piece F → Clopens (Ω A)
compress (F) : (Bidual (X A) →L[ℝ] X A) → (Bidual (X A) →L[ℝ] X A)

DiagonalBound (P : Bidual (Space R) →L[ℝ] Space R)
    (S : V → Bidual (X A) →ₗ[ℝ] X A) :=
  ∀ (T : Type) [Fintype T] (w : T ↪ V) (z : T → Bidual (X A)),
    ‖∑ i, insert R (w i) (S (w i) (z i))‖ ≤
      ‖P‖ * ‖∑ i, secondAdjoint (insert R (w i)) (z i)‖
```

The proof of `regular` uses `BL.interval_sum_pos` on the bidual and Dedekind completeness of the **target**. For `refine` with `F ⊆ G` restrict each Boolean pattern on `G` to `F`. Empty cells cause no exceptional cases because their masks vanish. For `average` the sign assignments have type `(T × Piece F) → Bool`. Flipping one bit is a permutation of this finite type. First produce algebraic `S` by `localize`, prove `DiagonalBound` by testing the finitely many coordinates in each row, and bundle the continuous maps using the singleton bound. The family `S` must be fixed before choosing the integer `m`, the tags or the shared comparison.

For `extend` take the Zorn poset of subsets of `Bidual Y × Y` that contain the graph `{(J Y y,y) | y : Y}`, are linear relations, are single valued, and pair nonnegative inputs only with nonnegative outputs. A nonempty chain has its union as upper bound. Use the initial graph for an empty chain. At a maximal element use `step` to add a missing input, then turn the total graph into a linear function by uniqueness. The order unit estimate gives its operator bound and thus continuity. The norm change is through two explicitly bounded maps. The final product uses the same `Ek` for every tested retraction and every predual universe.

## Audit

The estimates in the manuscript survive the expanded proofs. The following points account for the differences in the implementation plan.

* The directed signed ball assertion needs an upper bound before writing the supremum. The supremum of the positive parts supplies one, and Dedekind completeness gives the signed supremum.
* Countable reduction uses the Borel structure of the topology and a clipped pointwise supremum. No step intersects uncountably many residual sets.
* The two sign estimate cancels the off-diagonal terms before using complements. The positive-dual proof for the short example extends to signed linear functionals directly.
* Each order limit in the localization proof has a decreasing error bound of infimum zero. The sum of two such bounds uses directedness. The proof passes only finitely many coordinates at a time through the comparison inequality.
* The Lean sequence indices start at zero. The sharp projection theorem takes `2 ≤ k` explicitly or through `K`. Taking the carrier of the cardinal and a finite enumeration for each face removes the need to transport the order of an initial ordinal.
* The source inventory records the availability of the declarations used in designing this argument. The final implementation uses the countable Baire cube and a different labelling argument.
