# `Core` (reusable iPRA arithmetic & tactics)

Back to [`IPRADerivations/README.md`](../README.md).

`Core` provides the arithmetic and proof tactics used by every [subject area](../README.md#areas).

[Substitution under induction binders](InductionSubstitution.lean) is
shared by [quantifier-free induction](InductTactics.lean) and
[bounded induction](../Foundations/BoundedInduction.lean).

## Induction up to a term

Use [`ipra_qfind_at N with P`](InductionTactic.lean) to prove `P[N]`.
If the step needs the bound `i < N`, use
[`ipra_qfind_upto N with P`](BoundedSums.lean). In the bounded step,
`Prf.hyp0` is the bound and `Prf.hyp1` is the induction hypothesis.
Given a proof `h` of `∀ i, i < N → Q i`, write `h.atBoundedStep` for
the proof of `Q i` at the current index. The [proof that a sum of zeros
vanishes](BoundedSums.lean) uses it to show that the next term is zero.

Both tactics accept an optional proof that `P` is quantifier-free and a
list of substitution rules. Write `only [rules]` to rewrite the predicate
first, before the standard substitutions simplify its arguments.

## Opening a universal hypothesis

If `h` proves `∀ i, P i` in `Γ`, use `h.allOpen` for `P i` in `Γ.map Fm.shift`.
Use `h.allOpenAt t` when the argument can involve the fresh variable,
for example `h.allOpenAt (succ (var 0))`. Its conclusion is
`P.subst (Syn.repl t)`. Use `simpa using h.allOpenAt t` to prove a
goal directly. To keep the instance for later steps, follow the
[selected product proof](SelectedProductMargin.lean).

```lean
have h := hcap.allOpenAt (Syn.shift M + var 0)
simp at h
```

The simp rules `Syn.repl_zero` and `subst_repl_shift` replace the
index while preserving shifted parameters. List any additional
rules explicitly, as in `simp [repl_repl] at shifted` in the
[backward induction proof](../Foundations/BoundedSyntaxBackwardInduction.lean).

When the argument already lives in `Γ` and the conclusion should stay
there, `h.allE t` instantiates the same universal without opening a new scope.

## Using a universally quantified implication

For a goal of the form `∀ i, P i → Q i`, `refine .allImpI ?_` leaves
`Q i` to prove with `P i` as the newest hypothesis. In that context,
if `h` proves `∀ i, P i → R i` in the original context, `h.allImpOpen`
proves `R i`. The [scaled sum inequalities](ScaledSumOrder.lean) use
this pair to compare summands at the same index.

For an implication with no quantifier, `h.impOpen` uses the newest
hypothesis as its premise. The rules above are
[derived in natural deduction](../../../../ConciseIPRA/Lean/ConciseIPRA/Deduction.lean)
and work over any theory.

## Naming bounded variables

[`ipra_bind`](BindTactic.lean) enters a bounded universal statement and names
the index and its bound together. For example, in a goal with two nested
bounds, the following introduces `i` and `j` from the outside in, carries
the derivation `hA` into the new context and names the shifted terms `A'` and `N'`.

```lean
ipra_bind i hi, j hj with [hA] shifting [A, N]
```

For a single index use `ipra_bind i hi`. Add `using [f]` to unfold a definition
while simplifying the substitutions. The tactic checks the number of new
quantifiers. Use [`ipra_enter`](BinderTactics.lean) and
[`ipra_scope`](LogicTactics.lean) separately if the numbers of premises and
quantifiers differ, or to name the shift function and context.

Use `ipra_enter_only [hi] with [h]` to simplify the two new hypotheses
while preserving the goal's formula. Both entry tactics and the
[finite-sum tactics](../Analysis/RationalArithmetic/FiniteSums/QSumTactics.lean)
carry proofs through every new assumption, including unnamed ones. A proof
can use a local name for the context even when the goal spells it out.
[These examples](../Checks/BinderTacticsTests.lean) cover both directions.

### Instantiating successive quantifiers

For a derivation `h` of `∀ i, P i → ∀ j, Q i j → R i j`, supply each
index and its premise in order.

```lean
ipra_elim h at i with [hi] at j with [hj]
```

Each `at` can take its own `using` list. For instance,
[`sameCells_at`](../Foundations/TableEntries.lean) unfolds the table
relation at the row index and the list relation at the column index.
If the row proof will be used more than once, keep it with
[`ipra_specialize`](SpecializeTactic.lean).

### Substitution under a binder

For formulas, [`ipra_subst`](SubstCommand.lean) moves the substitution
through a shifted parameter automatically. For example, a predicate with
one free parameter and one bound variable needs no extra rules.

```lean
def hasWitness {n : ℕ} (B : PTm n) : Fm PTm n :=
  .ex (lt (var 0) (succ (Syn.shift B)) ⋏ (var 0 ≐ Syn.shift B))

ipra_subst hasWitness
```

See the [bounded induction tests](../Checks/BoundedInductTacticTests.lean)
for nested binders and the resulting substitution lemmas.

Use a list for definitions that share the same simplification rules.
The command generates the usual `@[simp]` lemmas in order, so each proof
can use the results for earlier names. For example,
[`PairedWords`](../Foundations/PairedWords.lean) decodes four fields
using the same substitution rule for `span`.

```lean
ipra_subst [letter, labels, powers, blocks] [subst_span]
```

Without extra rules, write `ipra_subst [f, g]`. Keep separate commands
when the proofs need different rules or a local option applies to just
one declaration.

The substitution target is normally `PTm m`. If a definition already uses
`m` for another argument, or an existing proof takes a named dimension,
write `ipra_subst f {k}` or `ipra_subst [f, g] {k}` to use `PTm k`.
The [common bound test](../Checks/BoundedInductTacticTests.lean) checks
both names in `subst_commonBound (k := r) σ (m := x) (y := y)`.

If simplification expands an abbreviation too early, prefix its rule with
`↓` to try it before simplifying the arguments. In the
[Gaussian norm](../Analysis/RationalArithmetic/Complex/GaussianL1.lean),
`↓subst_zabs` moves the substitution through the absolute value while the
real and imaginary parts are still visible.

```lean
ipra_subst norm1 [↓subst_zabs, ComplexLogarithmRemainder.subst_re, ComplexLogarithmRemainder.subst_im]
```

If ordinary simplification leaves a goal, `ipra_subst` also tries
`simp only` with the definition and the supplied rules. This can keep
a computation such as `gcd` intact until its substitution lemma applies.
For example, `ipra_subst commonBound {k} [Gcd.subst_gcd]` uses
the [two-input substitution law](Gcd.lean) for `gcd`.

For nested operations you can mark both rules with `↓`. In
[`RationalNormalForm`](../Analysis/RationalArithmetic/Representations/RationalNormalForm.lean), the outer rule pushes the
substitution through `gcd`, then the inner rule handles the absolute
value of the numerator.

```lean
ipra_subst wellFormed {k} [↓Gcd.subst_gcd, ↓IntOrder.subst_zabs, numeratorOf, ZT.subst]
```

Use `Syn.subst_up_shift` to rewrite
`Syn.subst (Syn.up σ) (Syn.shift t)` as `Syn.shift (Syn.subst σ t)`.
This rule works for any term syntax. If the binder tactic has already
expanded `Syn.shift t` to `Syn.subst (fun i => var i.succ) t`, use one
of the explicit lemmas in [`InductTactics`](InductionSubstitution.lean).

* `subst_up_shift_raw` keeps the result expanded.
* `subst_up_shift_fold` writes the result with `Syn.shift` so a rule such
  as `Syn.subst_inst_shift` can cancel the weakening at the next step.
* `subst_inst_shift_raw` cancels an instantiation against the expanded
  weakening directly.

### Supplying an existential witness

[`ipra_witness`](InductTactics.lean) applies `Prf.exI` and simplifies
the resulting substitution, including under another quantifier. If
the body is an arbitrary formula `φ`, the goal is simply
`Γ ⊢[PRAAx] φ.subst (Syn.inst t)`. For example, give `t` as the witness for
an existential equality and prove the remaining equality by reflexivity.

```lean
example {n : ℕ} {Γ : List (Fm PTm n)} (t : PTm n) :
    Γ ⊢[PRAAx] Fm.ex (var 0 ≐ Syn.shift t) := by
  ipra_witness t
  exact .eqRefl t
```

For a defined predicate, pass its substitution rule in
`ipra_witness t using [subst_predicate]`. The
[frame address proof](../Combinatorics/WeightedTests/SpreadFrameAddress.lean)
chooses three coordinates in turn. Use `ipra_obtain` to unpack an
existential hypothesis.

## Chaining derivations

[`ipra_chain`](Chain.lean) takes the steps of a proof in order. For equalities,
`ipra_chain [ha, hb, hc]` builds `ha.eqTrans (hb.eqTrans hc)`.
Use `←` or `<-` to reverse a step. For example, given `hab : a ≐ b`,
`hcb : c ≐ b` and `hcd : c ≐ d`, the chain
`ipra_chain [hab, ← hcb, hcd]` proves `a ≐ d`. Writing `← ?_`
leaves the reversed equality as a goal.

For a different symmetric relation, give its transitivity and symmetry
lemmas once. The [matrix slice proofs](../Analysis/LinearAlgebra/Matrices/RationalMatrixSlices.lean)
use `ipra_chain matEq_trans with matEq_symm` to orient several steps.

A chain with an explicit transitivity lemma alone accepts forward steps.
If `hab` proves `a ≤ b` and `hcd` proves `c ≤ d`, this leaves the goal `b ≤ c`.

```lean
refine ipra_chain le_trans [hab, ?_, hcd]
```

The [regression tests](../Checks/LogicTacticsTests.lean) include nested
chains and examples where the endpoints fail to match.

## Applying the same function to equal arguments

When `ha` proves `a ≐ a'` and `hb` proves `b ≐ b'`, the following
line proves `f k a b ≐ f k a' b'` with the parameter `k` fixed.

```lean
ipra_congr_app (f k) [ha, hb]
```

Use `ipra_congr_app f [ha, hb]` for a function with no fixed prefix.
An unchanged argument after the prefix still takes a slot, so use
`.eqRefl b` if the second argument stays equal to `b`.
For a repeated or reordered variable, give [`ipra_congr`](CongruenceTactic.lean)
the template explicitly. The [examples](../Checks/CongruenceTacticTests.lean)
show how to unfold a definition using `using [f]`.

## Combining signed equations

Use [`ipra_zlc`](SignedLinearCombination.lean) when all the equations
in a linear combination are `ZT.eq` proofs. A negative coefficient
reverses the contribution of that equation. For example, if `h` proves
`x = y` and `g` proves `u = v`, the following proof derives
`x + x + v = y + y + u`.

```lean
example (h : Γ ⊢[PRAAx] ZT.eq x y) (g : Γ ⊢[PRAAx] ZT.eq u v) :
    Γ ⊢[PRAAx] ZT.eq (x + x + v) (y + y + u) := by
  ipra_zlc -g + 2 * h
```

Write coefficients on the left. An optional list such as `[twice]`
unfolds local definitions. For a mix of natural and signed equations,
[`ipra_lc`](LinearCombination.lean) accepts `natEq h` and `ZT.toZ_eq g`
in the same expression.

## Proving natural inequalities

[`ipra_le`](OrderCertificates.lean) proves `le a b` from a nonnegative
expression for `b − a`. For an inequality `h`, `sl h` is the difference
between its right and left sides. Give local definitions in brackets
to unfold them even inside the slack.

```lean
example {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a * b) c) :
    Γ ⊢[PRAAx] le (a * b + b * a) (c + c) := by
  let N := a * b
  have hN : Γ ⊢[PRAAx] le N c := h
  ipra_le [N] 2 * sl hN
```

Use `ipra_le [N, K] z with natEq e` if checking `z` also requires the
equation `e`. Either orientation of the equation works. The list accepts the
same simp lemmas as `ipra_lc`.

## Proving signed inequalities

For a short argument, [`IntOrder`](IntOrder.lean) supplies `zle_refl`,
`zle_trans`, `zle_add`, `zle_neg` and `zle_scale`. Scaling by a natural
term preserves order even at zero. The converse, `zle_scale_cancel`,
needs a proof that the scale is at least one.

Use `IntOrder.zle_congr_eq` to replace either side by an equal signed
term. Use `IntOrder.zle_congr` if the equalities are already expressed
with `ZT.toZ`. The [polynomial bisection](../Analysis/Polynomials/RootFinding/RealRoots/PolynomialBisection.lean)
proof uses `IntOrder.selector`, which returns one on nonpositive terms,
including zero.

[`ipra_zle`](CertificateTactics.lean) checks a nonnegative expression
for the difference between the right and left sides. In this example
`zsl h` represents `v − u`, so doubling both sides doubles the difference.

```lean
private def twice (x : ZT n) := x + x

example (h : Γ ⊢[PRAAx] zle u v) : Γ ⊢[PRAAx] zle (twice u) (twice v) := by
  ipra_zle [twice] 2 * zsl h
```

The optional list unfolds definitions or applies simp lemmas. If the
calculation also needs equations, give their linear combination after
`with`. The [certificate tests](../Checks/CertificateTacticsTests.lean)
include both forms and a check that a wrong coefficient fails.

The tactics read an explicit signed pair `⟨a, b⟩` as the difference
`a − b`. For instance, `b` is the difference between `a` and `a − b`.

```lean
example (a b : PTm n) : Γ ⊢[PRAAx] zle ⟨a, b⟩ (ZT.ofNat a) := by
  ipra_zle (𝔞 b)
```

[`ipra_norm`](LinearCombination.lean) and [`zsimp`](IntCertificates.lean)
use [`ZT.toZ_mk`](Integers.lean) for explicit pairs. A variable of type
`ZT n` stays a single integer expression. Importing
[`CertificateTactics`](CertificateTactics.lean) extends `ipra_norm` to
`sl`, `zsl`, and `ZT.sumFin` through `ipra_norm_extra`. Use `ipra_defs`
for definitions shared with the other certificate tactics.

For a natural distance, [`Common.ad a b`](CommonLemmas.lean) adds the
two truncated differences. Use `Common.ad_sq a b` to expand its square
without splitting on the order of the endpoints. The formula
`|a − b|² + 2ab = a² + b²` keeps both sides natural.
The same module supplies the scalar laws `Foundations.NaturalDistance.absd_add`
and `absd_scale_eq`. For the triangle inequality over finite sums, use
[`absd_sum`](../Foundations/NaturalDistance.lean). For signed inputs,
[`IntOrder.zabs`](IntOrder.lean) has the natural value `Common.ad u.pos u.neg`.
Use `zabs_congr` to change the representation of the same integer and
`zabs_tri` to bound the magnitude of a sum.

## Summing a pointwise identity

[`ipra_sum_lin`](SumTactics.lean) reduces an equality or inequality of
bounded sums to a statement about the new terms in the induction step.
Use `using` to simplify those terms. In the following example
`shift_pairT` moves the shift to the components of the parameter pair.
The tactic keeps the earlier sums unchanged so the induction hypothesis
still applies.

```lean
example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody f g)) N (pairT x y) ≐
      ap2 (sumF f) N (pairT x y) + ap2 (sumF g) N (pairT x y) := by
  ipra_sum_lin on N using [shift_pairT]
```

### Keeping a table size fixed

When `N` is both the count and a parameter of the summand, use
[`ipra_sum_lin_fixed on N [hi]`](FixedSumTactics.lean). In the proof
below the induction varies the first `N` in `ap2 (sumF f) N N`.
Every summand still sees the final size `N`. The pointwise goal has
the original bound `hi` on its index.

```lean
example {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) (N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift N) ≐ inst2 g (var 0) (Syn.shift N))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N N ≐ ap2 (sumF g) N N := by
  ipra_sum_lin_fixed on N [hi]
  exact h.allOpen.wk.impE hi
```

Unfold the outer sums first. The tactic selects counts written exactly
as `N` in `ap2 (sumF f) N x` and `ap3 (sum2F g) N x y`. It leaves sums
inside the parameters alone. Use `with [h]` to carry a hypothesis and
`using [shift_pairT]` to simplify a shifted pair. The
[regression tests](../Checks/FixedSumTacticsTests.lean) illustrate both.

Use `ipra_sum_lin on N` when a factor or a block length such as `N * R`
should vary with the count. You can also prove an identity for a fresh
bound before specializing it. The
[kernel and image exponent sums](../Analysis/LinearAlgebra/Local/RationalLocalModuleLength.lean)
use this pattern in `kerExpSum_add_imExpSum`.

### Pulling a factor out of a sum

[`PairedSum.scaleB f`](SumLemmas.lean) uses a parameter pair `(K,x)`
to encode the summand `K * f(i,x)`. Use `PairedSum.scale_at` at one
index and `PairedSum.sum_scale f N K x` to take `K` outside the sum.
If the summand has a different encoding, `sum_scale_bounded` accepts
a pointwise proof for `i < N`. The [signed version](../Foundations/SignedSumScale.lean)
handles the four products of positive and negative parts.

When each term has its own scale and parameter, use
[`PairedSum.sum_scale2_of` or `PairedSum.sum_scale4_of`](PairedData.lean).
For example, to sum `h(i,z) = A · f(i,x) + B · g(i,y)`, supply the
pointwise identity under `i < N` to `sum_scale2_of`. The result is
`Σ h = A · Σ f + B · Σ g`. The proof handles the pairing of `(A,x)`
and `(B,y)` internally.

### Exchanging rows and columns

[`fubini`](Fubini.lean) sums a rectangle of natural numbers in either order.
When two programs describe the same rectangle with their indices reversed,
[`RectangularSums.box_transpose`](RectangularSums.lean) reduces equality of
the sums to equality of corresponding entries. This works even when the
programs use different parameters. For example, in the
[determinant argument](../AnalyticNumberTheory/GRH/Completion/TerminalNullLiftDualFlip.lean),
`box_reverse` uses the identity `branch_reverse` on each pair of positions.

### Exchanging weighted finite sums

For a rectangular array in which each row has its own parameter and
weight, [`WeightedFubini.matrix`](WeightedFubini.lean) has entry
`f(j, data(p,y)) * w(p,y)` at row `p` and column `j`.
Use `row_sum` to pull the weight out of one row. The `exchange`
theorem identifies the sum of rows with `columnFirst`, so the two
ways of evaluating the array give

```text
Σ p<N, w(p,y) * (Σ j<Q, f(j, data(p,y)))
  = Σ j<Q, Σ p<N, f(j, data(p,y)) * w(p,y).
```

Use [`transpose_rows`](WeightedRowSums.lean) for the weighted
sum of the row sums in the display above. If a different program
computes each row sum, give its pointwise identity to
`transpose_rows_at`. Use `weighted_linear` to distribute a common
weight over a linear combination of rows.

For `p < N`, [`weighted_delta`](WeightedDeltaSum.lean) evaluates
`Σ i<N, [i = p] * a * w(i)` as `a * w(p)`. Use `split_weights`
when the summand stays fixed and the weight is a linear combination.

The [weighted Mangoldt proof](../AnalyticNumberTheory/ArithmeticFunctions/Mangoldt/MangoldtFold.lean)
uses the row weight to select primes and the column index to run over integers.

## Factoring bounded products

Use [`prod_mul_of`](ProductFactors.lean) when `f(i,x) = g(i,y) b(i,z)`
for every `i < N`. The three parameters may differ. If the identity
only holds for `i < K`, with `K ≤ N`, and `f` agrees with `g` from
`K` onward, `prod_mul_prefix` gives

```
∏_{i<N} f(i,x) = (∏_{i<N} g(i,y)) (∏_{i<K} b(i,z)).
```

This also works when a factor is zero.

## Rewriting recursive expressions

[`ipra_rw`](RewriteTactics.lean) can infer the arguments of a rewrite rule.
In a goal containing products, sums and powers, matching a rule can unfold
several recursive definitions before finding its first occurrence. If a
rewrite is slow, supply its arguments to narrow the search.

```lean
ipra_rw [ratProd_succ f k x, RationalFiniteSum.sum_succ f k x] using
  [subst_rationalLE, subst_multiply, subst_power]
```

When the expressions already have the expected form, `with_reducible`
lets the tactic infer the arguments while limiting which definitions it
can unfold. The [rational AM–GM induction](../Analysis/Inequalities/Weighted/RationalAMGM.lean)
uses this form to extend a list by one entry.

```lean
with_reducible ipra_rw [ratProd_succ, RationalFiniteSum.sum_succ] using
  [subst_rationalLE, subst_multiply, subst_power]
```

If a rule needs to see through an ordinary `def`, unfold that definition
first or use the explicit arguments above with normal transparency.

## Evaluating binary primitive recursion

[`ipra_rec2`](Rec2Tactic.lean) reads the base and step programs from the
left side of an equality and applies the defining equation for a zero or
successor counter. Give the definitions and substitution lemmas that
[`ipra_eval!`](EvalTactics.lean) needs to evaluate the result.

```lean
private def seed : PTm 1 := fstT (var 0)
private def update : PTm 3 := var 1 + sndT (var 2) * var 0
private def folded (a b j : PTm n) := ap2 (rec2 seed update) j (pairT a b)

example (x y k : PTm n) :
    Γ ⊢[PRAAx] folded x y (succ k) ≐ (folded x y k + y * k) := by
  ipra_rec2 [update]
```

Use `with [h]` if the parameter is known to equal a pair. When the
counter is a variable, establish its zero or successor form first.
See the [regression tests](../Checks/Rec2TacticTests.lean) for both
equations and an example with a remaining goal.

## Evaluating a compiled program

When `queryF` is defined by `PTm.toPR`, [`ipra_eval`](EvalTactics.lean)
can instantiate its defining equation with the arguments on the left.
The [quadratic tower sign table](../Algebra/QuadraticTowerSignTable.lean)
includes this four-argument example.

```lean
theorem query_program_at (h B D A : PTm n) :
    Γ ⊢[PRAAx] PTm.app queryF ![h,B,D,A] ≐ query h B D A := by
  ipra_eval [queryF]
```

If `run` wraps the application of `outputF`, use
`ipra_eval [run, outputF]`. The tactic reads the argument order from
the application. The substitution law for the body must be available
to the simplifier.

## Projections inside substitutions

[`ipra_eval!`](EvalTactics.lean) also simplifies arguments passed to
a two- or three-variable program whose body is unknown. For example,
[`mapFamily`](../Foundations/FamilyComposition.lean) takes a pair
`(y,x)`, calls `f` with `i` and `x`, then passes its result and `y` to `g`.

```lean
theorem map_family_at (g f : PTm 2) (i y x : PTm n) :
    Γ ⊢[PRAAx] inst2 (mapFamily g f) i (pairT y x) ≐ inst2 g (inst2 f i x) y := by
  ipra_eval! [mapFamily,subst_inst2]
```

Use `with [hs]` when `hs` proves that a parameter equals a pair.
The tactic keeps the program body fixed. If you want to handle the
remaining argument equalities yourself, use `ipra_eval`. See the
[regression tests](../Checks/EvalTacticsTests.lean) for both forms.

## Layers

- [Instantiate a program at three indices and a parameter](QuaternaryTerms.lean) with `inst4`. Use `subst_inst4` under substitution and `congrInst4` for equal arguments.
- [Shift unary and binary terms under a binder](ShiftInstantiation.lean).
- **Calculus helpers & headers:** `Basic.lean`, [`Conjunction.lean`](Conjunction.lean) (`ipra_and`), `Header.lean` (`open_ipra`, `export_ipra`), `CommonLemmas.lean`, `Definitions.lean` (`toPR`, primitive recursion, sums, products, powers, factorials), `Evaluation.lean` (numeral completeness).
- **Algebraic reflection:** `Semiring.lean`, `Quotient.lean` (`Q Γ`), `Integers.lean` (`ZT`, `Groth (Q Γ)`, [substitution under a signed shift](SignedShift.lean)), [`IntegerEquality.lean`](IntegerEquality.lean) (equality on signed terms), `IntCancel.lean`, `Tactic.lean` (`ipra_ring`), [finite integer sums and signs](IntegerFiniteSums.lean), `LinearAlgebra.lean`, `PolynomialImplications.lean` (`ipra_poly`), `PolynomialInequalities.lean` (`ipra_cone`).
- **Order, arithmetic, and number-theoretic primitives:** `Monus.lean`, `Signum.lean`, `Order.lean`, [`OffsetOrder.lean`](OffsetOrder.lean), `IntOrder.lean`, [`IntegerBounds.lean`](IntegerBounds.lean), `Pairing.lean` (`isqrt`, pairing, simultaneous recursion), `Powers.lean`, `Parity.lean`, `ParityArith.lean`, `Division.lean`, `Gcd.lean`, `Bezout.lean`, `EuclidLemma.lean`, `Search.lean`, `SearchParameters.lean`, `Pigeonhole.lean`, `Permutation.lean`.
- **Bounded sums, products, and descent:** `Sums.lean`, `BoundedSums.lean`, `MultiSums.lean`, `SumLemmas.lean`, [PairedData.lean](PairedData.lean), `SumReflect.lean`, `Fubini.lean`, [`WeightedFubini.lean`](WeightedFubini.lean), `SquareLayers.lean`, `BlockSum.lean`, `BlockRepeat.lean`, `ProdLemmas.lean`, `SumOrder.lean`, [`ScaledSumOrder.lean`](ScaledSumOrder.lean), `Telescoping.lean`, `SumSplit.lean`, `SumPalindrome.lean`, `Reindex.lean`, `Descent.lean`, `DescentEx.lean`, `ClockedDescent.lean`, [`SelectedProductMargin.lean`](SelectedProductMargin.lean).
- [Compare a scaled value with a strict threshold](ScaledDescent.lean) using `ScaledDescent.descend`. The rule `ScaledDescent.weaken` removes a positive scale.
- [Bound the exponent in a comparison of powers](PowerGap.lean) with `PowerGap.exponent_le` when one base is at least twice the product of the other two.
- [Exchange successive additions modulo a positive number](DoubleCarry.lean) with `Order.double_carry`, preserving the sum of the carries and the final remainder.
- **Certificates and proof-producing tactics:** `OrderCertificates.lean` (`ipra_le`), `IntCertificates.lean` (`ipra_zle`), `CertificateAttr.lean` (`ipra_defs`), `LinearCombination.lean` (`ipra_lc`), `CertificateTactics.lean`, `CongruenceTactic.lean` (`ipra_congr_app`, `ipra_congr`), `SubstCommand.lean` (`ipra_subst`), `InductionTactic.lean` (`ipra_ind`, `ipra_qfind`, `ipra_qfind_at`), `AlgebraTactics.lean`, `BinderTactics.lean`, `EvalTactics.lean`, `InductTactics.lean`, `LogicTactics.lean`, `OrderTactics.lean`, `RewriteTactics.lean`, [`SumTactics.lean`](SumTactics.lean) (`ipra_sum_lin`), [`FixedSumTactics.lean`](FixedSumTactics.lean) (`ipra_sum_lin_fixed`).

When writing a tactic that works on iPRA derivations,
[SequentMeta](SequentMeta.lean) provides sequent recognition, term matching
and proof hints. Its callers choose which definitions to unfold and how
many conjuncts of a hypothesis to inspect.

## Catalog and guides

- [`MODULES.md`](MODULES.md) — module-by-module descriptions of all `Core` files.
- [`PATTERNS.md`](../../../PATTERNS.md) — working patterns for the ring tool, bounded sums, and signed quantities.
- [`ipra_proofs_structure`](../../../../docs/reports/ipra_proofs_structure/README.md) — narrative guide to these proof methods.
