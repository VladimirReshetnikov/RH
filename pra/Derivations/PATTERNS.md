# Proof methods and working patterns in `IPRADerivations`

Back to [Derivations README](README.md). For an architectural narrative with worked examples, see [`pra/docs/reports/ipra_proofs_structure/`](../docs/reports/ipra_proofs_structure/README.md).

## Schemas

Some theorems are *schemas*. One Lean theorem then gives an iPRA theorem for
each matrix size `k`, exponent `k` or primitive recursive symbol `f`. Inside each
such iPRA theorem every number variable is a variable of the formula. In the
`Core/Sums` theorems the bound `n` is such a variable, and the derivation uses
the induction axiom of `PRAAx`.

## How the ring tool yields iPRA derivations

Provable equality under `Γ` is a congruence for `+` and `*`, and the semiring
laws are derivable. So the quotient `Q Γ` is a commutative semiring, and
`Q.exact` turns an equality of classes back into a derivation. Integers are
encoded as pairs `(p, q)` standing for `p − q`. The integer equation
`(p, q) = (p', q')` is the quantifier-free formula `p + q' ≐ p' + q`, and
products and sums of pairs are the usual polynomial formulas. Thus an integer
identity such as Heron's formula is a single iPRA equation between explicit
natural-number terms. To derive it, the pairs are evaluated in the ring of
differences of `Q Γ`, where Mathlib's `ring` proves the identity. Cancellation,
derived in iPRA, makes the evaluation injective. Mathlib is used only in the
metatheory, to find and check the derivation. The object-level proof uses only
the axioms `PRAAx`.

For larger identities, such as those of linear algebra, the term operations
(`Mat.det`, `Mat.adj`, `Vec.cross`, …) are shown once to evaluate to Mathlib's
`Matrix.det`, `Matrix.adjugate`, `crossProduct` and so on. An identity is then
proved over an arbitrary commutative ring, for instance by `Matrix.mul_adjugate`,
and read back as an iPRA derivation. This is how a single Lean theorem gives
iPRA theorems for matrices of every size.

## Assembling conjunctions

Import [`Core.Conjunction`](Lean/IPRADerivations/Core/Conjunction.lean)
when the proofs of the conjuncts are already in scope. For a goal
`Γ ⊢[PRAAx] A ⋏ B ⋏ C`, use `exact ipra_and [ha, hb, hc]`.
The list associates to the right. Each entry supplies a single proof, so
a grouped conjunct can itself be a list. For `Γ ⊢[PRAAx] (A ⋏ B) ⋏ C ⋏ D`,
the [regression test](Lean/IPRADerivations/Checks/LogicTacticsTests.lean)
leaves just `C` to prove.

```lean
  refine ipra_and [ipra_and [ha, hb], ?_, hd]
  exact hc
```

Use `ipra_split` from [`Core.LogicTactics`](Lean/IPRADerivations/Core/LogicTactics.lean)
to work on the conjuncts as separate goals.

## Chaining signed equalities

For proofs `h₁` of `ZT.eq u v` and `h₂` of `ZT.eq v w` in the same context,
use `ZT.eq_trans h₁ h₂` from [`Core.IntegerEquality`](Lean/IPRADerivations/Core/IntegerEquality.lean).
The intermediate signed term has two components, so the cross sums in the
underlying natural equalities may have different middle terms.
`ZT.eq_symm` reverses a signed equality. Use `ZT.ofNat_congr` to lift an
equality of natural terms and `ZT.ofNat_inj` to recover it.
The [determinant valuation product rule](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalDeterminantValuation.lean)
uses `ZT.eq_trans` to combine congruence with the valuation of a product.

## Comparing Gaussian matrix entries

For a matrix equality built from `matAdd`, `matSub` and `matScale`, first
introduce the row and column bounds. Then
[`ipra_matrix_entry hi hj`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixEntryTactic.lean)
applies the lookup rules on both sides. Prove the resulting scalar identity
separately, as in `step_right_simplify` in the
[Hermitian Newton step](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianHermitianNewton.lean).

```lean
  unfold same row
  ipra_enter [hi,hj] using [subst_matSub,subst_matAdd,subst_matScale,subst_qtwo]
  ipra_matrix_entry hi hj
  exact scalar_step1 _ _ _ _ _
```

## Moving between local and global indices

Use [`Core/OffsetOrder`](Lean/IPRADerivations/Core/OffsetOrder.lean) when a block of
length `m` starts at offset `r` in a larger interval of length `M`. Given
`hi : Γ ⊢[PRAAx] lt i m` and `hm : Γ ⊢[PRAAx] le (r + m) M`, the global index
is in range by

```lean
  have hi' : Γ ⊢[PRAAx] lt (r + i) M :=
    lt_of_lt_of_le (Order.add_lt_add_left r hi) hm
```

In the other direction, `Order.monus_lt_of_le_of_lt_add hlo hhi` turns
`r ≤ j` and `j < r + m` into `j ∸ r < m`. If the index already has the form
`r + i`, use `add_monus' i r` to recover `i`. See
[`matEq_nested_subMat` and `matEq_matAdd_hcat`](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalDefect.lean)
for both directions under row and column binders.

## Working patterns for finite sums and signed quantities

Most packet theorems reduce to statements about bounded sums `ap2 (sumF body) N x`, where `body : PTm 2` has the
summation index as variable `0` and one parameter as variable `1`, and `inst2 body i x` is its value. The rules below
are the ones that recur; each is a derived iPRA theorem, not a metatheoretic shortcut.

| Step | Lemma | Module |
|---|---|---|
| Recursion | `sum_zero`, `sum_succ'` | [`Core/Definitions`](Lean/IPRADerivations/Core/Definitions.lean), [`Core/BoundedSums`](Lean/IPRADerivations/Core/BoundedSums.lean) |
| Equal summands below the bound, possibly with different parameters | `sum_congr_bounded` | [`Core/SumLemmas`](Lean/IPRADerivations/Core/SumLemmas.lean) |
| Vanishing summands | `sum_zero_of_bounded` | [`Core/BoundedSums`](Lean/IPRADerivations/Core/BoundedSums.lean) |
| Sum of two bodies | `sum_add` (`addBody`), `sum_add2`, `sum_mix` (separate parameters) | [`Core/SumLemmas`](Lean/IPRADerivations/Core/SumLemmas.lean), [`AnalyticNumberTheory/ArithmeticFunctions/Mangoldt/FactorialLambda`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Mangoldt/FactorialLambda.lean), [`Foundations/SignedSums`](Lean/IPRADerivations/Foundations/SignedSums.lean) |
| A factor that does not depend on the index | `sum_scale`, `sum_const_mul` | [`Probability/Independence`](Lean/IPRADerivations/Probability/Independence.lean), [`Probability/Lotus`](Lean/IPRADerivations/Probability/Lotus.lean) |
| Termwise inequality, a summand below the sum | `sum_le`, `term_le_sum` | [`Analysis/RationalArithmetic/Powers/PowerSums`](Lean/IPRADerivations/Analysis/RationalArithmetic/Powers/PowerSums.lean), [`Core/SumLemmas`](Lean/IPRADerivations/Core/SumLemmas.lean) |
| Compare `a * f(i,x) ≤ b * g(i,y)` below `N` | `sum_scaled_le_scaled`, or `sum_le_scaled_sum` for an unscaled left side | [`Core/ScaledSumOrder`](Lean/IPRADerivations/Core/ScaledSumOrder.lean) |
| Sum the uniform bound `a * f(i,x) ≤ L` to obtain `a * ∑ f ≤ N * L` | `sum_scaled_le_uniform_bound` | [`Core/ScaledSumOrder`](Lean/IPRADerivations/Core/ScaledSumOrder.lean) |
| Splitting the range, dropping a vanishing tail | `sum_split`, `sum_ext` | [`Core/SumSplit`](Lean/IPRADerivations/Core/SumSplit.lean), [`AnalyticNumberTheory/ArithmeticFunctions/Mobius/MobiusBounds`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Mobius/MobiusBounds.lean) |
| Selecting one index | `sum_delta` | [`Core/Fubini`](Lean/IPRADerivations/Core/Fubini.lean) |
| Exchanging two sums | `fubini` (bodies `rowB`, `colB`, `oB`, `pB` of a three-variable body) | [`Core/Fubini`](Lean/IPRADerivations/Core/Fubini.lean) |
| Double sums | `dsum`, `dsum_rows`, `dsum_add`, `sum_mul_sum`, `dsum_le`, `dsum_scale` | [`Probability/Independence`](Lean/IPRADerivations/Probability/Independence.lean), [`Probability/SymmetrizedMoments`](Lean/IPRADerivations/Probability/SymmetrizedMoments.lean), [`Foundations/DoubleSumScale`](Lean/IPRADerivations/Foundations/DoubleSumScale.lean) |
| Reindexing the multiples of `p`, counting them | `reindex_eq`, `count_multiples` | [`AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/SumReindex`](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/SumReindex.lean), [`AnalyticNumberTheory/ArithmeticFunctions/Totient/Totient`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Totient/Totient.lean) |
| Divisor sums as Dirichlet convolutions | `conv`, `cv_at`, `conv_comm`, `conv_assoc`, `pt_n` (Möbius inversion) | [`AnalyticNumberTheory/ArithmeticFunctions/Convolution/DirichletLeibniz`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Convolution/DirichletLeibniz.lean), [`AnalyticNumberTheory/ArithmeticFunctions/Convolution/DivisorSwapP`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Convolution/DivisorSwapP.lean), [`AnalyticNumberTheory/ArithmeticFunctions/Convolution/ConvolutionAssoc`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Convolution/ConvolutionAssoc.lean), [`AnalyticNumberTheory/ArithmeticFunctions/Mobius/MobiusSummatory`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Mobius/MobiusSummatory.lean) |
| Bounds by a constant; a sum whose term at `0` vanishes | `sum_le_const`, `sum_le_pos_const`, `sum_le_params` (different parameters) | [`Foundations/AuxiliaryEnvelope`](Lean/IPRADerivations/Foundations/AuxiliaryEnvelope.lean), [`Foundations/SumPositive`](Lean/IPRADerivations/Foundations/SumPositive.lean), [`Core/SumOrder`](Lean/IPRADerivations/Core/SumOrder.lean) |
| Reindexing with an inequality | `reindex_le`: `Σ_{m<N} [p ∣ m] h(m/p) ≤ Σ_{k<N} h(k)` | [`AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/SumReindex`](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/SumReindex.lean) |
| Counting lattice points of a row | `ind_eq`, `row_count`: `Σ_{b<N} [(a+1)(b+1) ≤ F] = ⌊F/(a+1)⌋` for `N ≥ ⌊F/(a+1)⌋` | [`AnalyticNumberTheory/ArithmeticFunctions/DivisorSums/DivisorHyperbola`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/DivisorSums/DivisorHyperbola.lean) |
| Products: two bodies, powers of a constant, one selected index, congruent bodies | `prod_mul`, `prod_pw_of`, `prod_delta`, `prod_congr_mod` | [`AnalyticNumberTheory/Robin/LcmBridge/LcmBridgeExact`](Lean/IPRADerivations/AnalyticNumberTheory/Robin/LcmBridge/LcmBridgeExact.lean), [`Foundations/ProductPowers`](Lean/IPRADerivations/Foundations/ProductPowers.lean), [`DiophantineNumberTheory/ModularCertificate`](Lean/IPRADerivations/DiophantineNumberTheory/ModularCertificate.lean) |
| Permutations and involutions of the index set | `sum_perm`, `prod_perm`, `pair_count`, `pair_prod` | [`AnalyticNumberTheory/ArithmeticFunctions/Totient/Totatives`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Totient/Totatives.lean), [`Core/Permutation`](Lean/IPRADerivations/Core/Permutation.lean), [`Foundations/InvolutionPairing`](Lean/IPRADerivations/Foundations/InvolutionPairing.lean) |
| Numerals: order, products, primality by a trial-division certificate | `num_le`, `num_lt`, `num_mul`, `prime_num` | [`Foundations/NumeralPrimes`](Lean/IPRADerivations/Foundations/NumeralPrimes.lean) |
| Divisibility by comparing valuations at every prime (no product is split) | `dvd_of_val_le`, `val_PE`, `pri_dvd`, `cb_dvd` | [`AnalyticNumberTheory/ArithmeticFunctions/Factorization/BinomialLcm`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/BinomialLcm.lean), [`AnalyticNumberTheory/Primes/Counting/PrimorialUpper`](Lean/IPRADerivations/AnalyticNumberTheory/Primes/Counting/PrimorialUpper.lean), [`AnalyticNumberTheory/Primes/Bertrand/BertrandFactor`](Lean/IPRADerivations/AnalyticNumberTheory/Primes/Bertrand/BertrandFactor.lean) |

For an equality or inequality of sums, [`ipra_sum_lin on N [hi]`](Lean/IPRADerivations/Core/SumTactics.lean)
reduces the induction step to a comparison of summands at an index below `N`.
If `N` also fixes the size of a table read by each summand, unfold the outer
sums and use [`ipra_sum_lin_fixed on N [hi]`](Lean/IPRADerivations/Core/FixedSumTactics.lean).
In `ap2 (sumF f) N (pairT N x)`, this varies the sum count and keeps
`pairT N x` fixed. The [examples](Lean/IPRADerivations/Checks/FixedSumTacticsTests.lean) include sums with two parameters.

In `sum_scaled_le_scaled`, either scale factor may be zero. Supply the
pointwise proof under the bounded binder. For a sum of two upper bounds, use
[`sum_scaled_le_weighted_pair`](Lean/IPRADerivations/Core/SumOrder.lean).
The [concentration proofs](Lean/IPRADerivations/Probability/IndependentConcentrationAndNetSelection.lean)
use `ipra_enter_only` in `popoviciu_variance_bound` to preserve the terms for
ring reasoning, and the uniform rule in `scaled_union_bound`.

For signed representatives `represents x ux Dx` and `represents y uy Dy`,
[`zle_of_rationalLE_repr`](Lean/IPRADerivations/Analysis/RationalArithmetic/Representations/RationalRepresentationOrder.lean)
turns `rationalLE x y` into the signed comparison `Dy * ux ≤ Dx * uy`.
Use `zt_eq_of_rationalEq_repr` for equality with the same representatives.

The same few techniques carry these rules through a proof:

- **Equations and inequalities by certificate.** An equation between natural terms is derived by
  `ipra_ring`, or by `ipra_lc e` for a linear combination `e` of hypotheses `natEq h`, `ZT.toZ_eq h`
  ([`Core/LinearCombination`](Lean/IPRADerivations/Core/LinearCombination.lean)). An inequality is derived
  by `ipra_le z`, where `z` is a combination of slacks `sl h` of derived inequalities
  ([`Core/OrderCertificates`](Lean/IPRADerivations/Core/OrderCertificates.lean)). Integer terms (`ZT`, pairs read as differences) use `ZT.derive`,
  `ZT.toZ_eq` and the order certificates of [`Core/IntCertificates`](Lean/IPRADerivations/Core/IntCertificates.lean)
  (`ipra_zle z with e`, `ipra_absurd z with e` of
  [`Core/CertificateTactics`](Lean/IPRADerivations/Core/CertificateTactics.lean)). A module tags its own definitions with
  `attribute [local ipra_defs]` and these tactics see through them.
- **Congruence in arguments.** Use `ipra_congr_app f [ha, hb]` to derive `f a b ≐ f a' b'` from
  `ha : Γ ⊢ a ≐ a'` and `hb : Γ ⊢ b ≐ b'`. Use `.eqRefl b` for an unchanged argument and
  `using [subst_f]` if the substitution lemma is missing from the simp set. For a repeated
  argument, write the template explicitly, as in `ipra_congr (f (var 0) (var 0)) with [ha]`.
  Both tactics are in [`Core/CongruenceTactic`](Lean/IPRADerivations/Core/CongruenceTactic.lean).
- **Basic facts once.** Positivity, cancellation, `monus a b ≤ a`, congruence of pairing and of the equality test
  and similar facts are in the namespace `Common`
  ([`Core/CommonLemmas`](Lean/IPRADerivations/Core/CommonLemmas.lean)); a module-local name for one of them is an `alias`.
- **Algebra over opaque terms.** A ring or order step is stated once for arbitrary terms and then instantiated, as
  `col_alg` in [`AnalyticNumberTheory/Sieve/QuadraticForms/SieveInversion`](Lean/IPRADerivations/AnalyticNumberTheory/Sieve/QuadraticForms/SieveInversion.lean) or `one_fold` in
  [`AnalyticNumberTheory/Sieve/Counting/SieveCount`](Lean/IPRADerivations/AnalyticNumberTheory/Sieve/Counting/SieveCount.lean). The certificate then does not depend on how the simplifier
  rewrites the concrete summands.
- **Pointwise lemma first, binder second.** The summand identity is proved for arbitrary terms in an arbitrary
  context. Under the binder of `sum_congr_bounded` or `sum_scale` it is applied after `simp only [shift_pairT]`;
  a hypothesis `h` of the outer context is carried along as `(shift_pos h).wk` or as `h.shift` followed by
  `simpa [Fm.shift, Syn.shift]`.
- **Strong induction.** iPRA has induction for quantifier-free formulas only, so the hypothesis "for all `i < N`" is
  written as an equation `Σ_{i<N} v(i, x) = 0` for a violation term `v` that vanishes exactly when the claim holds;
  `strong_ind` ([`Foundations/StrongInduction`](Lean/IPRADerivations/Foundations/StrongInduction.lean)) concludes `v(N, x) = 0` from a step proved in every context, and
  `sum_zero_elim` recovers the hypothesis at an `i < N`. For a claim `a ≤ b` the term is `a ∸ b`; a side condition on the
  parameter is a 0/1 factor of the term (`vB` in [`AnalyticNumberTheory/Sieve/Weights/SieveWeightBound`](Lean/IPRADerivations/AnalyticNumberTheory/Sieve/Weights/SieveWeightBound.lean)).
- **Several parameters.** A body has one parameter, so several are packed with `pairT`. Each body gets a syntactic
  lemma for `inst2` and an `_at` lemma at an explicit pair, proved with `fst_pair`, `snd_pair`, `congrFst` and
  `congrSnd`.
- **Signed quantities.** A signed coefficient is a pair of natural bodies, as `μ⁺`, `μ⁻` in
  [`AnalyticNumberTheory/ArithmeticFunctions/Mobius/Mobius`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Mobius/Mobius.lean); a statement `A = B` becomes `A⁺ + B⁻ = B⁺ + A⁻`. For bounded sums of
  signed bodies, [`Foundations/SignedSums`](Lean/IPRADerivations/Foundations/SignedSums.lean) gives the rules as ring equations between evaluations
  (`ZB.toZ_sum_congr`, `toZ_sum_add`, `sum_zle`, `ZB3.toZ_fubini`).
- **Rational statements.** Denominators are cleared, so `|C − X/(q l)| ≤ 1` is the pair `q l C ≤ X + q l`,
  `X ≤ q l C + q l` ([`AnalyticNumberTheory/Sieve/Counting/SieveCount`](Lean/IPRADerivations/AnalyticNumberTheory/Sieve/Counting/SieveCount.lean)).
- **Bounded search and decidable conditions.** A bounded existential is a primitive recursive bit with its witness
  (`exB`, `wit`, `ex_cases`, `ex_elim`, `ex_least`, `ex_none` in [`Foundations/BoundedReflection`](Lean/IPRADerivations/Foundations/BoundedReflection.lean)), and a
  bounded formula compiles to a bit with a closed correctness proof (`BFm`, `bitF`, `boolean_reflection_closed` in
  [`Foundations/BoundedSyntax`](Lean/IPRADerivations/Foundations/BoundedSyntax.lean)). A decidable side condition can also be multiplied in as a 0/1 factor
  (`eqb s t`, `sg d`), so that a summand identity holds at every index.

## Checks that a single-module build cannot perform

A module that compiles alone can still break the library. Two checks are kept in [`tools/`](tools/):

- [`tools/name_clash.py`](tools/name_clash.py) lists fully qualified names declared in more than one module. Each of the two modules compiles, but no file can import both, so the umbrella `IPRADerivations.lean` and the axiom audit `Checks/Axioms.lean` stop loading ("environment already contains ..."). Run it before pushing a new module, and give each module its own namespace rather than adding short names to `LeanProofs.IPRA`.
- [`tools/links.py`](tools/links.py) lists links of `GRH-CLAIMS.md` and of the `MODULES.md` catalogs whose target file no longer exists, resolves them through git's rename history, and with `--apply` re-points them and moves stale catalog rows to the catalog of the module's new directory.

Both take the repository root as argument and are text scans; their docstrings say what they do not see.
