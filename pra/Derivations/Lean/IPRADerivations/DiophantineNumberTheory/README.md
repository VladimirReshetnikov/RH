# `DiophantineNumberTheory`

Back to [`IPRADerivations/README.md`](../README.md).

This directory contains **298 Lean modules** deriving elementary, algebraic, and Diophantine number theory theorems in `Prf PRAAx` from the packets in [`pra/docs/proofs/diophantine-number-theory/`](../../../../docs/proofs/diophantine-number-theory/README.md).

For `c ≥ 1`, [write `2c−1` as four squares](FourSquaresTwice.lean) using
the witnesses for the predecessor of `2c`.

## Powers and square products

The [power identity](Coprime.lean) gives `gcd(a^k,b^k) = gcd(a,b)^k`
even when a base or the exponent vanishes. If `ab = t²`, applying it to
`a` and `t` gives `gcd(a,t)² = a gcd(a,b)`. For positive `a,b`,
[`square_pair_factors`](SquareSplit.lean) writes `a = gu²` and `b = gv²`
with `g = gcd(a,b)`. All three factors fit any common bound on `a,b`.

## Transferring a factor across a norm identity

For `t,u,m ≥ 1` with `gcd(t,u) = 1`, the [factorization](NormTransfer.lean)
of `t u b = u^m a` gives `a = ts` and `b = s u^(m−1)`. The bounds
`1 ≤ a ≤ C D^m` and `D^m ≤ t` give `1 ≤ s ≤ C`.

## Testing coprime factors

The [indicator](CoprimeFactor.lean) tests whether `a = sv` with `s,v ≥ 1` and
`gcd(s,v) = 1`. Such splittings multiply when the chosen factors
are at most `C` and both complementary factors are coprime to `C!`.

For `t ≥ 2`, `u,m ≥ 1` and `gcd(t,u) = gcd(t,h) = 1`,
[recover a coprime factor](CoprimePerturbation.lean) from `t u h = u^m b`.
The result is `b = tv` with `v ≥ 1` and `gcd(t,v) = 1`.

[Keep a valid coprime factor](CoprimeFactorChoice.lean) or
return one. For `r ≥ 1` the result lies in `[1,r]`.

[Recover a factor by taking a gcd](Divisibility/PairedDivisors.lean).
If `qr = P > 0`, `q ∣ a`, `r ∣ b` and
`ab = Pc` with `c` coprime to `P`,
`paired_divisors` gives `q = gcd(P,a)`.

## Signed division

[Euclidean division](SignedEuclidean.lean) returns a signed quotient and a natural remainder.
[Uniqueness](SignedQuotients.lean) determines both from any valid decomposition and gives the quotient
after adding a multiple of the divisor. [Integer offsets](SignedQuotientOffsets.lean) use this
translation law to enumerate indices on either side of the center.

[Short forward steps](SignedQuotientInterval.lean) keep the quotient fixed or increase it by one.
The [reflection law](SignedQuotientReflection.lean) and [signed displacement bound](SignedQuotientDisplacement.lean)
also handle backward steps. [Lattice parity](SignedLatticeParity.lean) gives two coordinate maps with
a common inverse. [Bounds in both directions](SignedLatticeBounds.lean) give [covering squares](SignedLatticeCoverage.lean)
for every pair of directions.

## Signed divisibility

[Addition](Divisibility/Signed.lean), [finite sums](Divisibility/SignedSum.lean),
[weighted products](Divisibility/SignedProducts.lean) and [signed residues](Divisibility/SignedResidue.lean) use a common
positive modulus. At any point of a PRA model, [termwise congruence](Divisibility/SignedResidueModels.lean)
at all indices named by terms below a bound gives congruence of the signed sums.
The product criterion checks only indices with a
nonzero first factor. The [degree bound](Divisibility/SignedDegree.lean) gives the least sufficient exponent for a signed jet.

[Transfer divisibility through a scaled identity](Divisibility/SignedScaling.lean).
If `Kf = z + mr` and `m > 0`, then `m ∣ f` implies `m ∣ z`.

[Find a summand failing divisibility](Divisibility/SignedSumDivisibility.lean) when a positive
modulus does not divide the sum.

[Increase the common power dividing every entry](Divisibility/SignedPowerDescent.lean)
by one step at a time in a signed recurrence.

[Transfer annihilation from a cyclic generator](Divisibility/SignedCyclicImage.lean) by multiplying
the scaled congruence by the quotient of two natural numbers.

## Main themes

- **Sums of squares and quadratic congruences:** quadratic reciprocity (`QuadraticReciprocity`, `QuadraticReciprocityGoal`), Fermat's two-squares theorem (`FermatTwoSquares`), Lagrange's four-squares theorem (`FourSquares`), Wilson's theorem and converse (`WilsonProduct`, `WilsonConverse`), linear Diophantine equations and congruences, base-expansion divisibility rules.
- **Fermat's Last Theorem (small exponents) and Pell equations:** Fermat's quartic descent (`FermatQuartic`) and small-exponent multiples (`FLTMultiples`), Brahmagupta's identity, Pell equation existence and indexing (`PellExistence`, `PellAll`, `PellIndex`).
- **Diophantine approximation & geometry of numbers:** Dirichlet's approximation theorem (`Dirichlet`), continued fractions and Khinchin/Hurwitz bounds (`CfReal`, `KhinchinK2`), Apéry irrationality fragments, the Minkowski convex-body certificate extractor (`MinkowskiCertificate`), and coprime power distinctness, multiplicative band separation, discrete base-`q` logarithms, pigeonhole power proximity, two-frequency interval-transform floors, and dilation phase windows ([`PrimePowerProximity`](PrimePowerProximity.lean)).

## Linear congruences

The [scalar solver](LinearCongruenceSolver.lean) computes a bounded representative from the Bézout candidates. Apply it to [a vector](LinearCongruenceVector.lean) with a common scalar and modulus. The [coordinate tests](LinearCongruenceCriteria.lean) use gcd divisibility. To require a solution divisible by a given factor, [include that factor in the scalar](LinearCongruenceMultiples.lean).

The necessary divisibility tests also hold when the modulus, the scalar or the required divisor is zero. For a scalar equation, use `multiple_necessary_all`. For a [packed vector](../AnalyticNumberTheory/ModularArithmetic/VectorDivisibility.lean), `vector_necessary_all` checks any prefix. The [coordinate lemmas](../AnalyticNumberTheory/ModularArithmetic/VectorScaling.lean) `scalar_solution_at` and `scalar_comparison_at` recover the congruences directly from equality of vector codes.

[Cancelling a scale factor](LinearCongruenceScale.lean) can change the modulus. If `t ≥ 1` and `g t ∣ q`, then `t x ≡ t y (mod q)` implies `x ≡ y (mod g)`. The proof of `rem_of_scaled_all` first reduces modulo `g t`, then cancels `t` from an equality of natural numbers. It also covers zero moduli.

The theorem [`exact_digit`](SignedRemainders.lean) recovers a signed quotient modulo m by reducing its numerator modulo the divisor times m before dividing exactly.

The theorem [`expansion`](QuadraticTracePairing.lean) expands the trace numerator using two exact column divisions for a symmetric integer matrix.

The theorem [`digit`](QuadraticTraceDigit.lean) computes the quadratic trace quotient modulo a divisor of the norm from two reduced vectors.

The theorem [`dual_of_split`](QuadraticTraceDual.lean) constructs the quotient of the first matrix image from a linear decomposition and the quotient of the second image.

The theorem [`z_at`](QuadraticTraceColumns.lean) computes the dual column from a signed quotient and a matrix product.

The theorem [`digit_at`](QuadraticTraceSupport.lean) derives the digit formula on two raw columns that pass both congruence tests.

The theorem [`check_congr`](QuadraticTraceCongruence.lean) transfers both quadratic support tests between columns that represent the same integers.

The theorem [`readDigit_congr`](QuadraticTraceDigitCongruence.lean) makes the trace digit independent of the natural representatives chosen for each of the four input columns.

The theorem [`recover_pair`](QuadraticTraceRecovery.lean) recovers any independent integral presentation of a pair of accepted columns.

The theorem [`check_of_split`](QuadraticTraceSufficiency.lean) deduces both column tests from a quadratic decomposition and a dual vector.

The theorem [`multiple_of_zero`](SignedMultiples.lean) constructs an exact signed quotient when the Euclidean remainder vanishes modulo a positive integer.

The theorem [`step`](QuadraticGenerator.lean) computes the two coefficients after another multiplication by β in the ring with β² = β − T.

The theorem [`nilpotent_cancel`](SignedNilpotent.lean) cancels the factor 1 − r modulo P when a power of r is divisible by P.

The theorem [`intrinsic_of_check`](QuadraticTraceIntrinsic.lean) expresses the support tests on (2a + b, b) in integral coordinates, including when the modulus is even.

The theorem [`projection_step`](QuadraticGeneratorProjection.lean) computes the error in evaluating multiplication by β at the complementary root 1 − r.

The theorem [`forward`](QuadraticGeneratorIteration.lean) propagates vanishing at the complementary root through powers of β and tracks the second coefficient modulo P.

The theorem [`kernel_closed`](QuadraticGeneratorAnnihilation.lean) characterizes the kernel of multiplication by βᵏ modulo any positive divisor P of Tᵏ by a single evaluation at the complementary root.

The theorem [`conditions_of_check`](QuadraticTraceAnnihilation.lean) deduces annihilation by the quadratic power and divisibility of both matrix images from the two support tests.

The theorem [`dualSupport_of_check`](QuadraticTraceDualTests.lean) derives the quadratic power condition and integrality against arbitrary test vectors from the support check. The converse recovers the check.

## Catalog and ledgers

- [`MODULES.md`](MODULES.md) — module catalog (230 entries).
- [`MINKOWSKI-CLAIMS.md`](../../../MINKOWSKI-CLAIMS.md) — source-claim audit for the Minkowski packet.
- [`NUMBER-THEORY-CLAIMS.md`](../../../NUMBER-THEORY-CLAIMS.md) — source-claim audit for the 106-environment number theory survey.
