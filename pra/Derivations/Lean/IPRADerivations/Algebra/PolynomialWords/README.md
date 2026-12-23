# Polynomial arithmetic on base-`p` words

Back to [Algebra](../README.md).

A word encodes coefficients as digits, with the constant coefficient first. At width `N`, multiplication discards terms of degree at least `N`. A monic polynomial of degree `d` is specified by its lower word `D < p^d`. The programs and their algebraic laws are formalized in object iPRA. The standard-model proofs below interpret their outputs in Lean.

- [Read coefficient arithmetic](MonicArithmeticReading.lean) over the residue ring. [Append a leading one](MonicWordReading.lean) to obtain a monic polynomial. [Read the divisor test](MonicDivisibilityReading.lean) in both directions over a prime field.

- [Coefficient operations](PolyOps.lean), [convolution](Convolution.lean) and [ring laws](PolyRing.lean) support [degree bounds](MonicDegree.lean). [Translation by a word](AddTranslations.lean) permutes the words of a fixed width.
- For a prime `p`, [one integer sample](NewtonGrid.lean) recovers `N` coefficients modulo `p^k` with only `v_p((N−1)!)` extra digits. [Expand in falling factorials](NewtonBasis.lean) and test the first factorial-scaled coefficient that differs. Use `N` if all tests pass. [Triangular inversion](NewtonInversion.lean) then recovers the original coefficients.
- [An adaptive comparison](PowerGrid.lean) detects coefficient disagreement modulo `p^k` at a single power of any positive base `p`. For two lists of `N` coefficients, `separate_triangular` needs `k + N(N−1)/2` digits at the point selected from both lists.
- [Evaluate weighted column sums](PowerGridFubini.lean) as the weighted sum of row evaluations. The row weights can be arbitrary natural numbers.
- [Precision for substitution](PowerGridPrecision.lean) bounds the digits needed for the factorial valuation of a degree and for another coefficient comparison.
- [Coefficient agreement](ResidueAgreement.lean) is preserved by convolution and by [each step of monic division](MonicReductionStep.lean) and [monic addition](MonicAddition.lean) when the lower modulus divides the upper one.
- [Long division](PolyDivide.lean) and [uniqueness](DivUnique.lean) give [residue arithmetic](ResidueMod.lean) and [inversion modulo an irreducible](InverseSearch.lean).
- [Divisibility](PacketDivides.lean), [transfer through a quotient](ScanTransfer.lean) and [survival through the scan](ScanSurvival.lean) prove the [degree bound for distinct irreducible factors](FactorCount.lean).
- [Reading the coefficient word](RootDegreeReading.lean) specializes the [factor bound to `X^m − 1`](CyclotomicWord.lean).
- [Power-basis products](MonicPower.lean) and [multiplication in a monic quotient](ReducedProduct.lean) give an associative product independent of excess working width.
- [Append one coefficient](MonicPrefix.lean) to a radix prefix and read the new summand in each coefficient of a reduced product.
- [Repack the lower coefficients of a monic word](MonicWordLift.lean). Each digit reduces modulo the target base. At precision one a successful search gives the original word.
- [Excluding proper divisors](IrreducibleCertificate.lean) verifies the [irreducibility test and bounded search](IrreducibleSearch.lean). [Inversion](PrimePolynomialInverse.lean) gives cancellation by a nonzero element.
- [Linear factors](FirstLayerRead.lean) give the [root count](RootCount.lean). Over a prime field, the number of roots of `X^m − 1` for positive `m` is `gcd(m, p − 1)`.
- [Quadratic irreducibility](QuadraticIrreducible.lean) follows by excluding residue roots of `X² + c`. The test works with `c` reduced modulo the base. Over a prime field, [the logarithm of −c](QuadraticLog.lean) is odd when the test excludes all roots.
- [QuadraticSign](QuadraticSign.lean) uses quadratic reciprocity and a square root of −1 to exclude roots of X²+q. [QuadraticProgression](QuadraticProgression.lean) reduces the test to a finite calculation modulo q. [NegativeSeven](NegativeSeven.lean) gives the result at an internal prime in the classes 5, 13 or 17 modulo 28.
- [Weighted binomials](WeightedBinomial.lean) encode X^D − pu and show that the low coefficients vanish modulo p. [Double negation](DivUnique.lean) recovers every word within its width.
- [Binomial reduction](BinomialReduction.lean) computes the [defining monic remainder](MonicRemainder.lean). [Projection to a smaller modulus](MonicProjection.lean) preserves [products](MonicProjectionProduct.lean) and kills the constant of the [signed binomial](BinomialProjection.lean) in characteristic p.

The programs use the [Riemann packet arithmetic](../../AnalyticNumberTheory/Riemann/README.md#packet-arithmetic). These files retain the packet proofs’ namespace `LeanProofs.IPRA.AnalyticNumberTheory.GRH` for existing callers. They import no modules from the GRH proof.

[QuadraticNumeral](QuadraticNumeral.lean) turns a nonsquare in `ZMod p` into an iPRA derivation excluding roots of the corresponding quadratic for a fixed positive modulus.

See the [algebra catalog](../MODULES.md) for individual lemmas.
- [QuadraticCharacterRoot](QuadraticCharacterRoot.lean) excludes roots of `X² + d` modulo `p` for distinct primes with `d ≡ 7 mod 8` and negative character of `p` modulo `d`.
- [RootlessNonresidue](RootlessNonresidue.lean) treats primes p ≡ 3 (mod 4), where X²+c is rootless when c is a nonzero square, and joins the two cases: for a prime q ≡ 3 (mod 4) and every odd prime p ≠ q that is a nonsquare modulo q, X²+q has no root modulo p (`noRoot_of_nonresidue`). The forms on residue classes are `noRoot_of_class`, `noRoot_progression_three`, and the instances for q = 3 and q = 7.
- [QuadraticSplitting](QuadraticSplitting.lean) proves (−q/p) = (p/q) for a prime q ≡ 3 (mod 4) and an odd prime p ≠ q as `signBit p ((p−1)q) = signBit q p` (`neg_sign_reciprocal`), from multiplicativity of the sign bit (`sign_mul_zz`, `sign_mul_zo`, `sign_mul_oz`, `sign_mul_oo`). If p is a square modulo q some x < p has p ∣ x² + q (`root_of_residue`), and a rootless X²+q forces p to be a nonsquare modulo q (`nonresidue_of_noRoot`).
- [NumeralSplitting](NumeralSplitting.lean) states the same law for a numeral prime q with q % 4 = 3, where primality and the two parities of q are no longer hypotheses (`numeral_class_three`, `neg_sign_numeral`, `noRoot_numeral_nonresidue`, `root_numeral_residue`), and instantiates it at q = 9239 (`nat_prime_9239`, `noRoot_9239`, `root_9239`).
- [Quotient unit counts](QuotientUnits.lean) define the general monic-quotient unit counter `units p N H` (matching `SpreadSplit.Green.units` with zero `GRH/` imports) and prove `1 ≤ units p N H ≤ p^N` on any monic quotient and `units p N H ≐ p^N − 1` on irreducible quotients (`field_units`).
- [Polynomial Chinese Remainder Theorem](ChineseRemainder.lean) proves unital `WordField.mul`-homomorphism laws for factor projections, two-sided Bézout CRT reconstruction `polyCRT`, invertibility factorization `hasInverse_polyCRT`, coprime unit-count multiplicativity `units p N H ≐ units p d D * units p e E` (`units_coprime_product`), and automatic irreducible-factor peeling `units p N H ≐ (p^d − 1) * units p e E` (`units_irreducible_factor`).
- [Squarefree monic quotient unit divisibility](SquarefreeUnits.lean) proves Boolean reflection for squarefree monic polynomials (`polySquarefreeBit_of_squarefree`, `squarefree_of_polySquarefreeBit`), cofactor squarefreeness and coprimality (`squarefree_factor_right`, `squarefree_factor_coprime`), least-degree irreducible factor extraction (`least_irreducible_factor`), strong degree-induction divisibility `units p N H ∣ qFactorial p N` (`squarefree_units_dvd_qFactorial`, `squarefree_units_mul_quo`), and `s`-tuple factorization into `pw (qFactorial p N) s` (`squarefree_tuple_units_mul_quo`).
