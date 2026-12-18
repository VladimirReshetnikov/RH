# Work on the plan since the report was last rebuilt

Back to [`README.md`](README.md).

The plan for the ordinary Riemann hypothesis and the state of the library on each
of its steps are the last thirteen sections of [`report.pdf`](report.pdf). This
file takes what is done after a rebuild of the report: one section per result,
newest last, with links to the Lean modules. At the next rebuild the sections
here are folded into the report and removed from this file.

How to write an entry:

- Say what the theorem assumes and what it concludes, and what remains an input.
- Link modules relative to this directory, for example
  `../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/<Module>.lean`.
- Put test programs in [`tests/`](tests/) and name them here. Run them from this
  directory: `python3 -B tests/<name>.py -v`.
- `Prf PRAAx [] RiemannIPRA.RH` is not proved. An entry that closes part of a
  step says which part, and what of the step is still open.

## Summing in an extension before taking scalar coordinates

The [extended comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaExtendedJet.lean) gives another sufficient
condition for the same determinant comparison. For a fixed degree,
let A be the base exponent. Extend coefficients by f. The required
sum identity is

    f(A) = Σ wᵢ Bᵢ.

The individual Bᵢ may lie outside the image of f. A linear map π
must send each Bᵢ to the specified row of the Fourier calculation
over the full residue field. Writing P for projection to width I,
the coefficient compatibility is Pπf = P. The
[weighted sum lemma](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ReductionComposite.lean) applies this equality
on the sum. The [network projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaExtendedProjection.lean)
then uses the existing Fourier calculation. This avoids the
individual scalar lifts discussed in the section on keeping the
coefficient field.

The [cleared exponential](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ExponentialMap.lean) commutes with f at
fixed modulus. The [source calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SourceMap.lean) uses the
image of X and keeps the original ramification degree D. After
multiplication by the degree factor, a [left inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSourceRetraction.lean)
on normalized coefficients returns the product to the base.
It need not preserve products.

The sum identity, compatible maps, field rows and base support
conditions still need witnesses. The equality with the global
coefficients and their integrality are also inputs. Neither
ordinary determinant estimate follows from the projection alone.

## The period-five projection at three

[quartic_projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticProjection.lean) derives the projected
coupling at 3 in the embedded calculus. Let q ≥ 2 be a multiple
of 3, take 1 ≤ I ≤ 8 and give distinct labels modulo 5 satisfying
the routing congruences and a routing permutation. Two coefficient
identities remain hypotheses, with f the computed extension.

* The image of the base exponent is the weighted sum in degree 32.
* Modulo 3, each lifted row agrees with its prescribed Fourier
  series at the full width 32, using the image of the edge table.

The theorem computes the matrix, the weights, the extension of
the edge table and the linear map back to width I. It needs no
separate comparison of individual rows in the smaller algebra.

### Computing the root

[Adjoin a shifted square root](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/DoubleEmbedding.lean) twice. In the
[degree-32 algebra](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/QuarticEmbedding.lean) the [base parameter](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/QuarticParameter.lean)
is X = Y² + 1 with Y = Z² + 1. For q = 3ᵏ and 2X⁸ = −3,
[quartic_three_fifth](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticThree.lean) computes the normalized W
for every k ≥ 1. The [first correction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FifthTrace.lean) gives a
square root of 5 and hence a trace a with a² + a = 1. The
[second correction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FifthDiscriminant.lean) gives b² = a² − 4.
Then W = (a + b)/2 satisfies W⁵ = 1, the sum through W⁴ vanishes
and 1 − W has a [computed inverse](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FifthWitness.lean).
[Prime-period separation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PrimeRootSeparation.lean) gives the other
three inverses in the sense of separation from 1. At k = 1
[the Fourier matrix](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticRoutes.lean) therefore gives the Gram
identities even though the algebra contains nilpotents.

### Returning to the base

[Expand each routed atom](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearAtom.lean) as a list of occurrences
before applying the linear map. This gives [the network identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearNetwork.lean)
after summing. [Extend the coefficient table](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ResidueReturn.lean) by f
and use [linear_projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLinearProjection.lean) to read the sum.
The [linear observation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LinearResidue.lean) into characteristic p
annihilates multiples of p. This gives [linearity on residues](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LinearResidue.lean)
and [a return map](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SplitResidue.lean) from a split extension.
[quartic_return](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/QuarticReturn.lean) uses the two even projections
in reverse order and reduces the answer to the requested prefix.

[quartic_three.py](tests/quartic_three.py) uses the Z power basis
and independently checks the root, the four gap inverses and rank
32 modulo 3 at k = 1, 2 and 8. At k = 8 it contracts the Fourier
forms before taking coordinates and checks all 35 degree-four
reads against [four_site.py](tests/four_site.py). The read includes
the factor (−2)⁴ because X⁸ = −3/2.

These finite checks do not supply the two coefficient identities
in iPRA. The global source comparison, integrality and support
conditions, uniform construction at other places and both
determinant estimates remain open.

## One table for all lifted rows at three

[quartic_resolution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticResolution.lean) uses the period-five
root in degree 32 at q = 3ᵏ for k ≥ 1. It constructs the lifted
Fourier matrix and evaluates a [Taylor program](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MatrixGapReduction.lean) at
each row. For the inert gaps, the caller now checks one list of
d+1 coefficients, independent of the number of sites and rows.
Its reduction must equal the [inert series](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/QuadraticFrobenius.lean) for
the supplied C and X. This replaces the hypothesis about every
projected row for this particular program.

[Reduce the packed monic relation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteAlgebra/Monic/ProductReduction.lean) along with
the coefficients. At full width the resulting [homomorphism](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PackedMonicProjection.lean)
preserves multiplication. The proof uses [convolution agreement](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/ResidueAgreement.lean)
before monic division. This carries the [separated powers](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MapSeparation.lean)
and the [copied Fourier entries](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MapFourier.lean) to the same algebra.
The [residue matrix](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFullFourier.lean) consequently uses the actual
image of the lifted root. Transport of [linear forms](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MapLinearForm.lean)
and [Taylor sums](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MapTaylor.lean) gives the [row evaluation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MatrixGapReduction.lean)
using the [unchanged variable addresses](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MonicMatrixProjection.lean).

[full_resolution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaFullResolution.lean) sums the resulting rows before
applying the return map. The [returned table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaReturnedTable.lean)
is computed from the full inert table. No individual edge
coefficient needs a preimage in the base algebra.

The univariate coefficient test and the equality of the entire
weighted sum with the embedded base exponent remain hypotheses.
The theorem also assumes distinct labels, compatible routes,
1 ≤ I ≤ 8 and d < 3ᵀ. It does not identify the result with
a global source or supply either ordinary determinant bound.

## The four-site coefficient calculation at three

The [coefficient test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeTable.lean) now holds for the
[explicit slope program](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeCoefficients.lean) in the degree-32
extension. The proof [lifts the table](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ProjectedTable.lean) through the
[residue embedding](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaResidueEmbedding.lean). For this choice of
coefficients no univariate table identity remains to check.

[three_network](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeNetwork.lean) uses the four primitive labels
of period five. For any r and 1 ≤ d < 3ʳ it computes both the edge
table and an exponent in the base algebra. The
[precision comparison](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/GapPrecision.lean) lets one r work over
the whole range. The [return map](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaReturnProjection.lean) acts on
the sum of the rows **before** exponentiation. Thus the
[projected network](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaObservedNetwork.lean) needs no preassigned
base exponent. This does not prove the lift of an independently
specified exponent agrees with the original sum, as required
in the earlier [quartic resolution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaQuarticResolution.lean).

For any prefactor, [three_read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeRead.lean) computes each
coordinate for every word of the given degree in a generated
model. [threeSource](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeComparison.lean) still asks for integrality
of 3^(2d) times each prescribed coefficient at three. In positive
degree it also asks for one choice of parameters and prefactor
that gives the prescribed normalized vector for every word.
These are conditions on the actual global coefficients.

[three_product_floor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeFloor.lean) applies the comparison at the
trace height of the changed row. It takes 2r ≤ J+1, the degree
cutoff, the source above, the column and budget conditions and
the numerical tariff. It supplies a lower bound for the valuation
of one product. Construction of the common family, the other
local estimates and the determinant bounds at N and 2N remain
open.

## The four-site exponent in the base algebra

[three_exponent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeExponent.lean) identifies the exponent in
[threeResult](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeNetwork.lean) for every positive degree. It equals
a term computed in the base algebra without choosing either
auxiliary quadratic extension. The equality holds at full
precision, before reducing modulo 3. The other component of
[threeResult](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeNetwork.lean), the edge table, still uses the
extension.

Here is the calculation for a general period m ≥ 2. Replace the
auxiliary root Z by a symbol X with Xᵐ = 1. At a fixed copy c,
[specialize row one](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FourierSpecialize.lean) by evaluating X at Zʰ.
This gives row h of the target matrix. The same
[evaluation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicPoint.lean) transports [every power of the
form](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicPowerTrace.lean). For each word address, summing the m
evaluations of the resulting polynomial gives m times its
[constant coefficient](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CharacterTrace.lean). This uses the
separation of the powers of Z and requires no division by m.

[cyclic_descent](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicPowerTrace.lean) gives a base table for each
sum of powers. [Exchange the sums](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TaylorTrace.lean) over the
Fourier points and the Taylor indices to [descend a copy](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicTaylor.lean).
Then [regroup the rows](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SumStrides.lean) by their copy index and
apply the common weight once. [cyclic_weighted](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicWeighted.lean)
proves that the lift of this explicit table is the full weighted
sum. [observed_trace](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicWeighted.lean) proves that the earlier
linear return recovers this same table.

[threeSource](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeComparison.lean) now asks for S and W in positive
degree, with no auxiliary s or t. The integrality and normalized
equality with the prescribed global coefficients are still open.
The calculation does not establish the column bounds or numerical
tariff, nor the two determinant estimates for ordinary RH.

[Independent checks](tests/quartic_three.py) compare cyclic
convolution with direct Horner evaluation for a sample polynomial
of degree eight, at precision 3, 9 and 6561, with 0, 1 and 3 copies.
All four primitive fifth roots give the same result. Repeating the
point 1 instead would give the wrong trace already for X.

## Clearing the Taylor coefficients of a quadratic correction

For a table of signed integers A and a signed integer h, form the
[rational coefficient](../../../Derivations/Lean/IPRADerivations/Analysis/Exponential/FiniteSeries/RationalQuadraticExponential.lean) of degree d in
the product of the Taylor series with derivatives A and exp(h Z²/p).
With i = d − 2j, the summand is

    (Aᵢ / i!) (hʲ / (pʲ j!)),     0 ≤ j ≤ floor(d/2).

The [factorial bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalFactorialIntegral.lean) clears an ordinary
Taylor denominator. The quadratic term requires care even in degree
two, where exp(Z²/3) has coefficient 1/3. Each [signed summand](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalQuadraticFactorialTerms.lean)
becomes integral after multiplication by F = p^floor(d/2) d!.
This bound is closed under [products](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalQuadraticFactorialProduct.lean)
and [Cauchy sums](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalQuadraticFactorialSeries.lean). At odd primes the
[digit sum identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalQuadraticFactorial.lean) gives vₚ(F) ≤ d,
so p^d also clears the coefficient.

There are two ways to compute a representative modulo p^k.

* Given a representative of a·y for a positive a with vₚ(a) ≤ d,
  [remove the common power](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ClearingResidue.lean) over the
  natural numbers. [Invert the prime-free cofactor](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/PrimeDivisibility/FactorClearing.lean)
  to recover p^d·y for k ≥ 1. This works even if p^k divides a.
  [Normalize the vector](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaDerivativeTarget.lean) obtained by multiplying
  this representative by X^d. At three, [the derivative criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeDerivatives.lean)
  uses a = F.
* For the displayed coefficient, [split the scaling](../../../Derivations/Lean/IPRADerivations/Analysis/Exponential/FiniteSeries/RationalQuadraticScaling.lean)
  over the rationals into p^i and p^(2j). This leaves the two
  [weights](../../../Derivations/Lean/IPRADerivations/Analysis/Exponential/FiniteSeries/RationalQuadraticResidues.lean) p^i/i! and p^j/j! acting on Aᵢ and
  hʲ. [Sum the residues](../../../Derivations/Lean/IPRADerivations/Analysis/Exponential/FiniteSeries/RationalQuadraticResidues.lean) at the same precision
  and [apply the degree factor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTaylorTarget.lean). This second proof
  works also at p = 2.

[three_source_of_taylor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeTaylor.lean) gives
[threeSource](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeComparison.lean) for prescribed G under two hypotheses.
For every word, G must be the displayed rational coefficient of the
specified table and parameter. In positive degree the source jet
for a common S and W must agree, before normalization, with the
weighted sum times X^d at every word. The theorem derives the
integrality clause, including in degree zero. The two identifications
with actual global data remain open. This result neither constructs
the common family nor proves the determinant bounds at N and 2N.

[Exact arithmetic tests](tests/quadratic_taylor.py) compare the sum
with the differential recurrence for exp(b Z + h Z²/p), test the
two weights through degree 24 at 2, 3, 5 and 7, and exercise recovery
from representatives outside the standard residue range.

## A second-order test for the inert curve at three

For one curve, [curve_taylor_at](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticTaylorProduct.lean) computes the degree-d
entry of the stored series from the raw theta derivatives and a signed
quadratic parameter. [Signed powers](../../../Derivations/Lean/IPRADerivations/Analysis/Exponential/FiniteSeries/RationalSignedPower.lean)
retain their [natural representatives](../../../Derivations/Lean/IPRADerivations/Analysis/Exponential/FiniteSeries/RationalSignedResidues.lean) under
exponentiation. The [monomial at 2j](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticTaylorTerm.lean) selects the
[derivative at d − 2j](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticTaylorTerm.lean). [Sum the resulting weights](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarProductSum.lean)
before multiplying by Xᵈ. This gives precisely the vector of the
preceding section, including when X is a nonunit.

The curve calculation can now avoid the fourth root used to construct
a. The horizontal coordinate x and the other coordinate y satisfy

    x′ = 2y + ax,    y′ = 1 + 3x² − ay.

Consequently x″ = 2 + 6x² + a²x. For two solutions with the same
a² the difference w of their horizontal coordinates satisfies
w″ = (6(x₁+x₂) + a²)w. The [linear system on w and w′](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableDifferenceSystem.lean)
has zero initial data. [Uniqueness](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ThetaSecondOrder.lean) then gives
equality of the logarithmic derivatives and theta tables too.
[Apply this to the stored curve](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveSecondOrder.lean) and
[recover the exact packed entries](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedTaylorReduction.lean) by normalization.

At q = 3ᵏ the selected square root s of seven is 2 modulo 3.
The [scalar iteration](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ScalarQuadraticIteration.lean) starts at U = 0.
Iterate U ↦ −2/32 + 3U² modulo q exactly k times. Then
[s = 2 − 12U](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ScalarSquareLift.lean) in the coefficient algebra.
The construction has K = −s and a² = 3K. The
[computed correction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticThreeSigned.lean) r = 3s/7 modulo q
therefore satisfies a² = −7r in the same algebra.

For k = 2d and d positive, [computed_three_curve](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeScalarCurve.lean)
takes a signed derivative table for T and three auxiliary tables
solving the following system in the divided-power ring.

    x′ = u,    u′ = 2 + 6x² − 7rx,    v′ = x,    T′ = −vT
    x(0) = u(0) = v(0) = 0,    T(0) = 1.

It computes the coefficient of the actual inert curve used at three.
[three_curve_taylor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeCurveTaylor.lean) allows any signed input
satisfying the balance 7r = −3K. The [arithmetic tests](tests/inert_curve_taylor.py)
compare the root with digit lifting through k = 52, compare both
differential systems through degree 26 and check the corrected series.

The following section supplies the signed solution of this system.
A residue r alone gives no characteristic-zero identity with a
prescribed global coefficient. Passing from a single curve to the
full product with its linear substitutions, identifying the global
coefficient and proving the estimates at N and 2N remain open.

## An integer solution for the derivative tables at three

[three_integer_taylor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeSignedHistory.lean) now computes the
degree-d coefficient of this curve for every positive d. The only
inputs are d and the packet parameter S. The preceding section's
hypothesis on four derivative tables has been proved.

An [integer history](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedHistory.lean) stores the four derivatives
of each order as pairs of naturals. It computes products by
[binomial convolution](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedConvolution.lean). For fixed signed C
this computation is independent of the modulus. The
[reduction theorem](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedConvolutionImage.lean) needs agreement only
through the current order, which the [prefix proof](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedRows.lean)
supplies. [integer_second_order](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedTheta.lean) establishes all
four initial conditions and differential equations at every length.

[The residue comparison](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedColumnResidue.lean) shows that taking the
rational residue after normalizing an integer gives the same
coefficient as reducing the difference of its two components.
For any signed h, [signed_solution](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedColumnResidue.lean) at multiplicity seven uses C = −7h.
Thus [three_signed_history](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeSignedHistory.lean) only requires
the balance 7h = −3K in the local algebra besides positive degree.
The computed correction satisfies this balance at precision 3^(2d).

The computed h depends on d. This calculation alone does not
provide one characteristic-zero coefficient family. It remains to
identify its full product under the linear substitutions, prove
the global coefficient comparison and close the determinant
estimates at both ordinary cutoffs.

## All coefficients through one order at a common precision

[three_rational_series](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeRationalSeries.lean) proves equality of
the entire stored curve at three with the scaled reduction of one
rational table. The precision k is positive and the order d is
arbitrary, including zero. For each m ≤ d, multiply the rational
coefficient by 3^m, take its residue modulo 3^k and multiply the
result by X^m in the coefficient algebra.

The [general truncation lemma](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ProductSumPrefix.lean) drops summands
that vanish at the requested coefficient even when they contribute
later. In the [quadratic exponential](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticTaylorProduct.lean) this cuts the
sum at floor(m/2) while retaining the full derivative history.
[Scalar power tables](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarPowerSeries.lean) need only the scalar
residues at the indices used. The [local calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/QuadraticTaylorResidue.lean)
identifies those residues and the [series comparison](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RationalCurveSeries.lean)
uses one table for the entire curve.

For a fixed signed h and C = −7h the
[integer derivatives](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SignedThetaColumn.lean) and the
[rational theta series](../../../Derivations/Lean/IPRADerivations/Analysis/Exponential/FiniteSeries/RationalThetaSeries.lean)
are stable under extension of the order. The rational calculation
has no modulus argument. The concrete choice of h at three still
depends on k. Identifying the global source and its full product
after substitution remains open, along with both determinant estimates.

[Tests](tests/inert_curve_taylor.py) compare the initial coefficients
of long and short tables for independently chosen precisions, including
a correction with a negative representative.

## A diagonal product test at the two ordinary cutoffs

[The diagonal criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryDiagonalCeilings.lean)
uses one metric H with positive pivots and one nonsingular basis Y in
each generated model satisfying the query guard. For m = hv, put

    W = Yᵀ H Y,    Q = det W,    U = ∏ᵢ Wᵢᵢ.

The [integer ceiling](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramDiagonalCeiling.lean)
uses the positive-pivot Hadamard theorem to pass a cleared bound for
U to Q. No separate list of column caps is needed. In the maximum
height, Q still determines the finite valuations. Substituting U
there would change the available budget. The one-unit reserve is
retained.

This gives a sufficient condition. A basis with a large diagonal
product can fail the test even when its determinant is small.
Constructing the witnesses and meeting the inequalities at N and 2N
remain open.

## One integer history at every precision above three

[septic_three_integer](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticThreeInteger.lean)
identifies the stored derivatives of the uncorrected curve after
a change of variable. In the packet let K² = 7 and z² = −2K, with
the chosen lift z. Write T for the original uncorrected column.
The signed derivatives of T(zZ) are computed once over the integers
by the system

    X″ = 56 + 6X² − 42X,    V′ = X,    Y′ = −VY
    X(0) = X′(0) = V(0) = 0,    Y(0) = 1.

For every k ≥ 1 and i ≤ N, the actual code for zⁱ times derivative i
of T equals the image of entry i of the integer table modulo 3ᵏ.
The recurrence involves neither the precision nor a choice of lift.
[Entry extraction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/IntegerRescaleEntry.lean)
uses the fact that multiplication by the unit fixes both representatives.

The [same scale](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticThreeInteger.lean)
gives z⁴ = 28 and z²h = 6 for the stored quadratic numerator h.
The latter calculation uses the inverse of 7 and never cancels 3.
In characteristic zero the corresponding correction is exp(2Z²).
[Tests](tests/inert_curve_taylor.py) compare the corrected coefficients
through degree 36 at seven precisions. The Lean identity at this step
is for the derivatives and the correction parameter separately.

It remains to transport the factorial and exponential weights, account
for the common scale through products and linear substitutions, and
establish the global comparison and both determinant estimates.

## A rational source independent of precision for the corrected curve at three

[three_fixed_series](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeFixedSeries.lean)
now includes the factorial weights, the quadratic exponential and the
packet variable X. Use the preceding integer derivative table, with
forcing 56 and linear coefficient −42. Write tᵢ for its ith derivative.
Form the rational coefficients

    Yₘ = ∑_{0 ≤ 2j ≤ m} tₘ₋₂ⱼ · 2ʲ / ((m−2j)! j!).

For all positive k and all d, rescale the stored curve by the chosen
fourth root z of 28. Through degree d this gives the reduction of
3ᵐ Yₘ multiplied by Xᵐ. The same table Y works for every k and every
packet parameter S.

[The rescaling proof](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RationalCurveSeries.lean)
passes the weighted derivatives through the existing rational Taylor
calculation. The [correction code](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticThreeCorrectionCode.lean)
reads z²h = 6 as an equality of computed representatives even at order
zero. Thus the coefficient comparison tested above is now proved for
arbitrary precision and order.

The rescaling still matters. For a homogeneous output of degree 4j,
z^(4j) = 28ʲ. The full substituted product, its identification with
the prescribed global source and the determinant estimates at N and
2N remain to be proved.

## Products on supported linear forms at three

[three_fixed_product](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeFixedProduct.lean)
now carries the rational source through all the linear substitutions
and an arbitrary power of their product. The input forms must be
supported on the packed words and homogeneous of degree one. The
[program comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaCurveProductRescale.lean)
uses the actual curve program from the factor computation.

Let P be the product of these curves and Q the product obtained by
evaluating the fixed rational table with the same forms and the same
packet variable. For every retained word e of total degree t = 4j
and every multiplicity r, the equality of computed coefficients is

    28ʲ · [e] Pʳ = [e] Qʳ.

There is one factor 28ʲ for the whole word. This works at every
positive precision, including empty products, with no assumption
that the coefficient is nonzero. [The regression test](tests/inert_curve_taylor.py)
compares two-variable products through degree twelve using 2X⁸ = −3
on one side and exact rational arithmetic on the other.

The right side still evaluates in the finite coefficient algebra.
A global comparison must identify the forms and the coefficient
before reduction, account for any separate dilated factor and
establish which degrees occur. Neither the rank condition nor the
two height inequalities follows from this identity alone.

## Including the residual table at three

[three_fixed_source](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeFixedSource.lean)
now applies to the complete commonSource expression for the computed
curve at three, with precision 2d, (b·m)·H forms and multiplicity
r = c·u². Write W for the packed residual table, D for dilation by
three and Z for rescaling by the packet element z, where z⁴ = 28.
Then for each retained word e of degree t = 4j ≤ d,

    28ʲ · [e] (D(W) · Pʳ) = [e] (D(Z(W)) · Qʳ).

The second conclusion recovers [e] commonSource by applying the
inverse of 28ʲ modulo 3^(2d) to the right side. Since 3 does not
divide 28, this step loses no precision. The [general cancellation
rule](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PrimePowerUnscale.lean)
uses the fact that the unit acts exactly on the packed entry.

The hypotheses are positive d, the network prime set to the numeral
three, and supported homogeneous linear forms. There is no restriction
on W. [The test](tests/inert_curve_taylor.py) includes mixed terms
of residual degrees 2, 4, 8 and 10 and compares the eight coordinates
separately. Only the curve part supplies powers of the packet variable.

To use this at the global comparison, we still need to choose W and
justify its transformed coefficients, lift the linear forms and the
product to rational coefficients, and treat the required degrees.

## Top matrix entry at three

[three_matrix_entry](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeMatrixEntry.lean)
replaces the top coefficient of the complete common source by
`threeMatrixValue` for **every** matrix of rows at positive degree
d = 4j and the network prime set to three. The program and variable
are the ones used by `matrixJet`. There is no hypothesis about the
entries of the matrix. [Matrix linearity](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MatrixPrograms.lean)
supplies the support and homogeneity conditions for the entire family.

The replacement evaluates the fixed rational table in the coefficient
algebra, transforms the residual table and removes the degree scalar.
The remaining comparison is between this value and the rescaled
coefficient of the global rational input G. The result does not assert
that an arbitrary matrix supplies the required reduced rows.

## Prescribed residual coefficients at three

[three_rational_entry](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeMatrixResidual.lean)
chooses one source table for all words of degree d = 4j. Given any
desired word coefficients C, it rescales them backwards by the cube
of the fourth root divided by 28 and projects to exponent words.
The forward rescaling recovers their contribution to the product
exactly. The [general argument](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RescalePreimage.lean)
also covers coefficients represented by unreduced codes.

The remaining comparison at three now uses an arbitrary prescribed
table C and the fixed rational series directly. The matrix, the
reduced rows, and the equality to the rescaled global input G still
have to be supplied.

## Rational coefficient of the powered matrix product at three

For d = 4j positive, let A be a rational polynomial for the dilated
prefactor and B a rational polynomial for the product over the matrix
rows. Suppose both match their modular tables after clearing by total
degree and have exact rational zeros at unused addresses. For any positive
r = c u², [three_word_read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeWordRead.lean)
identifies the selected entry of the original common source with the
scaled image of the rational coefficient of the requested word in
A Bʳ divided by 28ʲ. It also proves integrality after clearing by 3ᵈ.

The [packed power comparison](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalRootWordPower.lean)
is an iPRA induction on the exponent. [Coefficient extraction](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalRootWordRead.lean)
uses only A, B, the exponent, the word and the layout. The final
[division](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalRootDivision.lean)
uses that 28 is prime to three. [three_fixed_power](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeFixedPower.lean)
separately supplies a univariate power comparison for the fixed curve.

The two input comparisons remain hypotheses. In particular the
univariate comparison alone does not construct B for a matrix of
linear substitutions. One must still supply the reduced rows and
identify the resulting rational coefficient with the required input G.
The determinant estimates at N and 2N remain open.

## Constructing the prefactor table at three

[three_integral_read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeIntegralRead.lean)
takes a rational prefactor indexed by exponent words. If all its entries
are integral at three, [integral_word_dilation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalWordDilation.lean)
constructs the modular input and proves the first comparison in
`three_word_read`. Thus the source table is fixed before the exponent
and word are chosen. The rational prefactor itself must still be chosen
for the global identity. The comparison for the product of substituted
rows and its relation to G remain open.

## Full-precision target for a matrix entry at three

[three_scaled_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeTarget.lean)
uses the weighted root with parameter −1/2 and inverse −2. From a
comparison after clearing by 3ᵈ it derives integrality after clearing
by 3²ᵈ and the scalar target equality after multiplication by the degree
factor. [three_matrix_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeMatrixTarget.lean)
originally applied this to the selected common source entry for positive d = 4j
and positive exponent c u². It assumed a prefactor integral at three,
a rational comparison for the substituted row product, and the equality
of the proposed global coefficient G to the rational read.

To use this for the complete network one still needs the actual reduced
matrix, the row product comparison, the identity for G, and the match
between the matrix source and the network source. Other degrees and the
determinant estimates remain separate obligations.

## Constructing the substituted product at three

[three_matrix_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeMatrixTarget.lean)
at this stage took a rational table Z of linear forms. On the packed prefix,
each row must agree with the corresponding modular matrix form at
precision 3²ᵈ with clearing exponent zero. The fixed univariate
series automatically satisfies its own clearing bound.

For a position of degree j, the [single-row calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalLinearEvaluation.lean)
multiplies the j-th series coefficient by the entry in the j-th
power of the form. It writes exact zeros at excluded positions.
[Multiplying these evaluations](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalFormProduct.lean)
constructs B and proves the product comparison inside iPRA. The
number of rows and the exponent are both variable.

The rational prefactor, the matrix and matching rational rows still
need to be chosen for the network. The source identification, the
identity for G, the other degrees and the determinant estimates at
N and 2N remain open.

## Constructing both families of linear forms from one matrix

For d = 4j positive and c u² positive,
[three_matrix_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeMatrixTarget.lean)
now takes a rectangular rational matrix W with entries integral at three.
It computes the modular matrix entrywise at precision 3²ᵈ and constructs
the rational linear forms using W itself. The [comparison for every row](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalMatrixProgram.lean)
follows from that integrality and the common unit of the monic algebras.
The theorem no longer assumes a comparison for the rows or their product.

The input G must still equal the rational coefficient of the prefactor
times the powered substituted product, divided by 28ʲ. One still needs
the particular prefactor and matrix for the network, the identification
of the source and of G, the other degrees, and the determinant estimates
at N and 2N.

## Removing the degree restriction for zero coefficients at three

Let z be the chosen fourth root of 28 and let w be its computed inverse.
For every positive degree d and positive exponent c u²,
[three_general_read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGeneralRead.lean)
identifies the modular source entry with the rational coefficient of
the prefactor times the powered product, cleared by 3ᵈ and evaluated
at wX. This uses the [inverse substitution](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalRescale.lean)
on the whole product, including its prefactor.

[three_matrix_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeMatrixTarget.lean)
now accepts a disjunction inside iPRA. For d = 4j it suffices to identify
G with the rational coefficient divided by 28ʲ. In any degree it also
suffices to prove that the rational coefficient and G are both zero.
Both cases give integrality of 3²ᵈ G and the required vector equality.

This does not establish the vanishing hypothesis for the network.
The matrix and prefactor, the comparison with the prescribed source
and the global coefficients, and the determinant bounds remain open.

## Scalar recovery for a cyclic product

Consider a product of truncated series f(Zⁱ) over all indices 0 ≤ i < m,
where m is prime and Z is a separated root of order m. Replacing Z by
Zᵃ for 0 < a < m [permutes the factors](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/UnitReindex.lean).
For any one entry, suppose the polynomial A of degree below m
specializes to the entry of this product at each nonidentity power of Z.
If m−1 is invertible modulo q then
[orbit_product_descent](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/OrbitProductTrace.lean)
recovers the normalized entry as a scalar multiple of the unit.
The scalar is (m A₀ − A(1))/(m−1) modulo q.

For period five at three the denominator is four. This method allows
a product to be scalar even when its individual Fourier rows are not.
The specialization of the intended factors, the rational lift of the
result and the identification with the original vacuum still need proof.

## Five Fourier factors at three

[three_orbit_scalar](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeOrbit.lean)
proves the formula for a whole copy at modulus 3ᵏ for every k ≥ 1.
Use the same scalar sequence for the five factors, evaluating each
on row one with generator Zʰ, for 0 ≤ h < 5. In the calculation of the
scalar, replace the degree-32 packet by the width-five packet X⁵ = 1.
If A is one entry computed there, the entry in the extension is
(5 A₀ − A(1))/4 times its unit. The product is already normalized.

This removes the common-table hypothesis for these factors.

[three_grid_scalar](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeOrbit.lean)
now gives the same formula for the full product in matrix order.
Group the factors by the remainder of the row index modulo the
number of copies. Evaluation at each nonidentity power of the root
permutes the factors in each group. This yields the same full product
each time, so a single trace suffices, including for an empty family.

[three_grid_series](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridSeries.lean)
applies this to the fixed rational series at precision 3²ᵈ with d positive.
It uses the labels, scale and number of copies of the network at three.
At an address of degree j, inserting the quartic parameter X in the
input series gives the cyclic scalar times Xʲ in the degree-32 packet.
This equality holds after reduction. Identifying the scalar with the
reduction of the desired rational coefficient and relating the product
to the original vacuum still require proofs.

## Rational trace at three

[three_grid_trace](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridSeries.lean)
reduces the rational comparison at an address of degree j to the
five entries of the cyclic packet. Suppose a rational polynomial B
of degree below five has the property that 3ʲ Bᵢ agrees with packet
entry i modulo 3²ᵈ for each i. Then (5 B₀ − B(1))/4 is a rational
coefficient for the scaled matrix product at that address. Its
multiple by 3ʲ is integral at three. This step uses no extra precision.

Constructing B from the intended rational product and proving those
five agreements remain open.

## From the rational grid to the source test at three

[three_grid_vector](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridLift.lean)
constructs B by evaluating the rational series on the copied Fourier
rows in the cyclic algebra with relation X⁵ = 1. It proves all five
agreements above for every in-range address. The
[coordinate calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CoordinateFourierGrid.lean)
clears the vector coefficients by total degree. The trace is taken
once after multiplication.

[three_grid_rational_words](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridTable.lean)
sets the unused entries to exact rational zero. Call the resulting
table B and let A be a rational prefactor integral at three.
[three_grid_descent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridDescent.lean)
compares the coefficient of A Bʳ at any word of degree at most d
with the projected product in the base algebra. It works for every
positive exponent r. The rational calculation is independent of
the auxiliary extension parameters.

At positive degree d, [three_source_of_grid](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridSource.lean)
supplies the source hypothesis of the changed-row estimate at three,
given common data for the words of degree d and two identities.

1. Rescaling the source with the computed exponent by the fourth
   root of 28 must give the projected grid product on those words.
2. For d = 4j the requested rational value must equal the coefficient
   of A Bʳ divided by 28ʲ. In any degree one can instead show that
   the coefficient and requested value both vanish.

[three_grid_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridTarget.lean)
deduces integrality at precision 3²ᵈ and the base target equation
from those hypotheses. The first identity is proved below for r = 5.

The first identity can now be checked before projection.
[three_grid_sum](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridExtension.lean)
identifies the lifted exponent with the weighted sum of the row
corrections. For any extension prefactor W,
[three_grid_prefactor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridPrefactor.lean)
constructs a single base prefactor by projecting W coefficientwise.
The exponential is in the image of the base, so projection commutes
with multiplication by this factor.
[three_source_of_expansion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridMatch.lean)
therefore reduces the modular comparison to agreement on degree-d
words in one quartic extension.

[three_grid_rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridRows.lean)
uses the inverse fourth root of 28 to prescribe the residual factor
and proves the rescaling identity for the powered grid. Each row
in each copy has weight five.
[three_grid_factors](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridFactors.lean)
deduces agreement for all degree-d entries from factorizations of
the individual rows. The slope program supplies the order condition
on each correction.
[three_source_of_factors](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridReduction.lean)
separates the row factorizations from the identification of the
rational vacuum coefficient. The row hypothesis is independent of
the rational prefactor.

The row task now has a univariate sufficient condition.
[three_source_of_test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeGridTest.lean)
uses the explicit series `threeGridTest d S s t`. For each i from
zero through d, show that every coordinate of coefficient i is
divisible by 3ⁱ at precision 3²ᵈ. There are no network parameters
in this test. [correction_factors](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CorrectedSeries.lean)
constructs the row prefactors from the quotients for any matrix.

[three_source_of_base_test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeBaseTest.lean)
reduces the test further to `threeBaseTest d S` in the original
eight-coordinate algebra. The extension parameters s and t are no
longer needed. [jet_map_corrected_series](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CorrectedSeriesMap.lean)
maps the entire corrected series, and the explicit quotient witness
passes to the extension.

[inert_correction_index](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TranslatedCorrectionIndex.lean)
proves the divisibility from the slope and twist tests. Evaluate at
one packed variable, transport the projected slopes to the quadratic
extension and apply the Euler identity there. After descent,
[reading the pure powers](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/VariableDivisibility.lean)
recovers every coefficient of the original univariate series.
[three_base_divisible](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeBaseDivisible.lean)
supplies all the tests from the computed inert data at three for
every d ≥ 1 and every base parameter S.

**Remaining input at three.** For positive d,
[three_source_of_rational_grid](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeBaseDivisible.lean)
requires only a rational table A integral at three and the value
identity in item 2 with r = 5. It has no modular factorization or
divisibility hypothesis. [three_source_of_rational](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeRationalSource.lean)
extends the result to every degree. At degree zero the only input
is integrality at three of the constant coefficient G(0). Every word
then has address zero and [natural scaling preserves integrality](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalWordTable.lean).

For the actual vacuum it remains to prove the constant coefficient
condition and the rational identity with an integral prefactor.
Both determinant queries remain open.

[three_source_of_live_grid](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeRationalSource.lean)
only requires a grid identity when some requested coefficient in a
positive degree is nonzero. In that case exhibit one j with d = 4j
and one integral prefactor A. Every requested coefficient must equal
the matching coefficient of A B⁵ divided by 28ʲ. On an identically
zero slice the [zero prefactor](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalWordOrder.lean)
works in every degree without any hypothesis on B.

## Weighted expansions at three

[three_source_of_weighted_grid](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeWeightedGrid.lean)
accepts an internal finite sum of products instead of a single
prefactor. The common fifth power B⁵ and denominator 28ʲ are fixed.
The input weights and prefactors may vary across the summands but
must be integral at three and chosen for the entire degree.

[Weighted convolution](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalConvolutionLinear.lean)
interchanges the degree and summation indices. The
[combined table](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedPolynomial.lean)
is integral at three. [Packing](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalWordCombination.lean)
and [reading a word](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalWordLinear.lean)
give exact identities before reduction. The theorem still needs the
actual vacuum expansion, its scale and the constant coefficient check.

## Common denominators in the sample formula at three

[three_source_of_average_grid](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeAverageGrid.lean)
takes rational sums with a common divisor (h²)ʳ, the shape of the
normalization in `exists_vacuumInversionSamples` in
`New/Derivatives/Vacuum/StandardDataProducts.lean`. Here h is positive
and prime to three. The exponent r and the number of samples can be
internal. Degree zero needs only an average of integral samples. For a
nonzero slice in a positive degree 4j the same raw weights and integral
prefactors must give every word, with the separate divisor 28ʲ.

[Weight scaling](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightScaling.lean)
keeps the coefficients integral, and
[the word identity](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalWordAverage.lean)
absorbs the common divisor into a single prefactor. This handles the
normalization of a rational expansion. Producing the expansion,
including descent from the phase factors and the identification of the
translated products, remains open.

## One trace for the entire period-five sum

[three_source_of_trace_average](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeTraceAverage.lean)
allows each sample weight to be a vector of five rational coordinates.
The comparison to the source uses the normalized trace of their sum.
For a vector Y the trace is (5Y₀ − Σ Yᵢ)/4. Its denominator is a unit
at three. The independent denominator (h²)ʳ still requires h positive
and prime to three.

[Finite interchange](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalTraceSum.lean)
takes the trace through the sum. [Scalar linearity](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalTraceScaling.lean)
then separates the rational word read from each weight.
[Trace weights](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalTraceWeights.lean)
are integral at three whenever the coordinate rows are integral.
[Vector word terms](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalTraceWords.lean)
still require the same rational word read across the coordinates of
each sample. No identification of those vectors with the actual
vacuum phases or of the prefactors with translated theta products
is assumed by the general trace identities. Both identifications
remain to be made in the application.

## Separate prefactors in the five coordinates

[three_source_of_matrix_average](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaThreeTraceAverage.lean)
allows a different rational polynomial in each coordinate of each
sample. The whole family must still be fixed across the words of
the degree. At a given word each coordinate is the coefficient of
its prefactor times the common fifth power, divided by 28ʲ.
No decomposition of a sample into a vector weight times one
rational prefactor is required.

[The trace functional](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalTraceExpansion.lean)
uses coefficients −1 for the five coordinates and a second contribution
of 5 from coordinate zero, all divided by 4.
[Combining the rows](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalCoordinatePrefactor.lean)
preserves integrality at three. The [family calculation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalTraceFamily.lean)
applies this to every sample and passes the result to the same scalar
criterion. Producing the coordinate tables and proving their agreement
with the original vacuum remain open.

## Computing the coefficient algebra for the inert tests

Let p be an odd prime, d ≥ 1, and assume b is nonzero modulo p
and X² + δ has no root modulo p. Put q = p^(2d), D = p² − 1,
and u = −1/b modulo q. In the algebra X^D = pu,
[adjoin Y with Y² + δ = X](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TranslatedEmbedding.lean).
The projection keeps the even powers of Y and evaluates them at X − δ.
It is linear over the base and recovers each normalized input.

In this same extension [monic_root](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/MonicRoot.lean)
corrects Y to a square root of −δ. The
[quadratic generator](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/QuadraticSeeds.lean)
supplies the two residue tests and the inverse norm.
[inert_extension_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertExtension.lean)
uses these results together to derive the parameter, dilation,
twist and logarithmic conclusions under the remaining hypotheses.
These include the derivative residue when d ≥ p², the curve map,
the correction identities and the theta test. Identifying the local
series with the global source remains open.

## One weight for the inert curve and theta test

For a coefficient β in the base algebra put H = −pβ/2. At an odd
modulus and for a speed α with α² = −δ, the
[quadratic balance](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticWeight.lean)
gives −e = 2w and pw + α²H = δH with e = 2δβ and w = −δβ.
[Evaluation](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/PackedQuadraticWeight.lean)
transports these identities to the extension even for an unreduced β.

Consequently [inert_weight_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertWeight.lean)
takes a single β and a theta test at the computed shift. It requires
neither correction identity as a hypothesis. Constructing the curve and
theta certificates, proving the derivative residue, and identifying β
with the global normalization remain open.

## Determining the constant from the curve equation

For the odd map V/P² put J = V′P − 2VP′ and let u be the squared
speed. Work in a commutative coefficient ring with H = XU and
H′ = 2K. Assume P is coprime to each of 2, V and u. The congruence
H J² ≡ 4uV³ modulo P² implies that P and P′ are coprime and that
[the theta numerator](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ThetaDenominator.lean)

    E = H(P″P − P′²) + K P′P + uV

is divisible by P². Indeed, put T = H P′² − uV. The congruence gives
P² ∣ VT − PHV′P′. Differentiating gives P ∣ 2VE′. Together with
P ∣ E and coprimality this supplies the second factor.

Let d bound the degree of P. Assume U and K have degree at most
two with quadratic coefficients 4 and 6. Suppose V has degree at
most 2d + 1, the coefficient of P at d is a unit, and u times the
coefficient of V at 2d + 1 is the square of that unit.
[The leading terms](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ThetaInfinity.lean)
cancel, using [degree bounds](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialTop.lean)
that allow zero divisors. With P(0) = 1, V(0) = 0 and K(0) = 2,
[theta_constant](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ThetaConstant.lean) gives

    E = ((2d + 1)X + 2P′(0)) P².

This is a Lean theorem about polynomials. Applying it to iPRA
requires the polynomial data and their evaluation on the coded
tables. The construction of the maps, the hypotheses on reduction
and the identification of the constant with the vacuum remain open.

## The curve and theta tests from an odd map

[OddMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMap.lean) takes the coordinate V/P² and velocity
multiplier D/P³. Its hypotheses include the Jacobian relation
V′P − 2VP′ = zD, the cubic identity, coprimality of P and V, units
2 and z, the prescribed values at zero and the leading terms.
[Differentiating the cubic](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapDifferential.lean) and
cancelling 2D gives the second motion identity.

[PolynomialRows](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/PolynomialRows.lean) records the coefficients
of an ordinary polynomial in the ring of derivative tables. The
[odd map tests](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapTests.lean) use rows for V, P², PD and P,
the two initial entries for V and P², the exponent 2d + 1 and the
shift 2P′(0). They imply both `curvePolynomialCertificate` and
`curveThetaTest` at variable precision. The polynomial bounds are
external natural numbers. A uniform construction still needs the
maps, the coded coefficients and the normalization of the shift.

## The inert tests from an odd map

In the computed quadratic extension the speed has square −δ.
[The local unit argument](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapQuadratic.lean) uses the
inverse of δ and the odd modulus to supply the two units for
the odd map. [inert_odd_map_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertOddMap.lean)
uses the two polynomial equations in place of the curve and theta
certificates. It compares the exponent with the odd degree and
the linear coefficient of P with δ times the image of β.

The theorem still needs the map data and their rows, the initial
entries, these comparisons and the derivative residue when p² ≤ d.
The polynomial bounds are external. The result does not identify
the local coefficients with the global source.

## Coordinating shifts of commuting maps

[exists_common_shift](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapCommuting.lean)
chooses one β from a map of degree δ and invertible speed y with
y² = −δ. Every odd map in the same chart of degree n and speed z
whose rational coordinate commutes with it then has shift (n − z²)β.
Commutation is a cross product of explicit homogeneous polynomials.
Coprimality, the top row and the value at zero determine the squared
denominators. The unit 2 fixes their signs, and the
[linear comparison](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapComposition.lean)
uses the tangent coefficient from the Jacobian equation.

This is a commutative ring theorem, applicable to the ring of coded
tables at a fixed external polynomial degree. It leaves the maps and
their commutation to be constructed, and does not compare β with the
vacuum normalization.

## Reading the local parameter

[odd_map_family_tests](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapFamily.lean)
uses the same coded β for every commuting map. If row one of the
calibrating denominator is the image of a base coefficient b₁,
[inert_calibrated_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertCalibration.lean)
uses β = δ⁻¹ b₁ in the base, and h = −pβ/2. The row comparison
and the odd map, degree, initial entries and derivative residue
are still inputs. The global source must have this normalization.

## The integral derivative quotient

[OddCoordinate.integral_velocity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapIntegral.lean)
recovers a unique integral polynomial D satisfying J = zD, D(0) = z
and the curve equation, for nonzero z over an integrally closed
domain with 2 invertible. Since H/X has constant term 4, cancel it
modulo z² and use integral closedness to pass from z² dividing J²
to z dividing J. This does not use invertibility of z.

This is a Lean theorem on polynomials before reduction. It still
requires the coordinate and the integral model. A bounded iPRA
construction of the coefficients for variable map degree is open.

## Passing the integral identities to coded tables

The [fraction field argument](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapDescent.lean)
proves the motion and theta identities for the integral velocity.
[odd_map_reduced_tests](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapReducedTests.lean)
applies them along a coefficient homomorphism into the ring of
derivative tables. The reduced speed can vanish. The four tables
must represent V, P², PD and P, with the stated initial entries
and degree comparison. Their bounds are external. Neither the
coefficient homomorphism for the intended model nor the projected
Frobenius congruence follows from this argument.

## The coordinate at a ramified prime

[OddCoordinate.prime_reduction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapFrobenius.lean)
starts with a normalized degree-p coordinate over an integrally
closed domain, with 2 invertible, nonzero speed and unit numerator
row p. Along any map to a characteristic-p ring killing the speed,
the numerator becomes c X^p for a unit c and P becomes 1. The
motion equation kills the intermediate rows and then forces the
denominator derivative to vanish. This works even with nilpotents.

[The separate denominator test](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialMonomialQuotient.lean)
works at any degree ν when the full monomial identity is known in
the reduction ring. In particular the characteristic-p argument
alone does not prove the degree-p² shape at inert primes. The
velocity, the choice of sign and the identification of the intended
model and its coefficients are separate obligations.

## Both coordinates of a ramified reduction

[ramified_reduction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapRamified.lean)
combines the preceding integral and prime-degree results. It
requires a normalized odd coordinate, a nonzero speed killed by the
reduction, 2 invertible and the discriminant factor a⁴ − 64 a unit
after reduction. The velocity polynomial D reduces to b H^((p−1)/2)
for a unit b with b⁴ = 1, while V reduces to b² X^p and P to 1.
The proof uses the second motion equation, separability of H and
the degree bound on D. The two extreme rows of the reduced curve
equation fix the relation between the scalars.

In the original y chart, [frobenius_second_coordinate](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CubicFrobenius.lean)
gives the correction (b a^p − a b²) x^p in twice the second
coordinate. The theorem does not identify b with a prescribed
packet scalar or remove that correction. The model construction,
choice of chart, match to global data, variable-degree implementation
and inert p² case remain separate.

## The inert shape by comparing the coefficient of order p

[OddCover.inert_shape](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapInert.lean)
treats a normalized degree-p² map of a smooth translated cubic over
an integral domain of characteristic p, for p odd. Assume zero
Jacobian and commutation of the coordinate with a second normalized
coordinate of tangent t with t^p ≠ t. Then for a unit b with b⁴ = 1
the polynomials V, P and D are b² X^(p²), 1 and b H^((p²−1)/2).

[Contracting once](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapContraction.lean)
leaves a map of degree p with source parameter a^p. Its tangent is
row p of V. The [two orders of composition](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapCommutingOrder.lean)
force that row times t^p − t to vanish. The second Jacobian is
therefore zero and another contraction leaves degree one. This
route uses no classification of a geometric kernel of order p.

The maps, commutation and the second tangent must still be supplied.
This is a theorem over a domain before any extension by nilpotents.
It does not give the required p-adic derivative congruence on the
raw curve history, the global model comparison or variable-degree
iPRA constructions.

## The inert tangent from quadratic arithmetic

[OddCoordinate.inert_reduction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapInertReduction.lean)
starts with two commuting integral coordinates over an integrally
closed domain with 2 invertible. The first has degree p² and nonzero
speed specializing to zero. The second has speed specializing to
2 + α, where α² = −δ and −δ is a nonsquare modulo p. Assume a smooth
specialization to a domain of characteristic p. Then a single integral
velocity satisfies the motion and theta identities and specializes
with the two coordinate polynomials to the Frobenius shape above.

By [Euler's criterion](../../../Derivations/Lean/IPRADerivations/Algebra/QuadraticFrobenius.lean)
α^p = −α and the tangent difference is −8α, a unit. In particular
there is no separate test of row p of the degree-p² coordinate.
The two integral coordinates and their commutation still need to be
constructed. These ordinary Lean lemmas precede the transfer to iPRA.

## The outer action through the Frobenius degree

For a fixed ν = p^ℓ the theorem
[frobenius_leading](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryFrobeniusLeading.lean)
gives iPRA derivations of vanishing below ν and equality to b at
ν when the row is present. The precision is an iPRA term. The three
tables represent V, P² and PD in the source table ring. Assume a
coefficient projection with p zero in the target, the unit conditions
and the Frobenius shape of the three polynomials after projection.

[Evaluating in the outer variable](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryFrobeniusAction.lean)
gives b y^ν plus a multiple of x(y)^ν. The latter starts in degree
at least 2ν. Thus the full vertical action need not be a monomial
to obtain the leading-row test. This is a way to use the specialized
map directly, without a derivative comparison for an independently
computed multiplication action. Matching the integral model to the
coefficient projection and treating variable degrees remain separate.

## Motion and projection for the same polynomial tables

[translated_frobenius_action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TranslatedFrobeniusAction.lean)
derives the two parts of the scalar action used by the inert and
ramified symmetry arguments. Supply the motion identities and the
three polynomial tables at a given speed, a projection to the shorter
algebra, and the shapes of V, P and D after projection. The table
representing P² must start at one and that for V at zero. The result
covers arbitrary precision terms, with fixed p and ν = p^ℓ identified
by numeral equalities in the context. It still assumes the multiplier
can be represented by a scalar in the projected coefficient algebra.

## A signed inert action without a separate derivative test

[translated_inert_action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TranslatedInertAction.lean)
starts with two commuting integral coordinates on a good model, of
speeds p and a lift of 2 + α respectively, where α² = −δ is nonsquare
over the prime field. The first coordinate has degree p². Reduction
to a domain of characteristic p must detect divisibility by p.
Suppose the reduced curve parameter a is nonzero and (a²)^(p²) = a².
[The sign calculation](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapSign.lean)
then gives a multiplier represented by 1 or p−1.

For compatible coded rows and a projection homomorphism, the result
is the iPRA scalar action accepted by the symmetry argument, including
the projected order and leading row. The integral velocity and sign
are chosen before the precision and coefficient tables. This bypasses
the raw derivative test for this choice of action. It does not prove
that congruence for the separately computed integer action.

The model, commutation, table realization and the separate symmetry
and twist inputs remain to be supplied. The prime and polynomial
degrees here are external naturals. The exceptional parameter and
residue algebras with more general multipliers need separate treatment.

## Constructing the three tables for the inert scalar action

[exists_translated_inert_action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertActionExistence.lean)
chooses one sign on the integral model. For that sign, each ring map
into the divided-power tables sending the curve parameter to the
specified constant now gives an action in iPRA. The ring map may have
nonconstant images. Taking its initial coefficient preserves the given
parameter, and [initial_action_rows](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InitialPolynomialRows.lean)
codes V, P² and PW with a common finite bound. The first entries of V
and P² are provably the literal zero and unit codes required by the
evaluator.

This removes the three table hypotheses and both initial-row hypotheses
from the commuting-coordinate criterion. The model, coefficient ring
map, good reduction and commuting coordinates remain hypotheses.
The polynomial degrees and the prime are still external naturals.

## Two actions suffice for the inert logarithm and twist

[inert_action_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertActionTests.lean)
uses a symmetry over the extension and an action of p over the base.
Its [input test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertActionInput.lean)
comes from projecting the action at full width. The dilation and the
logarithm both use this row, and the integral twist uses the same
lifted generator. The older derivative criterion still suffices by
conversion to this input test. The new argument does not establish the
derivative congruence for an arbitrary action.

The two maps, extension data, generator, theta shift and balance
conditions are still arguments of this theorem.

## Applying the two model realizations

[inert_model_action](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertModelAction.lean)
chooses a sign independent of the precision and constructs the projection
homomorphism from the weighted relation. Its conclusion supplies the
scalar action for [inert_model_weight](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertModelWeight.lean).
This latter theorem constructs the quadratic extension, primitive
generator and twist corrections from the nonsquare and common slope.
The action in the extension and the theta identity come from one
odd map by [inert_model_tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertModelTests.lean).

These local conclusions require a good integral model at a fixed prime,
the two commuting coordinates for the base calculation, and an
odd map with the required speed, degree and denominator slope in the
extension. Realization homomorphisms are inputs. The result does not
construct the maps uniformly or settle the global determinant estimate.

## Realizations with one base coefficient

[inert_realizations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertRealizations.lean)
combines the integral base criterion and the odd map over the extension.
The degree of the symmetry fixes δ. If its denominator slope is the
image of b₁, [normalize_mapped_slope](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/MappedSlope.lean)
takes β = δ⁻¹ b₁ over the base. This fixes the weight −pβ/2.

The result chooses a sign for all precisions and then constructs a
witness to the local conclusions in the given iPRA context. The chosen
action does not require an independent derivative test at p². The
model equations, realizations and slope preimage remain assumptions,
and the prime and degrees are fixed in Lean.

## Arithmetic at the fixed prime

[inert_realizations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertRealizations.lean)
now takes the prime from the model as a numeral. Primality follows
by [trial division](../../../Derivations/Lean/IPRADerivations/Foundations/NumeralArithmetic.lean),
oddness from the degree identity, and the bounded quadratic exclusion
from the [nonsquare assumption](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/QuadraticNumeral.lean).
All three derivations work in any context. The bounded numeral split
depends on the prime. This step supplies no derivation quantified over
a variable prime.

## Commutation from the two pullbacks

[translated_inert_action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TranslatedInertAction.lean)
derives commutation on the integral model. The residue characteristic
and the nonzero lift of p force characteristic zero. Coprimality
and the degree conditions rule out zero speed. The two orders of
composition now have the same nonzero tangent, so formal uniqueness
identifies them.

This removes the composition identity from the hypotheses of
[inert_realizations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertRealizations.lean).
The two odd coordinates, the symmetry and its slope preimage, and
the realizations still have to be supplied at fixed prime and degrees.

## One quadratic symmetry for both calculations

[inert_realizations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertRealizations.lean)
now uses two odd coordinates. The base map has speed p and degree p².
The symmetry over a characteristic-zero integrally closed extension has
odd degree δ and its reduced speed squares to −δ, a nonsquare in the
prime field. There is no additional coordinate of speed 2 + α.

The [velocity comparison](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapInertVelocity.lean)
detects the change of sign under Frobenius even though the square of the
speed is fixed. Only the composite reduction on the base has to detect
divisibility by p. The pullback of the symmetry also supplies its theta
identities. [Numeral parity](../../../Derivations/Lean/IPRADerivations/Foundations/NumeralParity.lean)
supplies the iPRA oddness proof from the degree of the base map.

The model and its reduction conditions, the two realizations and the
base preimage of the slope remain inputs. This construction still has
fixed prime and degrees.

## One base realization suffices for a ground-ring tangent

[inert_base_realization](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertBaseRealization.lean)
takes the symmetry as two polynomials over the same ring as the
degree-p² map. Its tangent is −δ. The sign test uses Euler's criterion
in the residue domain, even if this domain contains no square root
of −δ. The square root needed for motion is constructed later in the
translated table ring.

The [initial-row map](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TangentRealization.lean)
transports the coefficients and supplies a base code for the slope.
The theorem chooses β and the local witness. A separate realization of
an integral extension and a supplied slope preimage are unnecessary
in this case. The ground-ring coordinates, good reduction and one base
realization remain inputs. Prime and degrees are still fixed in Lean.

## Constructing multiplication by an odd integer

[Kummer.odd_multiplication](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerCoordinate.lean)
gives an odd coordinate of speed n in a characteristic-zero domain
with v⁴ − 64 a unit. Its numerator is monic of degree n². The
construction uses a symmetric quadratic addition relation, selects
the correct formal branch by its tangent and proves coprimality and
the two degree bounds by a binary recursion.

[inert_base_realization](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertBaseRealization.lean)
now constructs the multiplication map. This version needs the unit
condition on the integral model itself. The construction is in Lean
for each fixed prime. The symmetry, model and base realization remain
inputs to the iPRA application.

## A sign without restrictions on the reduced parameter

The leading coefficient of the numerator of the multiplication
map is one. After both contractions it is the square of the velocity
multiplier. [sign_of_top](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OddMapSign.lean)
therefore gives a sign without the assumptions that the reduced
parameter is nonzero or its square fixed by the second Frobenius.

Both [inert_base_realization](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertBaseRealization.lean)
and [inert_realizations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertRealizations.lean)
now construct multiplication and use this sign test. Both require
the discriminant factor to be a unit in the integral model.

## Ramified prime tests from one integral realization

[`ramified_realization`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedRealization.lean) in the theta namespace treats a fixed prime p of degree 2r+1 and arbitrary positive precision term d. It assumes a normalized odd coordinate over an integrally closed domain, with nonzero speed y, 2 invertible and good reduction to the prime field with kernel (y). A realization in the weighted table must carry the curve parameter and speed to the specified constants.

Reduction selects a single nonzero residue multiplier before d is chosen. The projection kills the signed speed. The denominator reduces to 1, so dividing its tail by y gives both the coded sum and the correction with −4ρA = 2P′(0). The same realization supplies the scalar action, dilation, integral twist and ramified logarithm. The action, denominator, context change and theta lemmas are in Algebra.

This still requires an integral model and realizations for the desired parameters. The theorem fixes p externally and does not supply an iPRA derivation uniform in the prime or the global determinant argument.

## Constructing the realization at bounded precision

The [ramified](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedBoundedModel.lean) and [inert](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertBoundedModel.lean) criteria no longer need an input table map when reduction is to the prime field and iPRA proves d+d ≤ N for an external numeral N. The integral source hypotheses remain. The ramified speed must square to −p, and the inert base needs the specified quadratic tangent and nonsquare condition.

[Successive digits](../../../Derivations/Lean/IPRADerivations/Algebra/PrincipalResidueDigits.lean) give an integer polynomial modulo each power of the kernel generator. The [unique lift](../../../Derivations/Lean/IPRADerivations/Algebra/PrincipalResidueLift.lean) evaluates any such representative at a nilpotent solution of the same relation. [Table realization](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/PrincipalTableLift.lean) applies this to p or a square root of −p and reads the parameter from the initial coefficient.

The conclusion supplies a parameter code existentially. Its identification with the global source, construction of the required integral coordinates, and uniformity in unbounded precision and the prime remain open.

## Variable precision at a fixed prime

The [inert](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertSimpleModel.lean) and [ramified](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaRamifiedSimpleModel.lean) theorems choose one multiplier before the precision term. Both return the same tests as their bounded counterparts for every positive d, without a numeral bound on d+d. They require a [simple residue presentation](../../../Derivations/Lean/IPRADerivations/Algebra/SimpleResiduePresentation.lean) of the base. In the ramified case the source is a [quadratic extension](../../../Derivations/Lean/IPRADerivations/Algebra/RamifiedQuadraticBasis.lean) by a square root of −p.

The [scalar lift](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableSimpleLift.lean) uses a polynomial contraction in iPRA and inverts denominators nonzero at the chosen residue root. The [quadratic lift](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableQuadraticLift.lean) preserves the computed speed. The numerical prime, source ring, coordinate, and good reduction data are still external. These theorems supply a parameter code at each precision. Relating it to the common global family and making the construction uniform in the prime remain open.

## A common ground-ring tangent for the nonsplit cases

[The local model](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaLocalModel.lean) takes a simple presentation of a characteristic-zero local domain, a tangent of degree δ = 2r+1 and square speed −δ, and a smooth residue. At each fixed prime p equal to δ or with −δ nonsquare, it supplies the applicable tests at every positive precision. The multiplier is chosen before precision.

The [base ring](../../../Derivations/Lean/IPRADerivations/Algebra/SimpleResidueLocal.lean) is normal with kernel (p). In the ramified case we [construct the domain](../../../Derivations/Lean/IPRADerivations/Algebra/RamifiedRoot.lean) and [derive its normality](../../../Derivations/Lean/IPRADerivations/Algebra/RamifiedQuadraticLocal.lean) before applying the transferred tangent. Neither a separate ramified coordinate nor integral closure assumptions are needed here. This still presupposes a good presentation and a coordinate at the selected place.

## Degree seven at a family of inert primes

[The family theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertSevenFamily.lean) gives all three inert tests for each fixed prime p > 3 in the classes 3, 19, 27 modulo 28. It chooses the multiplier before the arbitrary positive precision term. [Quadratic reciprocity](../../../Derivations/Lean/IPRADerivations/Algebra/NegativeSevenResidue.lean) identifies those classes. The [local construction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticLocalTangent.lean) lifts a fourth root of 63 and recovers k with k² = 7, v² = 3k. A [Bézout identity and squared pullback](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticTangent.lean) supply the tangent.

This result takes no auxiliary ring, root, coordinate or table as input. It does not cover the inert primes congruent to 1 modulo 4, where 7 has no square root in the prime field. The earlier tests at 3 use a separate construction. The prime is still a Lean natural number, and the parameter has not been identified with the global source.

## Keeping the extra coefficients in the square action

[SepticUnitExtension](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticUnitExtension.lean)
constructs the two septic coefficients at variable odd prime p away from
3 and 7, even when 7 has no square root in the prime field. The construction
uses the degree 4D algebra and proves smoothness and the tangent identities.

[MonicSquareAction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/MonicSquareAction.lean)
allows that larger algebra in the translated action. Full reduction preserves
all 4D coordinates with the reduced relation while the leading row remains
p². The sign is chosen once on an integral model. An integral model mapping
to these coefficients is still needed for the extra residue classes, along
with the subsequent parameter and determinant arguments.

## The signed action in the quartic classes

[SepticSquareAction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareAction.lean)
proves `septic_square_action_classes` for every fixed prime congruent to
5, 13 or 17 modulo 28. A localized integral model maps to the computed
root of 63 in dimension 4(p²−1). Its signed action at p has leading
row p² in the full reduction. The nonzero multiplier is chosen before
the positive precision, truncation length and weight. This discharges
the model and action requirements from the preceding entry. Passing
to the weighted parameter and the determinant over the extended
coefficients remains open.

## Parameter input at the quartic primes

[SepticSquareInput](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareInput.lean)
proves `septic_square_input` for each fixed prime congruent to 5, 13
or 17 modulo 28. Lift a scalar square root of −1 and multiply by the
computed square root of 7. The resulting speed realizes the symmetry
in the same algebra as the signed square action. The full input
test now holds for every positive term d at precision p^(2d) and
any weight u, with the multiplier chosen before d. The weighted
dilation and subsequent logarithm and twist steps still have to
use the parameter (Z⁴ + δ) rather than the monic generator Z.

## Weighted dilation in the quartic algebra

[SepticSquareParameter](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareParameter.lean)
proves `septic_square_parameter` for each fixed prime in the three
classes above. The multiplier b is chosen before d. At every positive
d, use the full width 4(p²−1) at precision p^(2d). With X = Z⁴ − 63
and X^(p²−1) = −p/b, the rescaled curve parameter A satisfies
A(z) = Y(pz), Y(0) = 0 and Y = z + Y^(p²) + pW. Both Y and W are
computed by the terms in
[FilteredParameter](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FilteredParameter.lean).
The residue equation uses the reduction of the actual monic relation.

This gives the dilation and lifted parameter equation. The logarithm
and twist identities still need to be transported to this algebra,
followed by the determinant argument.

The same theorem now also proves index divisibility of the rescaled
translated coordinate. The proof keeps the coordinate change from
the original orbit descent.
[CurveDilationIndex](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveDilationIndex.lean)
transfers divisibility back through this change at arbitrary X.

## Quartic logarithm at all positive orders

For each fixed prime in classes 5, 13, 17 modulo 28,
[septic_square_log](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareLog.lean)
chooses a single unit parameter before the precision. The parameter
equation, twist, logarithmic second derivative and residue formula
then hold together at width 4(p²−1). The logarithm reduces to the
horizontal derivative at p−1 acting on the (p+1)st power of the linear
Frobenius series. Its short truncations vanish by order. Comparing the
result with the slope correction in this same algebra remains necessary.

## A common high-degree comparison

[projected_log_row_at](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ProjectedLogRows.lean)
proves the slope comparison above degree two for any positive period,
any rescaling element X and any coefficient width. Both the inert
and ramified comparisons use this result. At the quartic parameter,
the second derivative now gives the required comparison above p,
with p(j−1) still multiplying both sides. Removing the multiplier
while preserving the projection requires a correction at full width.

## Correcting each slope coefficient at full precision

[log_correction_row](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/LogCorrectionRows.lean)
takes a parameter satisfying X^(p²−1) = pU, an inverse of U, the
second derivative identity and the vanishing of the projected
logarithm through degree p. It computes an exact slope solution
through degree d, preserving all coordinates modulo p. Above p the
key inequality is j p^j p(j−1) < p^(2d). It allows the error to be
written as c p H for the derivative weight c, and the correction
uses X^(p²−1−(p+1)) U⁻¹ H. The program for all rows and the quartic
specialization still have to be assembled.

## Quartic correction program and twist

[septic_square_correction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareCorrection.lean)
chooses b before the truncation order d for each fixed prime in classes
5, 13 and 17 modulo 28. For every positive d the same X, curve
coefficient and quadratic correction give the integral twist, the
correction order, every exact slope equation and the full projected
coefficient table. The proof uses X = Z⁴ − 63 at width 4(p²−1).
The projection uses the actual reduced relation and the horizontal
derivative at p−1.

The [matrix-row substitution](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/QuadraticFrobeniusForms.lean)
and [change of coefficient table](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ProjectedTable.lean)
are available separately. Identification with the common global
coefficients, uniformity in the prime and the two determinant bounds
remain open.

## Quartic Fourier rows

[septic_square_fourier](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareFourier.lean)
chooses one correction program before the root, labels, weight and
copy count. For the primes and orders above it gives both order and
the projected gap formula for all rows of the same matrix, provided
d < p^B. The projection retains the full coefficient width.
Separation and normalization for a Gram calculation are separate
requirements. The global coefficient comparison and determinant
bounds remain open.

## Separation at period p²−1

[septic_square_orbit](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareOrbit.lean)
supplies the separated root and the averaging inverse in the same
quartic algebra as the correction, for any multiplier. This holds for
each fixed prime in classes 5, 13 and 17 modulo 28, including at
precisions given by terms. Matching the resulting Fourier sum with
the global coefficient family remains open.

## Quartic network and word reads

[septic_square_network](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareNetwork.lean)
uses the unit labels of period p²−1, all odd gaps below the cutoff,
and the return from width 4(p²−1) to width p²−1. For each fixed
prime p in classes 5, 13 and 17 modulo 28, the multiplier is chosen
before the order. At positive order d the same separated root and
program give the permutation and network projection for every copy
count and every r with d < p^r.

[septic_square_read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareRead.lean)
then gives simultaneous decoder equalities in a generated model for
all valid words and coordinates, with an arbitrary prefactor. These
are identities for the computed local source. They leave open the
comparison with one global coefficient family, integrality of its
target and treatment of an arbitrary prime term in the model.

## Removing the auxiliary root from the quartic comparison

[cyclic_evaluation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicEvaluation.lean)
uses the identity on the coefficient algebra to compute the whole
weighted Taylor sum by a cyclic trace. Its coefficients can lie in
the full extension. The [quartic exponent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareNetwork.lean)
can apply the linear return to this trace. Neither the exponent nor
the gap table takes a Fourier root as an argument.

[septic_square_comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareComparison.lean)
chooses the local data before the copies and the target program in
a generated model. It proves the network projection and reduces
comparison to [weightedSource](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaWeightedSource.lean).
This asks for integrality of the scaled target and a single choice
of presentation and prefactor matching its whole normalized vector
at every valid word. It is the same comparison used at three.
No such global family is supplied here.

## A changed-row estimate at the quartic primes

[septic_square_product_floor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareFloor.lean) chooses a multiplier coprime to the fixed prime and an exponent program independently of the target vector. For positive trace height below the cutoff it feeds the quartic comparison to the selector estimate. At height zero the integral part of the source hypothesis suffices. Matching the target with the weighted source, paying the selector tariff and assembling the global family remain open.

## Returning the quartic coefficients before the cyclic sum

[observed_linear_trace](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicLinearReturn.lean)
moves the return through the cyclic sum and the Taylor expansion.
Each moment lifts from the base, so a coefficient in the full extension
can be returned before acting on that moment. This uses linearity over
the base and does not assert that the return preserves products.

[squareTrace](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareNetwork.lean)
now computes the sum at width D instead of 4D. The final extension
presentation is still used to construct the program but is absent
from the trace, edge table and target test. Identifying a simultaneous
prefactor and a global rational source remains open.

## Index divisibility in the quartic extension

[septic_square_network](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareNetwork.lean)
now supplies the quadratic parameter and a proof of `squareIndex`.
For each fixed prime in the classes 5, 13 and 17 modulo 28, each
positive order and arbitrary extension parameters, the corrected
curve in width 4D has coefficient j divisible by p^j for every
j through the order. The logarithm program is exactly the one used
by the network. The proof uses the internal twist with its inverse
norm and the projected slope rows at the same precision.

This is divisibility before applying the linear return. The returned
Taylor program still needs to give a simultaneous match to the
global source after multiplication by a prefactor.

## The quadratic correction at the quartic primes

[Tangent realization](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TangentRealization.lean)
retains the image of the linear coefficient of the denominator.
For [the degree-seven map](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticInternalTests.lean)
this is 2K, where K = a²/3 and K² = 7.
The same h used in the integral twist now satisfies 7h = −pK.
The proof cancels two in the odd modulus. It never divides by p.

The [network certificate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareNetwork.lean)
keeps that equation alongside index divisibility. This specifies
the weight needed for a change of scale with square −2K. It does
not yet identify the resulting product with the global source.

## The top degree of the quartic product

[corrected_cyclic_top](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CorrectedCyclicProduct.lean)
combines the univariate divisibility test with the trace of the
Taylor sum. For any residual table, it gives a single prefactor
before a word is chosen. On every word of top degree the resulting
exponential product agrees with the original product on the rows.

[septic_square_grid](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareGrid.lean)
applies the identity to the orbit and index witnesses from the
network construction. The exponent in width 4D returns to the
trace in width D. This leaves the return of the product and
comparison with the global rational family open.

## The quartic scale

[septic_square_scale](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareScale.lean)
constructs the change of variable at any positive precision for
the three quartic classes. It only needs the root equation and
the weight equation from the previous construction. Lift the
ratio −2/3 directly if it is a square in the prime field. Otherwise
divide the ratio by seven, lift a square root of that ratio and
multiply by K. The resulting w satisfies 3w² = −2. Thus z = wa
has fourth power 28, the linear coefficient becomes −42 and the
quadratic numerator becomes 2p. No larger extension is needed.

## One rational series for the quartic classes and three

[SepticSquareSeries](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareSeries.lean)
gives a fourth root of 28, its inverse and a full univariate table identity
at arbitrary positive precision and truncation order. The signed history has
forcing 56 and linear term −42. Cancelling the clearing factor identifies the
quadratic exponential with the one presented by 6/3 at three. This leaves
the passage through the Fourier rows and the return to the base algebra.

## A common change of variable on the quartic grid

[septic_square_rescale](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareRescale.lean)
chooses the scale before the network and any residual table. After the
inverse change on the residual, every top-degree word of the rescaled
source agrees with the product formed from the fixed rational series.
This still takes place in the extension. The rational descent at period
five uses primality, which is unavailable for period p²−1.

## The queries from a positive definite metric

[definiteNorms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryDefiniteNorms.lean)
removes the frame from the criteria in "The two queries from caps on
the columns of one frame" of the report. The factorization
by first positive pivot and Schur complement, which that section
lists as not written, is now
[RationalSymmetricFactorization](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSymmetricFactorization.lean)
with Hadamard's bound in
[RationalPositiveDefiniteHadamard](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPositiveDefiniteHadamard.lean).
Each query now asks for a symmetric rational metric H whose Schur pivots are
positive, a basis Y with nonzero determinant, and for each i < m a
cap a(i,q)/g(i,q) on the i-th diagonal cell of YᵀHY, that is on
the squared length of the i-th column of Y in the metric. The
Schur-complement factorization gives Q ≠ 0 for the determinant Q of
YᵀHY and Hadamard's bound by the product of the caps.
`definiteNorms` asks for the logarithmic price of that product and
gives `gramNorms` (`gram_of_definite_norms`, `rh_of_definite_norms`);
`definiteCeilings` asks for one comparison of natural numbers and
gives `ceilingNorms y true` (`ceiling_of_definite_ceilings`,
`rh_of_definite_ceilings`). No weights, no frame, and no reading of
the columns in a frame are needed. The metric, the basis, the caps
and the stack estimates remain inputs; nothing is discharged.

The size bounds the criteria use are now outside `GRH`.
[RationalLogarithmRate](../../../Derivations/Lean/IPRADerivations/Analysis/Logarithm/PositiveAxis/Bounds/RationalLogarithmRate.lean)
holds the formula `under` (D·log(A/B) ≤ a) with its product, power,
rescaling and weakening rules, `rational_under`, and the exponential
ceiling `top`/`bottom` with `paid`, `ceiling`, `fits` and
`under_of_ceiling`.
[RationalGramLogBound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramLogBound.lean)
holds all Gram size bounds (`certified_under`, `factored_under`,
the per-column ones) and `symmetric_positive_gram_under`, which is
the composition `gram_of_definite_norms` performs. The modules
`TerminalRateCeiling`, `TerminalRateProduct` and
`TerminalDeterminantGram{Cap,Factored,Column}` keep the old names as
abbreviations, so the criteria compile unchanged.

## General linear algebra for the global family

Thirteen general modules under `Analysis/LinearAlgebra` supply exact
algebra that the section on the common global family lists as missing.
No module under `GRH` imports any of them, directly or through other
modules.

The Hermitian calculation made rational.
[RationalStarAlgebraTraceForm](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalStarAlgebraTraceForm.lean)
presents a commutative rational \*-algebra K of dimension h by its regular
representation, defines the basis trace Gram matrix T with entries
tr(L(C_i)E_j), and the block trace metric `traceForm T G v h` = (I_v ⊗ T)G
of a block matrix G. `determinant_traceForm` gives
det(traceForm T G) = det(T)^v · det(G).
[RationalBlockAlgebraDeterminant](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockAlgebraDeterminant.lean)
eliminates block by block (iterated block Schur complements, with a
primitive-recursive pivot search) when K is a field, and proves
`determinant_eq_algNorm_blockAlgDet`: the rational determinant of a
K-linear block matrix is the norm N_{K/ℚ} of its determinant over K.
With `determinant_traceForm_blockAlgMat` this gives the two displayed
identities det H₀ = Δ^v N(det G) and det Y = N(det B), with Δ = det T,
for metrics and maps given in the regular representation. The
archimedean bound at each embedding of K, with its combination of
conjugates, is still not in the library.

The local consequence.
[RationalLocalSmith](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalSmith.lean) proves a p-local
Smith normal form for every p-integral rectangular rational matrix
(`local_smith_normal_form`: unimodular L, R, diagonal with a divisibility
chain), and [RationalLocalInversion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalInversion.lean)
extends it to matrices that are not p-integral, inverts p-locally, and
shows that a matrix with determinant of valuation zero is in GL_m(ℤ_(p)).
[RationalLocalLifting](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalLifting.lean) has the
intersection of two full lattices with
v_p(det(A ∩ B)) + colength(A + B) = v_p(det A) + v_p(det B)
(`latticeInter_val_add_sum_eq`), the colength drop of a stack whose last
elementary divisors are divisible by p^d, and
`symmetric_cholesky_det_shift`: for a symmetric metric H with positive
pivots, v_p(det H) = v_p(det D) − 2·(the summed pivot denominator
valuations), where D is the diagonal of pivots. The other modules of
`Local` (`RationalMatrixAlgebra`, `RationalBlockMatrices`,
`RationalElementaryMatrices`, `RationalPrimeValuationOrder`,
`RationalPivotElimination`) are the matrix calculus beneath these.

The lift chain.
[RationalLiftChainExchange](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLiftChainExchange.lean)
takes a triangle of finite rational spaces with metrics, forward lifts,
descents, adjoint partners and cleared scalars (`LiftTriangle`, valid by
`LiftTriangleValid`). `gram_triangle_exchange` identifies the node Gram
matrix M(0, m), up to the products of the cleared scalars, with the
transposed product of the stems times the base metric G₀. So
`determinant_lift_chain_exchange` and its valuation form express
det M(0, m) through det G₀ and the stem determinants.
`good_subspace_lift_chain_exchange` restricts this to a subspace E that
every stem maps into itself.
[RationalBlockAlgebraLiftExchange](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockAlgebraLiftExchange.lean)
repeats the exchange over K with norm determinants. For p-integral G and
T it also gives the floor v_p(N(det_K(B*GB))) ≥ 2·colength(B) − w·v_p(det T)
(`val_algNorm_traceForm_ge_two_rowLatticeVal`).
[RationalBlockSchur](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockSchur.lean) has the 2×2 block
Schur determinant and uniform h×h block grids.

A root-free energy bound.
`metricProjector_quadEnvelope_rank_lower_bound` (same module): for the
metric adjoint A† of A, D = s·AA† and the projector P onto the image of
A, tr(Q₀(2D − D²)) ≤ tr(Q₀P) for every orthogonal projector Q₀, and
tr(2D − D²) = N − tr((s·A†A − I)²) exactly. This has the form of the
energy steps in the proof of the root-free greedy lemma. It uses no
square root, but the moment inequalities and the gain 199/200 remain
open.

These are general statements. They do not construct the spaces, the
lifts, the metric of an actual family or its short columns, and none of
them is applied to one. `Prf PRAAx [] RiemannIPRA.RH` is not proved.

## Fourier products at composite periods

[cyclic_grid_selection](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicGridSelection.lean)
requires a polynomial with constant coefficient one vanishing on every
nonprimitive power. On primitive powers reindexing gives the same product,
so the weighted trace recovers each entry. The only division is by the
period, a unit for the quartic grid. Constructing the polynomial and a
rational version of the coefficient read are separate steps.

## An explicit selector for each fixed period

[cyclic_grid_differences](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicGridDifferences.lean)
discharges the selector hypothesis for any fixed integer period M ≥ 2.
The period term only needs an iPRA proof that it equals M. The prime
divisors are chosen in Lean, while the evaluation exponent, precision,
matrix dimensions and root remain variable inside the derivation.
For the quartic grid one takes M = p²−1 at each external prime p.
The result computes a scalar read in the residue algebra. A lift of
that read to rationals is still needed.

## A rational Fourier product at a variable period

[rational_cyclic_grid](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalCyclicGrid.lean)
compares a single rational word table with the matrix product at any
prime-power precision satisfying the bounds and input condition. It
uses neither the lifted Fourier root nor the target algebra in the
rational definition. Subtraction in the selector adds no new clearing
factor. The rational table is masked off word support, which allows
the product and power lemmas to apply directly.

## Top-degree reads for the quartic source

[septic_square_grid_read](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareGridRead.lean)
combines the rescaled correction with the rational Fourier calculation.
For each integral residual table it computes one prefactor before any
top-degree word is chosen. The value is a rational power read with no
dependence on the extension or the chosen root. It gives scaled entries
in the extension and separately returns the exponent. The comparison
with the global coefficients and the passage to a network source with
an admissible error remain open.

## A single prefactor for the unscaled quartic target

[septic_square_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareTarget.lean)
gives the integral and normalized coefficient inside the algebra of
width 4D using a parameter of degree D. The word condition and the
rational equality are internal implications. Thus the prefactor is
chosen before adding either hypothesis to the context. For d = 4j
the rational comparison divides the raw read by 28^j. In any degree
there is also a branch for two zero values. The global rational
comparison and the expression of the exponent as a perturbed coupling
are still required.

## Quartic comparison from a rational grid

For any fixed prime congruent to 5, 13 or 17 modulo 28,
[septic_square_grid_comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareOriginalJet.lean)
takes the rational grid match at positive degree below p^r. The input
is one table integral at p, chosen before the word. For every word
the target is the grid value divided by 28^j when d = 4j, or both
values vanish. At degree zero only scalar integrality is required.

The proof uses the width 4D algebra with D = p²−1 and projects all
4D coordinates to compute the error. The root and perturbation still
have degree D. This supplies the original jet without a separate
compatibility assumption on the exponential.
[septic_square_grid_floor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareGridFloor.lean)
applies the comparison at the trace height computed from the changed
row. It assumes the rational match, the cutoff, the column and counting
conditions, the charge bound and the selector inequality. Identifying
the actual global coefficients and proving these bounds remain open.

[septic_square_slice_floor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareSlice.lean)
reduces the rational comparison to one integral constant at degree zero
and a common prefactor only for a positive degree having a nonzero value.
For the latter case the degree must be four times an exponent shared by
the slice. The denominator is 28 to this exponent. The zero prefactor
handles every vanishing slice. The general
[trace lemmas](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalWordSliceTrace.lean)
allow a normalized sum with vector or matrix weights as input.
Construction of the samples for the global coefficients remains open.

[cyclic_grid_prime_product](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CyclicPrimeSelector.lean)
recovers the modular Fourier grid at an internal period m ≥ 2.
Bounded induction tracks the shifts annihilated by i! through stage i.
At a nonprimitive frequency h the factor for the least prime dividing
gcd(h,m) kills the product. Neither the period nor a list of its prime
divisors is external. The rational version
 [cleared_prime_product](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/RationalPrimeDifferences.lean)
 uses cyclic shifts by basis vectors and clears with denominator one.
 The period in the rational grid and the prime in
 [septic_grid_power](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticGridPower.lean)
 are internal terms. The latter assumes primality, p ≥ 3 and an orbit
 seed. Constructing the orbit and the septic curve data for an arbitrary
 prime of the model remains open.

[septic_square_orbit_at](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareOrbit.lean)
constructs the separated orbit of length p²−1 at arbitrary positive
precision. Primality, p ≡ 1 mod 4 and the absence of a square root
of −7 modulo p are internal hypotheses. The remaining work includes
deriving that last test from the progression and making the scale,
curve action and correction uniform.

[primitive_log](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimitiveLog.lean)
computes a bounded discrete logarithm for every unit at an internal prime.
[QuadraticLog](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/QuadraticLog.lean)
shows that excluding roots of X²+c forces the logarithm of −c to be odd.
[primitive_log_lift](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimitiveLogLift.lean)
lifts the equality up to a square at every positive precision for odd p.
These are the scalar identities for constructing the quartic change
of scale uniformly.

[RepresentedSquare.all_units](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ScalarSquareClass.lean)
constructs a fixed coefficient squaring to an arbitrary scalar unit
when a root of a nonsquare is available. The prime, scalar and
precision are iPRA terms. The argument first recovers a square root
of the primitive lift from an odd logarithm.
[septic_square_integer_at](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareInteger.lean)
now gives the scale, its inverse and the weighted integer rows under
internal primality, p ≡ 1 mod 4, the root exclusion for X²+7, and
the curve and weight equations. The action giving the correction
program still uses an external prime.

[SepticSquareIndex](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareIndex.lean)
separates the curve calculation from the network. Given the correction
index, the quartic rescaling, rational grid read and
[septic_square_target](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareTarget.lean)
now accept an internal prime p with p ≡ 1 modulo 4 and X²+7 rootless.
The choice of multiplier and correction index still depends on
a fixed prime. The original jet uses the three numeral classes there.

[septic_square_conditions_at](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/NegativeSeven.lean)
derives both p ≡ 1 modulo 4 and the root exclusion for X²+7 from
the internal disjunction p ≡ 5, 13 or 17 modulo 28 and primality.
Quadratic reciprocity reduces the calculation to the seven possible
roots modulo 7. Only this small modulus is fixed. The signed action
on the translated curve still requires a separate argument.

[QuarticAction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareAction.lean)
isolates the remaining external input to the quartic correction. At
each order d and precision 2d the curve must admit an action whose
reduction starts at p² with the same unit multiplier for all orders.
The multiplier is chosen before the monic parameters.
[septic_square_presentations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareNetwork.lean)
now works at an internal prime in the three classes given this action.
The numeral-prime construction discharges that hypothesis in the
original jet. Constructing the action at an internal prime is still open.

[scalar_action_map](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ScalarActionMap.lean)
shows that forming the multiplication polynomial commutes with any
coefficient homomorphism. The second-coordinate polynomial is fixed by
unit reduction. This allows the leading row to be computed directly in
the residue algebra, even though the action itself is used at precision
2d. The leading row calculation is still required.

[quartic_action_of_leading](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareLeading.lean)
reduces the uniform action to a calculation in the fixed-width
algebra over the residues modulo p with generator A and A⁴ = 63.
The remaining test asks for the multiplication-by-p polynomial to
vanish below p² and have the same nonzero scalar coefficient at p²
whenever that row is present. The projection, evaluation into width
4(p²−1) and the full translated action at precision 2d are proved.

[quartic_action_of_leading](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareLeading.lean)
now needs only one order. In the width-four ring with A⁴ = 63
modulo p, compute the polynomial of multiplication by p through p².
It remains to prove that its first term is bT^(p²) with b a scalar
unit. [scalar_leading_extend](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ScalarActionPrefix.lean)
transfers this one test to every truncation. The proof uses the cubic
equation to show that further iterations preserve the shorter result.

## A quartic estimate for a prime term

[septic_square_slice_floor_at](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaSepticSquareSlice.lean)
allows the prime to vary with the model. The proof uses
[QuarticPrime.of_test](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuarticPrime.lean)
to accept one formula asserting primality, the residue class and a
leading term bT^(p²) with p ∤ b. For a prime numeral the previous
unconditional action still applies. The zero and constant slices
use primality in the maximal theory alone. The uniform leading
coefficient proof, the live rational slice comparison, the column
and count bounds, the cutoff and the tariff estimate remain inputs.

## The minimum fee of a rectangular system of rows

[optimal_gram_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGramDefect.lean)
computes a maximizing shift from the final Smith exponent. At that
shift the filtered gain equals the difference of the quotient and row
lattice valuations. The defect d is the valuation of the determinant
of the kernel on the auxiliary columns and is nonnegative.
[valuation_row_gap](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantFeeGap.lean)
and [minimum_menu_fee](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantMenu.lean)
identify the least fee over all shifts for this filtered construction
with the exact valuation row plus 2HSd, where H is the square of the
base log denominator and S the far factorial. The metric and basis
must be nonsingular. For each prime, local_stacks_of_menus needs a
full-column-rank row matrix and a bound on that minimum fee. The
choice of rows and a joint bound across primes are open.

## One computed basis for both bounds in an ordinary query

[rh_of_completed_norms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCompletedNorms.lean)
reduces the iPRA judgment to completedNorms at the cutoff and twice
the cutoff. Start with a positive definite symmetric metric of size
hv and hr columns with positive Gram pivots. The
[basis completion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrthogonalBasis.lean)
adjoins coordinate vectors. A squared length cap for the initial
columns and a diagonal cap for the metric give the size estimate with
multiplicities hr and hv − hr. The completed basis is nonsingular.

The [minimum fee calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantMenu.lean)
uses exactly that basis at every prime on the schedule of its Gram
determinant. The metric, initial columns, rank fraction, caps, local
full-rank row systems and budget inequalities remain to be supplied.
Neither query has been proved.

## A local estimate before completion

[completed_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalShortBlock.lean)
bounds the optimal gain for a completed basis below by
μ(TV) − μ(T) − cb. Here V is the original short block, T a full-rank
matrix of rows with p^b T integral, c the number of added columns,
and μ the valuation of the row lattice. The estimate uses
[column selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectedColumns.lean)
to clear the auxiliary columns, and the
[filtered lattice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCompletionGain.lean)
to compare gains. The bound still needs suitable V and T and a
weighted estimate of their contributions.

## A computed price without local choices

[rh_of_coordinate_norms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCoordinateNorms.lean)
uses the [identity rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCoordinateGain.lean)
at every prime. For a positive definite metric H and initial columns V
with positive Gram pivots, the
[price program](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantCoordinateRow.lean)
uses v_p(det H) + 2μ_p(V) as the lower bound on the Gram valuation.
Here μ_p(V) is the valuation of the lattice spanned by the rows of V.
The actual Gram determinant still fixes the mesh and horizon.

This sufficient condition requires no local row witnesses or local fee
inequalities. A different row system may give a better bound. The
metric, short columns, rank, caps and joint estimates on the computed
sum at both cutoffs remain open.

## The local price calculus

Seven more general modules under `Analysis/LinearAlgebra/Local` compute
the quantities of the section on the price of the Gram determinant from
a rectangular row matrix, instead of taking exhibited square matrices.
[RationalLocalLattice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalLattice.lean)
defines the row lattice valuation μ_p(T) from the Smith form, the
auxiliary cost β_p(T, Z), the filtered cost t_p(T, Z) = μ_p(T) + β_p(T, Z)
and explicit bases of L(T) and L^Z(T). It proves the lemma on the exact
cost of auxiliary integrality and the stack theorem (`stack_det_floor`,
`stack_gram_floor`), in which only the rows and the carry of the
selected block are inputs.
[RationalLocalClearing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalClearing.lean)
has the least clearing cost of a matrix.
[RationalLocalOptimalCarry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalOptimalCarry.lean)
has the least carry e_min(k) and its optimality, the single-block
dominance comparison, the invariance of 2t_p − v_p(det H) under a change
of target coordinates, and the monotonicity of the filtered gain in the
row menu.
[RationalLocalDefect](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalDefect.lean)
has the two defect identities, the quotient identity for J and the
identity for J_k(T) with its stabilized ceiling.
[RationalLocalExceptional](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalExceptional.lean)
has the exact inclusion at exceptional primes, the layer count of the
Smith exponents and the truncated length test.
[RationalBlockTriangular](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBlockTriangular.lean)
has block triangular determinants.
[RationalLocalGramBridge](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalGramBridge.lean)
states the resulting bounds g + 2(uk − e − t) ≤ v_p(det(BᵀHB)) for one
m × m basis B split into u selected and c auxiliary columns.

The price section now names, after each finite argument, the theorem
that proves it. Its list of results on paper keeps only the proposition
on the loss of the split form, the edge conditions and the count at
exceptional primes, which concern the family, and the cancellation
identity of the joint estimate. Each Gram bound concludes the first
clause of `localStacks` at u = hr. `TerminalDeterminantMenu`, of the
entry on the minimum fee of a rectangular system of rows, makes that
substitution through
`optimal_gram_gain`. It was the first module under `GRH` to import the
local modules. The query modules of the entries after that one build
on it.

An independent check. Twenty-three general modules compile, with the
619 modules beneath them that were out of date in a local cache. They
are sixteen under `Local` (including `RationalGramDefect` of the
entry on the minimum fee), five under `Matrices`, `RationalDeterminantGramMatrix`
and `RationalPositiveDefiniteHadamard`. None failed. Every declaration
of the twenty-three modules was traced through its type, its value and
the constructors of its inductive types. The 1,475 theorems reach no
axiom other than `propext`, `Classical.choice` and `Quot.sound`: no
`sorryAx` and no new axiom. The modules under `GRH` that use them were
not compiled here.

Thirty-one more general modules had never been compiled here, most of
them added or moved out of `GRH` later on 15 December: nine under
`Local`, thirteen under `Matrices`, four under `DifferenceTensor`, three
under `RationalArithmetic`, `RationalGramLogBound` and
`RationalLogarithmRate`. They compile against the cached objects of
their imports, which were not rebuilt. Together with the
other `Local` modules (fifty-one modules, 1,288 theorems) they reach no
axiom other than `propext`, `Classical.choice` and `Quot.sound`. The same
holds for sixty-two general modules added or moved in the evening
(497 theorems), compiled in the same way: most of them the finite
difference tensor moved from `GRH` to
`Analysis/LinearAlgebra/DifferenceTensor`, the cyclic recovery modules
`RationalCyclic*` under `Matrices`, and the selected-range and
idempotent-trace modules.

`RationalCyclicOrbitTrace` did not compile at `8055ddc5f`: it opened
`le_of_natCode_le` of `RationalOrthogonalBasis` as a private name after
a merge had made it public. `01542520c` fixed it within minutes. At
that commit the changed `RationalOrthogonalBasis`, the new cyclic,
greedy-selection and selected-trace modules, and their direct
importers compile. So do `TerminalDeterminantFeeGap`,
`TerminalDeterminantMenu` and `OrdinaryQueryCompletedNorms`, after the
two modules they need that `cf225a17d` changed
(`TerminalDeterminantValuationNet`, `OrdinaryQueryCeilings`) and
`OrdinaryQueryGramNorms` were recompiled. The eleven modules of this
paragraph have 252 theorems, including `rh_of_completed_norms`, and
reach no axiom other than `propext`, `Classical.choice` and
`Quot.sound`. Ten more new or changed general modules (the greedy,
absorbed and translated cyclic tests, `RationalEnergyBudget` and the
changed `RationalGreedySubspaceSelection`, 116 theorems) compile in the
same way with the same three axioms, and so do fourteen more on
averaged, compressed and projected energy, induced metrics and block
moments (75 theorems).

These are general statements about arbitrary coded matrices. They do
not construct a row menu, a common carry or uniform bounds for t, e and
g for the actual family. `Prf PRAAx [] RiemannIPRA.RH` is not proved.

## Optimality with a uniform denominator on the auxiliary columns

[short_gain_le and short_gain_identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalShortGainOptimal.lean)
show that the greatest possible value of μ(TV) − μ(T) − cb over all
full-column-rank T with p^b T integral is μ(V). The identity attains it
with b = 0. The proof uses a
[Smith completion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSmithCompletion.lean)
at the test prime. Its auxiliary columns are integral there and its
determinant has valuation μ(V). This test completion can vary by prime.
The global basis in the ordinary query stays fixed.

Thus improving the gain over the coordinate criterion requires a
finer estimate, for example the filtered cost on the actual auxiliary
columns. The joint price estimate for the RH family remains open.

## Selecting columns from a redundant list

[The selection criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySelectedNorms.lean)
uses the least integer r satisfying the fraction K/(K+1) of dimension v.
Given a list of short columns, it takes the first h·r independent
columns accepted by orthogonalization. The proof transfers the squared
length cap to this block and supplies positive Gram pivots. It still
requires a lower bound on the number accepted, the metric and size
estimates, and the joint budget for this particular completion.

## Two trace tests for ordinary column pools

[The trace criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTraceNorms.lean)
admits two tests for u independent columns of a possibly redundant W.
For a self-adjoint D = WB, it suffices to show tr(D²) > 0 and
u tr(D²) ≤ tr(D)². Alternatively, with k source columns, a nonsingular
symmetric source form and E = s W† W − I, it suffices to show
u ≤ k − tr(E²). Both tests use the projector on the accepted columns.
The estimates for an actual W and the joint budget remain open.

## The auxiliary lifting lemma and its converse

[The lift bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalLifting.lean)
applies to p-integral combinations W = CT of the given rows with WY = 0
and WZ integral and nonsingular. The filtered defect is at most the
valuation of det(WZ). [The minimizing coefficients](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOptimalKernelLift.lean)
use the last c rows of a Smith transform after filtering. They satisfy
the same test and attain the defect exactly.
[The fee comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantKernelLift.lean)
transfers both results to the ordinary determinant price. This identifies
the optimum for fixed rows. Its weighted sum for the intended rows still
needs an upper bound.

## Paying for a subfamily before selecting it

[The clearing cost](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectedClearing.lean)
of the image of the selected columns under a rectangular matrix is
bounded by the cost for the whole pool. For u selected independent
columns, [their row lattice valuation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPoolValuation.lean)
is at least ub − e if clearing the pool scaled by p^(−b) costs at most e.
[The local fee comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantPoolFee.lean)
uses this bound at any prime. It leaves the construction of the pool
and the estimates on its cost, norms, rank and weighted budget open.

## Clearing a variable number of translates

[Two blocks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClearingSum.lean)
can be cleared by the block diagonal of their individual clearings.
[Internal induction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClearingBlocks.lean)
combines t blocks of width k with allowance e per block into a bound et.
[The image theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClearingImages.lean)
applies the same bound after a common rectangular map and column selection.
For scalar maps, carryCost_images supplies the cost hypothesis of
coordinate_le_pool_fee. Estimating the cost on each actual translate
remains necessary.

## A rational integral source on the difference grid

[The rational grid matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/RationalDifferenceMatrix.lean)
has c z^f independent columns in c (z+1)^f rows. Its real-axis embedding
equals the Gaussian tensor table as a code. The entries are integral at
every prime. [A computed left inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLeftInverse.lean)
gives positive Gram pivots for any positive definite rational metric.
This concerns the grid source. Projection to the target and estimates
after the lifts remain to be proved.

## Width-independent length of the integral grid columns

[The simultaneous result](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/RationalDifferenceCap.lean)
proves full column rank, integrality at every prime and a squared
Euclidean length cap of 2^f. The estimate is independent of both
the side length and the number of copies. Each zero-padded difference
increases the sum of absolute values by at most twofold. The entry
bound by one turns that estimate into a bound on the sum of squares.
This is a source estimate. The metric, translations and lifts of the
ordinary queries still need their own estimates.

## Projecting the grid source

[The projected grid](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/ProjectedDifference.lean)
uses a map A with pulled-back metric sI followed by a metric projector P.
For the integral difference matrix X the output PAX has squared length
cap s·2^f. For any rectangular stack of tests T, clearing TPAX costs
at most the cost of clearing TPA, hence at most the costs for TP and A
combined. The cost comparison alone requires no isometry hypothesis.
The actual RH maps and the rank of the projected family are still open.

## Dimension loss for the actual grid at the arithmetic parameters

[The short grid theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadRamifiedSource.lean)
uses the ordinary base b, f ≤ b and b^9 ≤ z+1. With d = c(z+1)^f,
s = c z^f and K the ordinary rank factor, it proves
2(K+1)d ≤ 2(K+1)s+d. Thus the same s integral columns with squared
length cap 2^f satisfy rankFraction relative to d. This calculation
is before projection. The rank comparison in the final target and the
size and local estimates after projection and lifting remain open.

## Rank after one projection

[Projected rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectedRank.lean)
bounds k+r by q+L, where q is the actual pivot count after projecting
k independent columns onto an r-dimensional subspace of dimension-L
ambient space. The proof bounds the two parts of the squared
Hilbert–Schmidt norm of the source projector separately.

[Projected grid](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadProjectedSource.lean)
combines that count with the local clearing and squared length bounds
on one matrix. For the ordinary parameters it proves rankFraction
relative to r when 2(K+1)L+d ≤ 2(K+1)d+2r. For L = d this requires
only d ≤ 2r. No such dimension inequality has been established for
the intended RH spaces. A sparse target may still need many translates.
The actual map and the required local expansions remain open.

## Exact cancellation on grid lines

[Each incidence row](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/RationalDifferenceLine.lean)
B for a grid line satisfies BX = 0 on the rational source X. Thus for
a [test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/ProjectedDifferenceTests.lean)
TPA = U + HB, one has T(PAX) = UX even when H has denominators.
The cost is bounded by that of U, and an integral U gives an integral
output. The equality composes across lines. This is a sufficient
cancellation rule. Identifying the terms in the actual local expansions
and bounding the remainder are still necessary.

## Squared lengths on a lifted grid

[Signed combinations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCombinationCap.lean)
of columns of squared length at most a have squared length at most
a times the square of the sum of absolute coefficients. This uses
metric Cauchy–Schwarz on the entries of the Gram matrix.

For [the lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/DifferenceLiftCap.lean)
T of the projected columns Y = PAX, an equality TY = UX on the grid
and a squared column bound a on U give a·4^f on TY. This uses the
same restriction as the local test and imposes no isometry condition
on U. The upper and lower chain identity for the actual lift, the size
of U, and the comparison with the scheduled budget remain open.

## Recovering a grid one axis at a time

[Prefix sums](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/DifferencePrefix.lean)
invert a transposed difference on a row with zero sum. The
[descent lemma](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/DifferenceTraceDescent.lean)
shows that each remaining zero line sum survives the inverse. The proof
starts at the zero boundary and computes the next line sum from its
predecessor. All entries stay signed integers.

## Integral span on the full product grid

[The recovery program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/DifferenceRecovery.lean)
now works for variable f. Given zero sums along each axis, integral_span
expresses every signed entry as a linear combination of the original
short columns with one common vector of signed integer coefficients.
Conversely tensor_constraints proves that every such combination
satisfies all the line conditions. This settles the integral spanning
claim on a product grid. Identifying the actual ramified source with
such coordinates, including any stabilizers, is a separate obligation.

## Exact rational kernel and factorization

[The matrix solver](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/RationalDifferenceRecovery.lean)
proves kernel_iff_solved in iPRA. Write X for the short difference
matrix. All line tests on a rectangular matrix Y vanish precisely when
X times the computed coefficient matrix equals Y. An arbitrary supplied
common denominator D works, and solveAt_integral preserves integrality
at each prime avoiding D. The default solver clears the transposed input
to compute a common scale. No bound for the intended RH maps follows
from this factorization alone.

## Exact cost on the source lattice

[Source saturation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/DifferenceSaturation.lean)
proves that X B has exactly the clearing cost of B at each prime.
The computed numerator scale avoids every prime of integrality of the
original entries. Full column rank makes the recovered coefficients
unique as rational values. This permits pulling an integral right
clearing matrix back through X without increasing its determinant
valuation. In particular solve_cost identifies the price of each
array in the line kernel with the price of its coordinates. It makes
no such assertion for a projected image.

## Exact testing of the full line kernel

[Restricted costs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/DifferenceRestrictedCost.lean)
quantify in iPRA over every integral input matrix of arbitrary width
in the line kernel. The short basis attains the largest local clearing
cost after any test. For rational inputs the excess is at most the
cost of the input itself.
[Projected tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/DifferenceTensor/ProjectedKernelTests.lean)
give the same optimality for the actual matrix product T P A on the
grid and extend an equality there to every solution of the line equations.
The value of this maximum for the arithmetic lift still needs an estimate.

## Ramification for a cyclic action without a freeness hypothesis

[cyclic_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicPrimitive.lean)
proves the rational matrix version of the single-generator identity in
ShortColumns.lean. For T of period dividing i > 0, the sum S of its
first i powers kills Y exactly when (I − T)(B / i)Y = Y, with B the sum
of all proper prefixes. The identity (I − T)B + S = i I also records
the numerator before division. The result applies to actions with
stabilizers. It does not identify the level action or give local
integrality at primes dividing the period.

## Joint cyclic ramification over the rationals

[kernel_eq_image](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicKernel.lean)
proves the rational matrix analogue of ramifiedSourceForms_eq_range
in iPRA. The number of generators, common period and input width
are variable. Every column in the image satisfies every orbit equation.
For the converse the computed preimage applies the sections in reverse
product order. Even this direction alone needs only commutation and
a positive summation length. No free action is assumed. Connecting the
operators to the level and controlling the integral source remain open.

## Integral difference columns for arbitrary cyclic actions

[The local bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicCost.lean)
applies to f commuting integral generators of common period i > 0.
For k integral columns in their joint kernel, the clearing cost after
a test exceeds that of the tested product of differences by at most
k f v_p(i). The proof clears the reversed product of sections by i^f.
Away from divisors of i the integral difference columns realize the
maximum. At the remaining primes this gives an upper bound. The
stronger grid theorem still gives exactness at every prime in the
free grid model. No identification with an arithmetic level is used.

## Squared lengths for cyclic difference columns

[product_cap and reduced_cap](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicColumns.lean)
bound the squared lengths after a rectangular map U by 4^f times
the cap on the columns of U. Each generator must preserve the form
pulled back from the target by U. Only the target form needs to be
positive definite. Equality on the product of differences suffices
to transfer the bound to another map. The local and metric estimates
now concern the same product. Applying them to the level still needs
a concrete action, its compatibility with the metric and a bound
on the original columns.

## Rank of a retraction

[trace_of_retraction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSelectedRange.lean)
identifies the trace of W B with the number of selected columns
of W whenever W B W = W. The proof transfers fixation of each
column to the computed range projector. Neither W B nor the commuting
idempotents in [loss_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalIdempotentLoss.lean)
need to be self-adjoint. This allows counting the independent columns
of redundant difference products by the traces of their sections.

## Codimension without a free product action

[retained_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicRank.lean)
proves i m ≤ i r + f b for the computed rank r of the product of
differences on m coordinates. It suffices that each i-term orbit
sum has trace at most b. The complementary projector has trace
exactly the trace of the orbit sum divided by i. Thus b = m gives
the same loss estimate as for the grid even if mixed products have
fixed vectors. The individual trace bounds still need verification
for a proposed family.

## Induced metric for the greedy selector

[greedy_independent](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyIndependentBlock.lean)
specializes the new matrix selector from 9c8b46bc to an independent
block A with the Gram matrix of A as source metric. It takes the
effective width equal to the full block width. The adjoint is a
left inverse, the squared Gram error vanishes, and each translate
contributes its width to the first moment. The translate energy is
the orthogonal projector onto the translated block. The remaining
second moment concerns the average of these projectors with this
specific metric. A bound for another normalization requires a separate
comparison. No second moment estimate for an arithmetic orbit is asserted.

## A common projected block at the ordinary rank threshold

[cyclic_block](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicSource.lean)
uses the ordinary weight and level hypotheses to turn individual
orbit traces into rankFraction after projection. It chooses independent
original columns of the projected product before the prime or test
enters. On that same block a test agreeing with a simpler map on the
difference product inherits its local cost and at most 4^f times its
squared column cap when the pulled back metric is invariant.
This is conditional on the action, individual traces, ambient room,
metric data and the test identity and estimates. The level data
and the arithmetic lift are still to be constructed.

## Greedy rank and translate count at the ordinary parameters

[select_independent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadGreedyIndependent.lean)
checks the selector's numerical hypotheses at the weight base and
harmonic logarithm. It uses K = rankFactor + 1. The full original
source width can be charged because the selected block retains at
least half the width and the selector costs at most 240/199 per
retained unit.
[cyclic_selection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicSelection.lean)
uses the cyclic pivots as that block and returns one computed basis
with the ordinary rank fraction, translate count, independence and
target containment. The action, orbit traces, containment, initial
projection room and second moment remain hypotheses. Bounds on the
tested pivots must still follow through the translated selections.

## Local clearing through greedy selection

[absorbed_cost](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalAbsorbedClearing.lean)
splits a basis extension into its old prefix and the chosen columns.
The tested image of the latter costs at most the image of the whole
incoming block.
[greedy_cost](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGreedyClearing.lean)
iterates the bound for any prime and any rectangular test. No local
charge for the pivot indices or the discarded columns is required.
A uniform bound on each translated block is still needed.

## Length and clearing on the selected translates

[greedy_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyCyclicTests.lean)
applies to the greedy basis obtained from a prefix of the selected
cyclic pivots, including the full rank used in cyclic_selection.
For each translate the tested pool must agree with a simpler matrix
times the product of f differences. If those matrices have squared
column lengths at most a, invariant pulled back forms and local cost
at most b, the final bounds are 4^f times a and j times b for j steps.
The reduced tests can vary with the translate and the prime. The
basis depends on neither. Constructing such matrices for the arithmetic
tests and proving the second moment remain open.

## One-sided energy input for the greedy selector

The unprojected Gram estimate from the guide does not by itself assert
that the projected map is a near-isometry. In
[the selector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedySubspaceSelection.lean),
greedy_199_200_subspace_selection_of_budget only needs the upper bound
on source projector traces, in addition to the moment and other
hypotheses. This keeps the original step count. The previous statements
follow by deriving the upper bound from the near-isometry estimate.

## Use the Gram estimate before either projection

[projected_budget](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectedEnergy.lean)
proves the selector's one-sided energy bound for P A Q from the
near-identity estimate on A* A, for arbitrary orthogonal P and Q.
The error of Q A* A Q + (I − Q) is the compression of the original error.
The complementary term contributes nonnegative trace on each test
projector, and left projection contracts the Hilbert–Schmidt norm.
The argument allows a kernel and keeps all constants. The translated
moment estimates and the identification with the arithmetic maps
are separate obligations.

## Second moment under source restriction

[restricted_moment](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRestrictedAverage.lean)
bounds the trace of the squared average after replacing A by A Q
for an orthogonal source projector Q. The pairwise trace for two
blocks X and Y is the squared Hilbert–Schmidt norm of X* Y. Projecting
on the right in each block contracts this norm. The comparison then
passes through both finite averages. No group law is required.

## Projected selection with the original second moment

[projected_selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectedSelection.lean)
works on translates of P A Q in the target P, assuming isometries
commuting with P. It takes the squared Gram error and the second
moment of A, and a lower bound on the squared norm of P A Q at the
identity. The trace of the squared average contracts under both
projections. Each translated block has the original projected norm.
The selector now gives the rank fraction and step count in these
parameters. The single group sum in the guide must still give the
second moment, and the projected range must be realized by the
short integral columns.

## The single group sum in the second-moment estimate

[orbit_term and second_of_single](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSingleOrbitSum.lean)
reduce the upper bound for the squared matrix average to the guide's
one average of squared Hilbert–Schmidt norms of A* U_g A. Left
multiplication must give permutations of the finite index set compatible
with the action. The proof transports an arbitrary row to the original
block and then bounds the outer average. The constant stays 9.
This leaves the numerical bound on that single sum to prove.

## Select actual columns using moments of a comparison map

[pool_selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyPoolSelection.lean)
separates the reference operator P A Q from the candidate matrix Y.
It suffices to give C with Y C = P A Q and target containment for
the candidates. Each rank comparison uses the same current subspace,
so the choices for the two maps need not agree at any step.
The witness C is absent from the selector. Its denominators do not
enter the tested columns. The original constants and translate count
survive even for a redundant candidate pool.

## The cyclic pool itself supplies the greedy basis

[cyclic_pool_selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicPoolSelection.lean)
uses the orthogonal projector onto the range of the difference product
for retained energy. A section factors this comparison map through
the candidate pool. Each orbit sum trace is bounded by the source
width, and the period must be at least the number of generators
times the eighth power of the base. These hypotheses give the
required source loss.
[greedy_pool_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyPoolTests.lean)
applies to that same greedy basis without first taking pivots or
charging the section. Arithmetic moments and reductions remain open.

## Ordinary cyclic selection from the three estimates of the guide

[cyclic_moments](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicMoments.lean)
derives the ordinary rank fraction, full-width translate count, positive
rank, independence and target containment on one greedy basis of
difference columns. It takes neither a dimension rate nor a projected
rank assumption. Testing the energy budget on the kernel complement
gives an upper bound in terms of the target dimension. Together with
retained energy and the source width estimate, this implies 199 a ≤ 200 v.
The original Gram estimate, projected retained energy and one orbit
sum still need arithmetic proofs, as do the representation and local
tests. This does not discharge either ordinary query.

## Two place losses and one tested basis

[retained_two](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDiscardedProduct.lean)
recovers the projected lower bound for every source projector from
the original Gram error and two discarded components. The loss is
one unit from the Gram error and two from each place, all in units of
source dimension divided by the fourth power of the base.
[tested_two_places](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicTwoPlaces.lean)
combines this with ordinary selection and tested bounds for the very
same basis. This is conditional on the individual place estimates,
Gram and orbit bounds, arithmetic action and reduction data.

## Discarded energy from a model trace and a squared error

[discarded_of_model](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDiscardedTrace.lean)
bounds each place loss by 2s / b⁴ from a model of trace at most s / b⁴
and squared Hilbert–Schmidt error at most s / b¹², with s the source
dimension. [scaled_trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTraceError.lean)
applies to arbitrary errors, including nonsymmetric matrices. It compares
the sixth power times the error directly to the identity. The arithmetic
model trace and squared error estimates are still needed.

## A place projector expressed as a linear combination

[discarded_of_sums](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedDiscard.lean)
implements the trace step of the one-place estimate for rational matrices.
If the discarded projector is ∑ cᵢ Uᵢ, its energy on A is the sum of
∑ cᵢ tr Bᵢ and the trace of ∑ cᵢ (A* Uᵢ A − Bᵢ). The model family B
need not be a representation for this step. The theorem uses the two
bounds on these explicit sums, without assuming a separate decomposition
of the Gram operator. A rational realization and arithmetic bounds for
the actual place data remain open.

## Gaussian frame and projector lemmas

The Gaussian adjoint, Gram kernel criterion, dual frames, rectangular
trace and projector comparison now live in
[LinearAlgebra/Gram](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram).
The existing declaration names are preserved. These results can be used
without importing the arithmetic selection construction.

## Scalar estimate for the averaged character

[dot_bound](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/RationalIdentities/RationalDotBound.lean)
derives d ∑ aᵢ bᵢ ≤ s from k d² ∑ aᵢ² ≤ 1 and ∑ bᵢ² ≤ k s²
for any k ≥ 1. At the two places take k = 2 and d = b⁴. This
handles the signed rational Cauchy–Schwarz step. It does not bound
the squared mass of the arithmetic character.

## Conjugation averaging for a rational model trace

[trace_from_mean](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMeanTrace.lean)
takes a nonempty family of permutations preserving the coefficients.
[dot_mean](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalMeanPairing.lean)
replaces the trace function by its average over this family without
changing the pairing. The bound b⁴ ∑ cᵢ tr Bᵢ ≤ s follows from
2 b⁸ ∑ cᵢ² ≤ 1 and a squared sum of the averaged traces at most
2s². This step uses no group structure. Applications still require
permutations, invariance and both squared mass bounds.

## Projector row identity in the one-place bound

[discarded_of_invariant](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInvariantDiscard.lean)
combines the weighted decomposition, the permutation average and the
diagonal identity for a row of a symmetric idempotent. For coefficients
in this row the only numerical coefficient hypothesis is the bound on
the entry at its own index. The averaged character estimate, weighted
defect estimate, and arithmetic realization are still required.

## Contraction on operator-valued functions

[contraction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFamilyContraction.lean)
proves the norm estimate for the convolution step when the action on
the indices is a rational symmetric idempotent. For Y = M X, compute
the cross Gram matrices of X and Y in the Hilbert–Schmidt pairing.
Cyclicity and M² = M give ∑ ⟨Yᵢ,Xᵢ⟩ = ∑ ‖Yᵢ‖². Positivity on each
difference Xᵢ − Yᵢ then bounds this sum by ∑ ‖Xᵢ‖². Application to the
weighted defect needs the action and the values on the Bessel subgroup,
plus the arithmetic energy estimate for the restricted family.

## Common projector for the two one-place estimates

[discarded_of_moments](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDiscardedMoments.lean)
uses one symmetric idempotent on the index set for both the character
and error calculations. The first J indices give isometric copies of
the weighted error. The contraction inequality divides the original
restricted moment by J. [supported_translation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTranslationRule.lean)
allows zero coefficients off the chosen factor. Thus one may work over
the full group, extend the place coefficients by zero, and truncate
the model trace to the factor. The clipping must also respect the
translation hypotheses. The arithmetic group realization, character
mean bound and restricted moment are still to be supplied.

## Tested selection with the original Gram error eliminated

[tested_from_moments](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicProjectionMoments.lean)
uses the same action, source matrix and enumeration in both place
estimates and in the full orbit. The first restricted moment gives
the near-identity estimate as well as the first place loss. On its
reference rows the error is an isometric copy of A* A − I. This
uses no numerical Gram-error hypothesis.

[ProjectionData.estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionMoments.lean)
exhibits the remaining inputs for each place. The arithmetic realization,
averaged character and restricted moments, the full orbit estimate,
rank and action data, and the local test estimates remain open.

## Full orbit estimate with exact natural weights

[single_of_weights](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitWeights.lean)
reduces the rational orbit average to the integer inequality used in
the weighted fixer comparison. For the product D of the N denominators,
the weight at g is D times the squared norm of A* U_g A. The natural
main term is D N s². No extra divisibility or clearing assumptions are
needed. The estimate of the sum of those weights is still required.

## Peak of the original orbit

[weight_peak](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitPeak.lean)
shows that every cleared weight is at most 2Ds, for D the product of
the denominators. The proof uses the inner product of A A* with
its isometric translate. Its maximum is at the identity, where the
near-identity estimate bounds the squared mass by 2s. This is the
pointwise input to the terminal fixer argument.

## Relative weights as a Gram matrix

[weight_pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitPairing.lean)
identifies the weight at the inverse translation of h by i with the
scaled Hilbert–Schmidt pairing of the two translates. In particular
the two orders of the relative weight agree. The proof needs only
the action permutations and the invariant metric. It leaves the
positivity estimate for weighted tests to be proved.

[clear_comparison](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/RationalIdentities/RationalClearedComparison.lean)
also allows three rational quantities in an upper bound to use
independently computed denominators.

## Test the actual candidate pool

[tested_direct](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicDirect.lean)
allows the tested pool Y to have arbitrary width k. The factorization
Y C = P A Q transfers the estimate for the comparison map A. The proof
charges each translate at the original source dimension s. The size and
local cost tests apply to the actual translates of Y, so they need no
extension to a larger family with invariant tested Gram matrix.

The two restricted moments, full orbit bound, arithmetic data and
the factorization and local tests for Y still have to be supplied.
[pool_direct](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyPoolDirect.lean)
contains the reusable selection argument.

## Positivity of the relative weights

[orbit_positive](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitPositive.lean)
bounds the sum of both mixed terms of the quadratic form by the two
diagonal terms. The two natural test vectors represent the positive and
negative parts of a signed vector. The proof applies to any scaled Gram
matrix of rational operators, without an integral factorization of the
metric. The finite vector tests and residue counting argument still
have to be connected to this scalar inequality.

## Full orbit comparison at the maximizing assignment

[single_of_approximation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitCases.lean)
reduces the full orbit estimate to the two cases at the computed
maximizer. In the terminal case count only the scalar subset and
estimate the rest. At a proper assignment charge the closed part
and estimate the open part. The comparison uses the squared norms
of a single approximating matrix family B and the actual differences
A* Uᵢ A − Bᵢ. All three denominators are computed separately.

The remaining work here includes constructing the assignments,
bounding the scalar labels and closed mass, and proving the cut-sum
and error bounds for the relevant link data. Counting the entire
maximizing set also suffices when the stronger count is available.

The finite tests, maximizer, and absorption arguments are now in
[WeightedTests](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests).
The earlier declaration names are preserved.

## Signed vector tests on the scaled Gram matrix

[tests_nonnegative](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelTests.lean)
sums the scalar inequality over all coordinates. The test vectors
can have arbitrary signed integer entries. The representation of the
weight kernel uses the rational metric directly.

[relative_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRelativeTests.lean)
uses the row permutations and transposition to bound twice the sum
of debits by the sum of credits. To apply it to the residue tests we
still need the entry identity and the two stabilizer bounds.

## The residue inequality for a rational Gram kernel

[residue_positive](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalResidueTests.lean)
proves the credit and debit comparison from the relative Gram identity,
row permutations and the pairing geometry. Symmetry of the two relative
weights follows from the Gram identity. The permutation parameters are
independent of the weight parameters.

The [entry computation](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueValues.lean)
is shared by this argument and the earlier proof with an integer
factorization. Applying the bound to the maximizing assignment still
requires the restrictions and the arithmetic action on residue labels.

## The mean of the pairing tests

[line_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalResidueMean.lean)
combines the scaled Gram inequality with the stabilizer bounds off
the axes. Summing over the second test vector yields the bound for
a fixed first vector. The regularity of the linear form and the
off-axis stabilizer estimates are explicit hypotheses.

The original integral argument uses the same
[mass estimate](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueMass.lean),
[axis bound](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAxisBound.lean)
and [mean](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueMean.lean).

## Tensor products and coset labels

The [coset restriction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadFixerGram.lean)
represents equality of coset labels by an inner product of basis vectors.
The [tensor product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadTensorEnergy.lean)
can use these label vectors on either side of the Gram pairing. The
underlying [signed rectangle](../../../Derivations/Lean/IPRADerivations/Foundations/SignedGridProduct.lean)
needs no coprimality or residue reindexing. The CRT specialization
imports the ordinary [product rule](../../../Derivations/Lean/IPRADerivations/Foundations/RectangularProduct.lean).

## Restrict the residue test to a stabilizer

[restricted_positive](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRestrictedResidue.lean)
uses a label for each coset. Two labels agree precisely when the
relative element lies in the stabilizer. This supplies the second
Gram factor. Absorbing it into the signed test vectors preserves
the original rational metric and group enumeration.

The [extension estimate](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFixerExtension.lean)
prices a vector stabilizer at the maximizing assignment using only
containment and a strict increase in rank. It applies equally to the
cleared rational weights.

## Stabilizer costs from strict rank increases

[sample_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalResidueExtensions.lean)
prices the stabilizers of a nonzero pair by two extensions of the
maximizing assignment. For each extension the rank must increase
and the new set must contain the corresponding stabilizer. Both
costs are then bounded by the same integer allowance. The argument
also uses the coset labels and the regularity of the linear form.
It requires no separate numerical stabilizer bounds.

## Direct basis selection with the minor estimates included

[tested_from_orbit](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean)
uses the same action, source map and enumeration in the two restricted
moments, the orbit bound and the tested basis. It takes no full-orbit
inequality or closed-mass bound as a separate input.

[OrbitTests.check](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitTests.lean)
requires an empty assignment and a case split at the computed maximizer.
In the proper case the inverse translations act on the labels. A
[covered minor](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadKernelCover.lean)
has the kernel count and the fixed-vector estimates needed to bound
its contribution. In the terminal case only the scalar subset is counted.

The arithmetic realization is still missing. In particular we need the
two restricted moment estimates, the finite action and rank data,
the scalar count, cosets, kernel witnesses and rank extensions,
the approximating family and its error estimates, and the actual
pool factorization and local tests. This is a conditional basis theorem.

## Distinguish the squared cut sum from the contribution of matching links

[approximation_of_links](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitMixedTerms.lean)
allows the squared norm of the cut sum to exceed its diagonal
contribution. In units of the target at the maximizing assignment,
both that excess and the squared norm of the cut error can be as
large as b⁻⁴⁰. The diagonal contribution may use its own denominator.

The earlier comparison required the whole cut sum to fit the bound
for matching links. [Weighted square bounds](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadComparisonSlack.lean)
leave room for the mixed contribution while preserving the final
factor 1 + 9/b⁴. Establishing the link and error estimates for the
arithmetic data is a separate problem.

## Account for a separate analytic normalization

[tested_scaled](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean)
selects translates of the actual projected differences of Z. If the
analytic map A is a rational scalar multiple of Z, the section and
the containment of the pool are proved internally. Only the actual
columns enter the local cost and size tests.

[comparison_span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicComparison.lean)
also permits a rectangular change of source coordinates intertwining
the two difference maps. A rational realization of the arithmetic
normalization or an appropriate change of coordinates is still needed.

## Use the dimension estimates twice in the orbit bound

[check_from_links](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicLinkTests.lean)
derives the orbit test used by the basis selection theorem. The
dimension comparison bounds the full capacity of the scalar labels
before any counting. That pays for the identity term in both cases.
The terminal case also uses a decoder to count scalar elements.

[charge_identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLinkMoments.lean)
uses the saving of k f powers on mixed pairs and forty powers on
the cutoff error. It needs k f at least forty. Both losses are
relative to the same identity contribution B s.

The dimension comparison, rank bounds, labels, minor tests and
arithmetic moment estimates remain inputs. In particular the
diagonal contribution must count only eligible links.

## Expand a cut matrix family before summing over a selected subset

[norm_sum](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitExpansion.lean)
expands the squared Hilbert–Schmidt norm of a matrix sum into a
double sum, including the empty case.
[cross_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitCross.lean)
also gives a one-sided estimate. Piece zero can contain all terms
with zero discriminant. Its self-pairing stays in the error, and
each other piece contributes just its own square to the diagonal.

[moments_of_pieces](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLinkDecomposition.lean)
sums the resulting inequalities over the selected group elements,
using separate denominators for the diagonal and error. The input
still includes the split into pieces, bounds on cross pairings,
denominator data and arithmetic estimates for the three sums.

## Construct the link weights from one family

[computed_pieces](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLinkCharges.lean)
builds the cut family by summing the pieces. It computes both sets
of natural weights with positive denominators. Each residual costs
the positive part of the pairing with the other pieces. At index
zero the pairing uses the whole sum.

[check_from_sums](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicLinkTests.lean)
now takes the matrices and the three scalar tests in the applicable
branch. The branch determines the portion on which the diagonal,
mixed terms and cutoff error are measured. All three bounds and
the arithmetic construction of the pieces are still needed.

## Account for the terminal exponent using the level prime

[terminal_diagonal](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadLinkPowers.lean)
shows that the level-prime saving pays for the terminal factor eight
even when the tested rank is only bounded by the place count. The
hypothesis is the raw bound with loss b^(2 f k) and saving q^(f k).
The arithmetic estimate for that raw sum is still needed.

The general dimension and power comparisons now live in WeightedTests.
[SpreadLinkRange](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadLinkRange.lean)
includes the extraction of k f ≥ 40 from the same size conditions.

## Use a common level in the two orbit cases

[check_from_filling](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicLinkFilling.lean)
computes the minor count and dimension from the frame parameter
and the source rank. The first residue prime controls both the
minor tests and the terminal diagonal. The prime and rank range
gives admissibility and the forty-power threshold.

[sums_of_decay](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitDecay.lean)
inserts the corresponding diagonal bound in the terminal case.
The raw saving at the level prime, the open diagonal, the mixed
and cutoff bounds, and the group and dimension data remain inputs.

## Multiplication by a prime term has no rows prime to the prime

The quartic route needs `septicLeading p (p*p) b` with `p ∤ b` for a
prime term `p` in the classes 5, 13 and 17 modulo 28 (the input of
[QuarticPrime.of_test](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuarticPrime.lean)).
For prime numerals it follows from an argument in Lean's own logic;
for a prime term it has to be derived in iPRA. The first half of that
derivation is now in the library.

[velocity_add](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerVelocityAddition.lean)
shows over any commutative ring with a derivation that the cleared sum
of two points of y² + a x y = x + x³ moves with the sum of their
velocities, and `curve_add` that it is on the curve. The certificate
for `curve_add` is an explicit combination of the two curve equations.
[OrdinaryVelocity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryVelocity.lean)
applies both to the ordinary addition program. With the weighted Euler
derivation (1 + 3x² − aT)·T d/dT the formal point (x(T), T) has
velocity exactly T
([formal_point_velocity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryMultipleVelocity.lean)),
so no inverse occurs. One iPRA induction on the iteration index
([multiple_motion](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryMultipleIteration.lean))
gives m times the formal point velocity m·T for a term m.
[prime_euler_zero](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryPrimeVelocity.lean)
takes m = p at the modulus p: the speed vanishes and the weight is a
unit, so T d/dT kills the multiplication series of p, and
`prime_rows` shows that its reduced rows at indices prime to p are
zero. The prime is a term throughout.

The rows at p, 2p, …, (p−1)p are handled by commutation, in four steps,
all with term prime, precision and degree:

1. Descent. The commutation identities hold only after evaluation at the
   translated coordinate Y, whose rows are all divisible by p.
   [CoordinateQuotient](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CoordinateQuotient.lean)
   divides Y by p coordinatewise (Y = (p·1)·Y₁). Row one of Y₁ is only
   1 modulo p^(k−1), not invertible, but it fixes p·1, which is enough
   for injectivity on rescaled series.
   [eval_descent](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationDescent.lean)
   then turns A(Y) = B(Y) into equality of the rows m ≤ d < k of A and
   B modulo p.
2. Commutation.
   [translated_commute](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TranslatedCommutation.lean)
   composes two actions realized on Y in both orders
   (`rescale_action_composition`) and descends.
   [projected_commute](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ProjectedCommutation.lean)
   carries this to the reduction modulo p (`full_hom`, `jet_map_eval`),
   where the two compositions agree exactly.
3. Lowest row.
   [commuting_lowest_row](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/LowestRow.lean):
   if f vanishes below m ≥ 1 and commutes with g, then f_m·g₁^m = g₁·f_m.
4. Iteration.
   [prime_square_vanish](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PrimeSquareVanishing.lean)
   runs a bounded induction over the rows below p². Rows prime to p are
   stage one. Row jp with 2 ≤ j < p uses the primitive residue g
   (`primitive_frobenius_ne`: g^(jp) ≢ g). Row p uses √−7 with
   α^p = −α (Euler's criterion for −7,
   [SepticFrobenius](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SepticFrobenius.lean)).

The assembly is
[septic_prime_square](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticPrimeSquare.lean).
In the algebra of `septicLeading` (x⁴ = 63 modulo p, parameter the
generator x), the multiplication series of a prime term p in the
classes 5, 13, 17 modulo 28 vanishes below p². This is the vanishing
conjunct of `scalarLeading` at the index p². The commutation partners
are the reductions of actions realized on Y
([projected_realization](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ProjectedSeptic.lean)).
The algebra of x⁴ = 63 at precision p^(p²+1) reduces to that of
`septicLeading`
([residue_weighted_root](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteAlgebra/Monic/WeightedRootReduction.lean)).

Still needed for `septicLeading`: the row at p² being a scalar prime to
p. Commutation
cannot give the latter, since g^(p²) ≡ g and α^(p²) = α. It is the
finite height of the formal group and needs a global degree bound: in
the read-only reference it is the statement that θ(pz)/θ(z)^{p²} is a
polynomial in x of degree below p²/2
(`New/Derivatives/FormalGroup/FrobeniusCongruence`), in the numeral
proof the monic numerator of degree p² of the multiplication map.

The row at p² is now reduced to that degree bound alone.
[quartic_action_of_model](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticQuarticModel.lean)
gives `QuarticAction Γ p` for a prime term p in the classes 5, 13, 17
modulo 28 from one hypothesis, `squareModel p Φ Ψ e`: a series Φ fixed
by the unit with Φ_{p²} = 1 and degree at most p², a series Ψ with
Ψ(0) = 1, and x_p·Ψ(x)² = Φ(x) with x_p the x-coordinate of [p] on the
formal point. The steps, all with term prime:

1. b² = 1 for the row b at p²
   ([septic_leading_square](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticSquareUnit.lean)).
   The curve equation gives x_p vanishing below 2p² with row 2p² equal
   to b²
   ([cubic_square_order](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CubicSquareOrder.lean)).
   Comparing the lowest rows of x_p·Ψ² = Φ, evaluated at the
   x-coordinate of the formal point (order two, row two equal to 1),
   gives b² = Φ_{p²} = 1
   ([square_leading_of_model](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SquareLeadingModel.lean),
   [eval_jet_leading_order](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationLeadingOrder.lean)).
2. b is a scalar
   ([septic_root_scalar](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticScalarLeading.lean)).
   b² = 1 gives b^p = b. In the algebra of X⁴ = 63 modulo p = 4j + 1,
   X^p = ζ·X with ζ = 63^j
   ([generator_frobenius](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticScalarRoot.lean)),
   so b_i·ζ^i ≡ b_i for the coordinates of b. Since
   63 ≡ ((p−1)·7)·((p−1)·9), Euler's criterion for −7 gives ζ² ≡ −1
   ([septic_zeta_square](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticZeta.lean)),
   hence ζ, ζ², ζ³ ≢ 1 and b_1 = b_2 = b_3 = 0.
3. b = b_0·1 with b_0² ≡ 1, so p ∤ b_0 (`septic_root_unit`).

Open for this thread: `squareModel` for a prime term p, i.e. an internal
version of the Kummer multiplication of degree p² (in the numeral proof
`KummerCoordinate.odd_multiplication`, a Lean-level recursion per odd n).

Toward it, the point iteration of the formal point is now additive for
term multiples, inside the theory:
[additive](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FormalAdditivityInduction.lean)
shows that [m+1]P + [k+1]P has the same first coordinate as [m+k+2]P,
and second coordinate differing by a jet killed by T. No certificate for
associativity in the second coordinate is needed. In any commutative
ring, the first coordinate of the explicit addition is associative
([add_assoc_x](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerAssociativity.lean),
a certificate modulo the curve equations). The cancellation law
(P₁ + P₂) − P₂ = P₁ holds
([add_cancel](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerCancellation.lean)).
Together with the sum and difference formulas they give
η(R)·η(C) = η(R')·η(C) for the two bracketings, with η = 2y + ax
([add_assoc_eta](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerSecondCoordinate.lean)).
For the formal point η(P) = T·unit, so the bracketings are near: equal
x, and T·(y − y') = 0
([near_assoc](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerNear.lean)).
Nearness is preserved by adding P, and that drives the induction
([near_step](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerNearStep.lean)).
Kummer's relation for x(Q ± S) and the doubling formula hold for the
explicit law
([EulerKummer](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/EulerKummer.lean)).
The binary recursion is now internal and the model is proved.
[quartic_action_of_prime](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerSquareModel.lean)
gives `QuarticAction Γ p` for every prime term p ≡ 5, 13, 17 (mod 28)
with no further hypothesis. `quartic_prime_of_class` gives
`QuarticPrime Ω p` from `prime p ⋏ septicSquareClass p ∈ Ω` alone.

The ladder runs over the binary digits of p, from the pair for 0 and 1
([KummerLadder](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerLadder.lean)).
It tracks pairs (B, V) of polynomial jets with x_n = V/B:
- doubling: (leading(B,V,B,V)², center);
- odd step: (leading², trailing²/Y).

Three invariants are proved inside the theory, each by an induction over
the steps:
- Evaluation. T^(2k)·(ev V − x·ev B) = 0, with ev the evaluation at the
  formal x
  ([ladder_eval](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerLadderStep.lean)).
  It comes from Kummer's relations for the internal point iteration
  ([FormalKummer](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/FormalKummer.lean)).
  Each odd step divides by X = U, which is T² times a unit, and costs
  two rows.
- Constant terms. B₀ = 1 and V₀ = 0
  ([ladder_initial](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerLadderConstant.lean)).
- Degree and top coefficients. Both jets vanish above n². Their tops at
  n² are (1, 0) for even n and (0, 1) for odd n
  ([ladder_top](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerLadderTopStep.lean)).
  The degree bounds are cut equations, so they are quantifier-free.

With K = p steps at length 2p² + 2p + 1, the torsion T^(2p) leaves the
rows up to 2p² intact
([torsion_rows](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TorsionRows.lean)).
Those are the only rows the model's consumer reads
([square_leading_of_rows_at](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SquareLeadingRows.lean)).
`Prf PRAAx [] RiemannIPRA.RH` is not proved.

## Share the mass calculation between the neighbor and orbit estimates

[dimension_of_totals](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadLinkRescale.lean)
uses the reserved volume estimate to compare the source and target
dimensions after clearing the factorial product. This gives the
target numerator even for a nonintegral degree envelope.

[check_from_totals](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicLinkTotals.lean)
accepts the original two rank totals and uses the same comparison as
the neighbor program. It still needs the arithmetic volume estimate,
cardinality bounds, level data, orbit geometry and the three sums.

## Compute a mask for the open test at a chosen place

[mask_covers](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadMinorMask.lean)
constructs a mask from the test count and the failure program.
The complement is one on rows that pass every block. Every row
with nonzero complementary weight passes all the tests. This
supplies the cover for a fixed place, leaving the choice of an
available place and the individual failure tests to the application.

## Count failed minors using coordinate recovery and translation

[decay_of_forms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitForms.lean)
uses a computed mask at the tested place. The zero row case and
the translation case together give the exact form count. A
normalized pivot supplies an injection of the scalars into a failed
block's kernel. Scalar multiplication is computed digit by digit,
and a modular additive inverse picks the shift into the zero set.

[Bounded pivot search](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPivotSearch.lean)
finds a normalized vector if supplied with evidence that one exists,
and verifies the coordinate and vector bounds on every success.
The arithmetic proof must still identify the relevant kernels,
establish scaling and translation laws, and provide stabilizer
refinements, cosets and the moment bounds.

## Search for the pivot in every block

[searched_drop](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPivotKernel.lean)
uses the result of the bounded search as both the failure indicator
and the witness for the scalar injection. The table reads the width
from the block index and the modulus from the common parameters.
There is no pivot-selection assumption.

[decay_of_forms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitForms.lean)
now computes the failure program for every leading block. It still
requires stability under scalar multiplication and the form tests.
Identifying the passing set with the arithmetic open condition also
needs the fact that a nontrivial kernel admits a normalized vector.

## Identify the passing rows over a prime field

[trivial_kernel](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPrimeKernel.lean)
normalizes any nonzero digit by multiplying the kernel vector by its
inverse. If the search passes, all digits vanish and bounded radix
uniqueness forces the vector to be zero.

[regular_of_open and open_of_regular](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPrimeBlocks.lean)
give both implications for the mask at a chosen place. Only the
forward implication uses primality and closure under scaling. The
arithmetic application still has to identify these kernels with its
leading block tests.

## Construct the kernel predicate from the modular value program

[zeroKernel_one](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueZeroForm.lean)
identifies kernel membership with vanishing on every bounded input.
[homogeneous_drop](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueHomogeneous.lean)
derives the pivot bound from the scalar law in the vector argument.

[decay_of_forms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitForms.lean)
now uses this computed predicate and a single modulus reader. The
application still needs translations for nonzero forms, agreement
with the pairing test and the two stabilizer refinements.

## Produce the translations from linearity over a prime field

[unitVector_spec](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueUnit.lean)
searches for the first nonzero residue and normalizes the input.
[direction_of_linear](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResiduePermute.lean)
translates by the appropriate multiple of this vector. Digitwise
subtraction recovers the original input.

[minors_of_forms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalResidueForms.lean)
now requires primality, the two linearity laws in the test argument,
scalar homogeneity in the vector argument and the application-specific
pairing and refinement tests. The shift and inverse are computed.

## Evaluate the form from the rows of the residue matrix

[matVec](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueMatrix.lean)
packs the row pairings of a bounded word. Testing the output against
coordinate vectors reads every digit, so
[image_zero_of_kernel](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadMatrixKernel.lean)
and its converse identify the zero form with a zero matrix product.

[minors_of_forms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalResidueForms.lean)
now computes the form from the rows and proves its linearity.
The application must identify the orbit pairing with the reduced
coordinate pairing and verify the two stabilizer refinements.

## Use the computed matrix tests at a chosen place

[openRow_of_mask and mask_of_openRow](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadMatrixOpen.lean)
prove both implications for the computed weight. Over the prime field
the rows of nonzero weight are precisely the ones with trivial matrix
kernel at every tested width. The converse only needs modulus at least two.

[check_from_forms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicLinkForms.lean)
feeds the matrix version of the orbit estimates into the dimension
comparison. The matrix entries, pairing and refinements, the estimates
on the open and terminal sums and the level data remain inputs.

## Retain primality for both selected windows

[certified](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadLinkCofinal.lean)
returns both primality proofs alongside the link estimates. The
two numbers are the actual outputs of the class collision. Reading
their trial division tests supplies the first field hypothesis in
the orbit check without an independent choice of prime.

## Record a condition at one place

[RadixInsert](../../../Derivations/Lean/IPRADerivations/Foundations/RadixInsert.lean)
constructs a bounded word and proves the two digit rules for
overwriting one position. The zero-digit calculation used by the
Gaussian probe and scaling proofs now lives here too.

## Compute stabilizers and their refinements

[child_of_records](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentChild.lean)
computes a higher-rank assignment from a nonzero label that records
a vector stabilizer. The first vacant position is found by bounded
search. Insertion preserves every other condition.

[cosets_of_equivariant](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentCosets.lean)
packs the translated values and proves the coset law from its
coordinate versions. The orbit application needs bounded equivariant
action data and labels for each nonzero vector and dual vector.

## Derive the finite-field balance law and both assignment labels

[coordinate_balance](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadCoordinateBalance.lean)
proves that distinct dual vectors agree on exactly one input in q.
Subtract the columns, normalize an input where the difference is
nonzero, then use the computed translations to count the zero set.

[The label programs](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentTags.lean)
read the two test vectors and tag their nonzero coordinates in
disjoint ranges. [The action laws](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentAction.lean)
now suffice for all assignment cosets. The arithmetic application
still needs the action and its invariant pairing.

## Use the first vacant place throughout the minor count

[refinements_at_place](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAssignmentPair.lean)
builds the two children at a nonzero vector pair. Coordinate balance
and the individual action laws supply the stabilizer identities.

[blocks_of_place](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAssignmentBlocks.lean)
applies this to all widths up to the rank bound. This needs the
bounded coordinate readings, invariance and the matrix evaluation
at the vacant place. No separate extension tables are required.

## Apply the computed assignment to the orbit estimate

[forms_of_assignment](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitAssignment.lean)
builds the coset bound, reads the modulus and width count, and uses
the first vacancy for all the tests on the open branch. The assignment
alphabet is determined by the field size and the largest width.

[check_from_assignment](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicAssignment.lean)
also supplies the rank and initial-assignment bounds. The dimension
comparison still needs the mass and cardinality estimates. In the
proper-assignment branch the geometric inputs are the action laws,
bounded readings, invariance and matrix evaluation. The estimates
on the sums in both branches remain to be proved.

## Use the same matrix at every leading width

[matrix_prefix](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadCoordinatePrefix.lean)
proves exact equality of the unreduced pairing after zero padding.
[leading_pair](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentRows.lean)
reads the corresponding leading block from a single table.

[pair_value](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentPairing.lean)
computes the orbit reading as a reduced dot product of the two
matrix images, including when either input is zero.

## Compute the matrix used in every evaluation

[dot_transpose](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadCoordinateTranspose.lean)
moves a packed matrix to the other side of a pairing using finite
Fubini. [product_evaluations](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentEvaluation.lean)
then supplies the matrix tests from the rows of B(s)ᵀ A(0), for
all leading widths. The calculation works for any positive modulus.

[table_laws](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentLaws.lean)
and [orbit_of_relative](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentInvariance.lean)
reduce the remaining action tests to the two individual matrix actions
and their relative pairing identity.

## Retain the prime certificates at the ordinary query

[link_with_fields](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLink.lean)
keeps the primality of both window choices alongside the numerical
tests. [fields_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryClocks.lean)
specializes the proof to the precision already used for the dimension
comparison. The first of these two primes determines the residue field
for the orbit tests.

## Reduce the orbit test to transport and two moment estimates

[check_from_matrices](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicRankCases.lean)
uses the dimension comparison, the first prime, and two ambient
matrix actions. [cases_of_matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitRankCases.lean)
splits at the rank of the maximizing assignment. A full assignment
needs the scalar labels, diagonal bound and residual sum. A partial
one needs the open sum. The calculations at its first vacant place
now supply every minor test.

[matrixLaws_of_adjoint](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitDualAction.lean)
reduces the action hypotheses to two transport identities and DᵀE = I.
Pairing with the coordinate vectors proves EᵀD = I and hence cancellation
for the other action. This still requires a realization of the transports
and a proof of the weighted moment bounds.

## Specialize the matrix test to the ordinary query

[orbit_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRankCases.lean)
fixes the level, places, rank, Bessel factor and both residue primes
from a single request. The guard gives the numerical range and the
first prime certificate. The dimension calculation uses the same
ordinary modulus and the same place count as the dual actions.

The resulting iPRA implication still needs the marked geometry and
counts, positivity of the metric, two transports, their adjoint law
and the moment estimates at the selected rank.

## Compute the labels of the exceptional elements

[labels_of_list](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadImageLabels.lean)
uses the first matching index. Repetitions are allowed. Every listed
element passes the test, and for a positive list length and group order
every accepted element is recovered from a bounded label.

[orbit_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRankCases.lean)
now constructs the orbit programs and uses the two selected primes to
prove the label capacity positive for a positive Levi order. The remaining
terminal estimate is on the complement of the supplied list. We still
need a list covering the scalar cosets and the weighted estimates.
[fixer_read_of_full](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentFull.lean)
gives equality of the actual readings at every place in the full case.

## Share the bounds for row, column and direction labels

[RowLabelBounds](../../../Derivations/Lean/IPRADerivations/Foundations/RowLabelBounds.lean)
and [DirectionLabels](../../../Derivations/Lean/IPRADerivations/Foundations/DirectionLabels.lean)
give the queries and disjoint block encoding for arbitrary lists.
[ColumnLabelBounds](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Determinants/ColumnLabelBounds.lean)
supplies the corresponding square matrix bounds. The proof for
bordering a filling still lives with the determinant construction.

## Enumerate the exceptional images at the stated capacity

[hit_of_tables](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadImageProduct.lean)
packs two arbitrary length-f tables with moduli q and r and a group
index below B into a list of length (qr)^f B. Integer division reads
the three inputs back. [off_image](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitExceptions.lean)
shows that the residual weight vanishes for any element obtained
from this map, including repeated values. The scalar application
requires an arithmetic map sending these data to the corresponding
group element.

## Separate general spread calculations from the RH application

The Gram calculations, positivity, projection, translation and pivot
arguments now live with [linear algebra](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadGramProjection.lean).
The residue and selection estimates live with
[weighted tests](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadResidueEstimate.lean).
The 56 relocated modules retain their declaration names and have no
transitive import from the GRH directory.

## Apply the norm bound at full rank

[witness_of_full](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentWitness.lean)
extracts a nonzero fixed label on the vector or dual side of every place.
[meet_of_pair](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadAssignmentMeet.lean)
tests for an intersection by two bounded sums. [norm_of_full](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadMeetNorm.lean)
gives the lower bound q^f for the product of moduli over the intersections.

[full_diagonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitMeetDiagonal.lean)
therefore reduces the terminal diagonal to the sum over **all** elements
with norm at least q^f. This is the threshold used in the reference
link estimate. Its arithmetic bound, the mixed terms and the cutoff
error remain open.

## Use a common error estimate on the complement of the exceptional list

[first_image](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFirstBlock.lean)
identifies the width-one block on the unit input with the first pairing.
When the reference pairing vanishes, scaling the second column preserves
that zero. For positive maximum width this excludes the sample from the
open set. [open_le_unlisted](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFirstBlockList.lean)
applies this test to the actual lookup index.

[moments_of_common](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitCommonBounds.lean)
uses a zero first pairing for the listed elements at every place. It
reduces the estimates to the mixed and cutoff bounds on the complement
of the list, the diagonal above the norm threshold and the open diagonal
at a partial assignment. These are still hypotheses. Only the last
inequality depends on the maximizing assignment.

## Specialize the common bounds at the ordinary query

[width_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCommonBounds.lean)
rules out zero width using the near-rank square bound and the lower
bound on the coordinate. Thus the first block is tested. The theorem
`orbit_from_common` in the same module obtains the orbit check from
the common estimates and the chart, metric and action hypotheses.
Both moduli, the number of places and the positive list capacity are
computed from the same guard.

## Sum a comparison normalized separately in each class

[sum_of_rates](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFiberEstimate.lean)
partitions a finite weighted sum into J classes. Suppose the kth power
of the total reference weight in each class is at most its positive
scale T, and T times (J A W)ᵏ is at most (B V)ᵏ term by term. For
positive J and k this gives A ∑ W ≤ B. Replacing an empty reference
mass by one keeps the normalization positive even on empty classes.

This permits a fourth-power comparison in the corank sum without
introducing a real fourth root. The class counts and pointwise
bounds for the actual pairs still have to be proved.

## Keep the corank comparison integral

[fourth_rate and fourth_sum](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFourthSum.lean)
use t for the fourth power of the tail scale. At label j the fourth
power of the cleared reference mass must be at most (P Y)⁴ t^(j+2).
A label range of length J with J⁴ ≤ t uses one more power. The pair
product uses four. This gives the exponent j+7 in the comparison,
without any rounding of a fourth root.

[budget_ratio](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFourthBudgets.lean)
treats positive intersection codimension by spending one growth factor
on the sixth-power moment ratio. The other cases use a bounded label.
[portion_le_sum](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPortionFibers.lean)
allows a second partition by output. These results still require
the reference counts, term estimates and output domination.

## Reduce the mixed and threshold terms to weighted families

[Family.bound](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFiberFamily.lean)
uses two partitions of the same finite inputs. One bounds the selected
terms by their output fibers. The other applies the fourth-power bound
by label, using products with a single divisor omitted for reciprocal
weights. A positive extra factor allows finer denominators for the
pair terms than for their outputs.

[common_of_pairs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitPairBounds.lean)
applies this estimate to the mixed sum off the list and to the diagonal
above the meet threshold. In the second application the square of
b^(kf) gives exactly (b^(2f))^k. The families, their counts, row tests
and output domination must still be supplied. First pairings, the cutoff
defect and the open diagonal remain separate hypotheses.

## Bound each output one matrix piece at a time

[output_le](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/RationalIdentities/RationalFiberOutput.lean)
partitions the pairs over a fixed output by the piece of the second
factor. Sum natural bounds for the corresponding rational summands
and use the clearing identity to recover the selected output weight.

[diagonal_output and mixed_output](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLinkOutput.lean)
apply this argument to the actual piece definitions. The diagonal
only requires squared norms at nonzero indices. For the mixed sum
a bound on the signed pairing suffices because its upper bound is
nonnegative. At zero the pairing uses the whole sum, elsewhere it
uses the complement of the piece. These pairing estimates and their
allocation to pairs remain to be constructed.

## Expand the matrix pairings against a single family of weights

[partial_partition](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPartialPartition.lean)
drops inputs whose labels fall outside the range. This removes a
coverage hypothesis from the bounds on individual outputs.
[rectangle_bound](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/RationalIdentities/RationalDoubleFiber.lean)
uses the partial partition twice. Each weight can contribute to at
most one cell of the double sum.

[square_of_pairs and signed_of_pairs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPiecePairing.lean)
expand the Hilbert–Schmidt products of matrix sums. An individual
pairing may be bounded by a single matching weight via from_member.
The matrix decompositions and individual estimates remain hypotheses.

## Construct the two matrix decompositions by grouping terms

[partition_sum](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixPartition.lean)
sums one piece for each label. Interchanging the two sums leaves a
single supported matrix in each column when the labels are in range.
Recoding before summing allows arbitrary rational entries. A second
mask keeps the entire family for label zero and removes the specified
piece for every other label. Its sum is the required complement.

[grouped_square and grouped_signed](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGroupedPairing.lean)
now use these computed sums for both factors. They require estimates
on individual pairings. The construction of the underlying arithmetic
matrices, their labels and the pairing bounds is still open.

## Share table extensionality and rectangular products

[table_ext](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTableExt.lean)
compares tables generated by different programs. The trace prefix
argument now specializes that result. The chart and sample modules
re-export the existing names. The rectangular composition and
integrality arguments also live in the general matrix library.

[sum_code_eq](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixSumCode.lean)
uses canonical rational sums and extensionality to get equality
of matrix codes from entrywise equivalence of the summands.
[total_at](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOutputGroups.lean)
applies this to the computed sum over all pieces at a given output.

## Restrict the pair tests to contributing labels

[active_pair](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalActivePair.lean)
uses the two zero-pairing identities. The square test keeps pairs with
the same nonzero label. The mixed test keeps pairs with different labels
and all pairs whose second term has label zero. Only the original
matrix terms appear in the bounds for these contributing pairs.

[squares_dominate and mixed_dominate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairDomination.lean)
supply the output domination part of the family test. Allocate each
weight first by output and piece and then by the two term indices.
The input estimates still have to give enough weight to each pairing
after multiplying by the selection mask and clearing denominators.

## Use one integer allowance for the pairing and the count

[hs_cauchy_schwarz](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalHilbertSchmidtBound.lean)
applies to arbitrary rectangular rational matrices with positive
definite metrics. When both squared norms vanish the test vector
−⟨A,B⟩A + B gives −2⟨A,B⟩² ≥ 0, so no division is required.

[inner_allowance](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairAllowance.lean)
combines the two squared norm bounds and the gauge product bound.
Write the moment bound as u/v and the gain as e/R. Factor the common
multiplier c as v P d e O. The pairing multiplied by the mask and c Q
is bounded by O Q R t u.
[allowance_rate](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPairAllowance.lean)
uses this same integer in the fourth-power comparison. The actual
norm estimates, gains, budgets and count remain to be supplied.

## Compute the two test families from local estimates

[PairData.estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalComputedPairTests.lean)
uses one set of weights for the individual pair bounds and the counts.
A nonpositive pairing needs no witness. A positive pairing under an active
mask needs a matching input, two individual norm bounds and the gauge
product inequality. The proof sums over pieces and outputs and constructs
the multiplier and denominator. It applies to both squares and mixed
terms. The witnesses, the reciprocal counts and the local budgets are
still hypotheses.

## Use local pair estimates in the orbit bound

[common_of_estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalComputedOrbit.lean)
applies both tests to the same grouped matrix family. The mixed and
diagonal tests can have different pair inputs and use different masks.
The first zeros, the cutoff defect and the open diagonal are separate
in the remaining hypotheses.

[The local cost proofs](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadLocalBudgets.lean)
allow each mixed pair to use either the low estimate or its own
positive rank. For the diagonal they use a common gain with corank
at most one. These are sufficient criteria for the budget component
of the two tests. The individual moment bounds and counts remain open.

## Clear a rational count scale in both tests

The pair count in the reference proof has a level power in its
denominator. Rounding up the count scale could make the individual
norm tests too strong. For scale P/L write the moment as u/(v L).
The product v P in the norm tests is unchanged. Multiply every
reciprocal by L in the count, and multiply the target by L in the
local budget. [computed_rows](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadComputedRates.lean)
moves this factor into the reference weight. The final orbit bound
has no extra L.

[transport_mass](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadReciprocalTransport.lean)
compares cleared reciprocal sums for a label-preserving map with
a multiplicity bound specific to that label.
[transfer_fourth](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadTransferFourth.lean)
absorbs the two multiplicity factors U given U⁸ ≤ t.

## Fit the frame count into the ordinary rank

[projected_counts](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadProjectedCounts.lean)
proves the normalized count from a projection preserving labels,
a multiplicity bound and a fourth moment on its targets. For label j
the allowed multiplicity is R U² with U⁸ ≤ b^(kf).

[capacity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadPairCofinal.lean)
proves 32000 n⁹ ≤ k at the near cutoff, where n = ρ + 1.
[frame_exponent_le](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadPreimagePowers.lean)
therefore allows U = b^(2000 n⁶ (j+1) f) for j ≤ n³. The same rank
also pays for the n³ + 1 labels when n ≤ b, b ≥ 2 and f ≥ 1.
Constructing the projection, bounding its actual fibers and proving
the target moment are separate tasks.

## Recover a pair from a label and two frame indices

[multiplicity_of_triples](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameAddress.lean)
uses a decoder on R U² addresses for each target. Every input in
the fiber needs only one valid address. The decoder may repeat
values or return out-of-range indices elsewhere.
[Reference.bounds](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadReferenceCounts.lean)
combines this with the shared target moment and the local budgets.
The decoder and geometric bounds still have to be constructed.

[even_rank](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadPairCofinal.lean)
proves that the actual source rank k is even for x ≥ 2. Thus the
kth power of a discriminant with natural square D can be represented
by D^(k/2). This [power identity](../../../Derivations/Lean/IPRADerivations/Foundations/EvenDifference.lean)
does not require evaluating a square root. Integrality of D for the
lattice data remains a separate requirement.

## Apply both projections at the ordinary query

[common_of_projections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalReferenceOrbit.lean)
uses the same target moment for the mixed and diagonal terms.
Each projection has its own decoder and matrix witnesses.
[Local budgets](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadLocalBudgets.lean)
allow each pair to multiply the gain numerator and moment numerator
by a common positive factor for the gauge denominators.

[orbit_from_projections](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPairTests.lean)
sets the count denominator to the auxiliary prime raised to kf.
The ordinary supply conditions imply the rank and window inequalities.
The shared moment, actual projections and individual bounds, first
zeros, cutoff, open diagonal, chart and action data remain inputs.

## Use five powers for positive rank

[budget_ratio](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFourthBudgets.lean)
uses 2 ≤ b directly. With m = k f the rank step costs b^(4m) 2^m ≤ b^(5m).
This improves the sufficient hypothesis on the ratio of the main and
identity moments from (M/b⁶)^m to (M/b⁵)^m.
[Cleared gains](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadClearedGains.lean)
use the rank parity and a common gauge denominator in each pair.

[upper_ratio](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadUpperMoment.lean)
leaves two powers per place and rank for the coordinate count, factorial
and mass estimate. [coordinate_price](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadCoordinatePrice.lean)
bounds this product if the coordinate count fits (k+a)^(kf) and four
times the extra exponent fits 3kf. The reverse mass and dimension
estimates are still required.

## Upper bound at the same auxiliary prime

[The upper rounding argument](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadUpperClock.lean)
uses one power of b per place to cover the window and root rounding.
[The selected prime](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadLinkUpperClock.lean)
therefore satisfies the upper inequality with exponent 14f.
[upper_level_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUpperClock.lean)
uses the same precision for π and the same root denominator as the
lower estimate. The supply guard also gives the size bound needed
to price the factorial and coordinate factors at a = x b.
The cardinality of the coordinate set and the reverse estimates
for the mass and degree remain to be proved.

## Upper moment ratio from the two rank totals

[bessel_product_lower](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadBesselLower.lean)
bounds the first k−1 entries of each new column by the place weight
from below. Later entries are at least one. This pays for the degree
with just one missing weight per column and place.

[ratio_of_totals](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadReverseTotals.lean)
uses the same cleared masses and factorial product as the lower
ratio. [upper_ratio_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUpperRatio.lean)
applies it with the computed level and half gap. The remaining inputs
are the coordinate count, the two reverse cardinality bounds with a
positive common denominator and the reverse volume estimate with an
extra exponent at most kf/2.

## Reusable mass comparisons and orbit counts

The [rational comparison](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadMassComparison.lean)
now supplies a single increment estimate for both rounded endpoints.
The rank product and the finite orientation and transport lemmas
also live in Combinatorics. These results need no assumptions about
the particular discriminant, primes or analytic density.

## An upper bound for mixed terms using the frame product

The reference proof of scaledSiegelConst_le first expresses the
quantity in terms of frame factors and then enlarges it to a main
moment. Keep the frame expression for the positive rank mixed terms.
The class count occurs on both sides of this comparison.

[Frame.volume](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameFactors.lean)
bounds the product of the explicit rational factors
b^f (Q/P)^(f(i+1)) / (i!)^f over k ≤ i < k+2ρ+1.
[frame_ratio](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameRatio.lean)
uses the full N^(kf) and the same factorial and degree products as
the comparison of dimensions. There is no reverse count assumption.
This is a bound for the rational majorant. Applying it to matrix
entries still requires the frame estimate for the entries. The
same-class and open diagonal tests remain separate.

## Compute the rates of both families of pairs

[Frame.bound](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameBound.lean)
proves the denominator positive and the explicit frame numerator
small enough for the positive rank mixed branch. The identity term
contains the actual unipotent order. The frame product is computed
from the two clock terms, the base, the ranks and the place count.

[mixedRows_scaled](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadMixedProgram.lean)
and [sameRows_program](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSameProgram.lean)
compute all rates except the divisors from the rank, common parameters
and per-pair integer multipliers. Inputs still include the correct
program parameters, positive divisors and multipliers, and the
label restriction for each rank.

## Use the frame estimate on both sides of the pair test

[Frame.main_bound](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameMain.lean)
compares the explicit frame expression to the main moment with a
loss of at most b^⌊kf/3⌋. It uses the forward volume and cardinality
bounds of the dimension comparison. Neither genus mass has to be
cancelled. The reverse volume inequality used here is for the
explicit frame factors, proved in Frame.volume.

[Frame.both](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameAbsorption.lean)
combines this loss with the square root of b^(kf) in a local estimate.
It leaves a factor four for errors in the squared norms at both moments.
The local estimate and error control still need to be supplied.

## Apply the frame estimate to rational matrix sums

[sum_of_quarter_bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalQuarterNorm.lean)
bounds the two cross terms by Cauchy–Schwarz and adds all four
contributions to the squared Hilbert–Schmidt norm.
[frame_size_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFrameNorm.lean)
uses this estimate at the two moments. Inputs still include a
matrix decomposition, individual bounds on both pieces, and the
cleared comparison between their common local bound and the frame
expression.

## Common lattice bounds from a pair of gauges

[level_bound](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadGaugeLevel.lean)
deduces N ≤ b^(60n) for n = ρ+1 from the selected level comparison.
Each gauge is bounded using the local maximum of the term discriminant
and the scaled leading minor. The two numerator estimates can use
different ranks, indices and maxima.

[pair_bounds](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadGaugePair.lean)
deduces the cubic corank bound and the bound on the squared
discriminant from these local data, the rank comparison and the
gain. The gain itself still needs a geometric proof.
[raised_gain](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadGaugePair.lean)
takes the same hypothesis to the exact integer powers in the mixed
matrix test.

## Share exponent, rational margin and signed degree proofs

The principal and character evaluators share
[the rational gap and its rate](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/OrderBounds/RationalQueryGap.lean).
The rate and changed-level arguments reuse
[order reflection for powers](../../../Derivations/Lean/IPRADerivations/Foundations/ExponentOrder.lean).
The [signed degree bound](../../../Derivations/Lean/IPRADerivations/DiophantineNumberTheory/Divisibility/SignedDegree.lean)
now needs only the divisibility and ceiling arithmetic.

## Restrict the difference of two rational maps

[full_equalizer](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalEqualizerRank.lean)
detects agreement of the maps by the rank of their difference.
[label_cases](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalEqualizerLabels.lean)
derives the mixed label alternatives from the two nullities and
the restriction matrix, allowing dimensions in blocks of any
positive width. For equal maps, the label is at most one. Getting
label zero in the mixed test also uses the full domain on agreement.

[restriction_dvd](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClearingRestriction.lean)
proves divisibility of the restricted congruence index by the clearing
determinant index from local matrix data. The rational link maps,
their dimensions and the local integral factorizations must still
be realized for the lattice programs.

## Combine the two complementary discriminants

[pairing_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/PairedDiscriminants.lean)
uses local clearing restrictions to bound each index by the opposite torsion.
It clears the denominators in the cross Gram determinant inequality and
cancels both torsion factors. This gives the integer inequality used to
bound a pair's contribution. The two discriminant splittings, the upper
bounds on the self determinants and the lower bound on the cross
determinant remain inputs.

## Bound a scaled integral pairing and compare positive Gram forms

[scaled_det_square](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalScaledIntegerDeterminant.lean)
gives the lower bound M^(2m) in dimension m for a pairing matrix
that is M times a nonsingular integer matrix. The square becomes
the squared modulus after embedding into the Gaussian rationals.

[determinant_le_of_gram_add](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMetricGramOrder.lean)
compares two positive forms whose difference is a Gram matrix.
Diagonalizing the upper form makes Hadamard's bound exact on that
side. The matrix parallelogram identity expresses four times a common
Gram matrix as the sum of the Grams of the difference and the sum.
These results still need to be applied to the actual pairing data.

## Transfer the two Gram estimates to rational matrices

[cauchy_schwarz](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairingDeterminant.lean)
proves det(Xᵀ G Y)² ≤ det(Xᵀ G X) det(Yᵀ G Y) for a symmetric
rational metric with positive pivots in positive ambient dimension.
The two families may have dependent columns. Both use the same
factorization of G and the same weighted Cauchy–Schwarz theorem.

[difference_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramDifferenceBound.lean)
proves that for two equal Gram matrices with determinant at most A/K,
the Gram determinant of the difference is at most 4^m A/K in m columns,
assuming positive pivots for the common and difference Gram matrices.
This accounts for the loss in the second family of a complementary pairing.

## Recover the fourth powers in the complementary gain

[complementary_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalComplementaryGain.lean)
takes a rational positive metric and an integral pairing
Xᵀ H (Y − V) = M Z, with Z nonsingular and V isometric to Y.
The inverse of Z constructs a left inverse for Y − V. In 2u columns
the lower and upper determinant estimates give M^(4u) and 2^(4u),
respectively. The local restrictions and discriminant splittings
then yield the gain. When the complement is empty,
[common_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCommonGain.lean)
uses the two local inequalities alone.

Constructing these matrices and local restrictions from the
lattice programs and proving their discriminant splittings remain open.

## Compute the transported columns and both sets of pair rates

[transport_pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsometricTransport.lean)
computes the transported family as U⁻¹ V Y. Its Gram matrix agrees
with that of Y, and pairing against the difference subtracts the
two image pairings. The matrix calculation uses a common positive
source form and square isometries.

[PairPrograms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairPrograms.lean)
computes the corank label and both types of rates from the equalizers
and the common parameters. The gain and size tests for each row
refer to those rates, including the separate moment at corank zero.
The equalizer inputs, identification of the two classes, projections,
local norm estimates and actual tables remain to be supplied.

## Apply the frame ratio and computed pair programs at the ordinary query

[orbit_from_pair_programs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPairPrograms.lean)
derives the two row estimates from the equalizer programs and the
[explicit frame bound](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameBound.lean).
The coordinate count is the one used in the forward dimension comparison.
The mixed estimate no longer calls for a reverse cardinality bound.
[gauge_parameters_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGauge.lean)
gives the gauge parameters from the same query and prime windows.

The orbit conclusion remains conditional on the geometry, counts,
coordinate and rank data, matrix transports, remaining orbit estimates,
and the reference moment, projections and selection in projectionData.
It does not yet imply the closed RH sentence.

## Derive nonsingularity of the complementary pairing

[difference_nondegenerate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairingNondegenerate.lean)
uses a matrix C such that U and V agree on I − X C, and a left
inverse L of (U − V) Y. These express spanning and independence
modulo the common space. If U W = V Y then L U is a left inverse of
Y − W. Orthogonality of the common space recovers H (Y − W) by
applying Cᵀ to the pairing, so the pairing is nonsingular.

[isometry_complements](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsometryComplements.lean)
uses square isometries to compute W and proves that the integral
quotient has nonzero determinant. This leaves the actual complement
bases, divisibility of the original pairing and the two discriminant
estimates to be constructed from the lattice data.

## Compute an equalizer complement and allow arithmetic changes of basis

[selected_factorization](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSelectedFactorization.lean)
returns a column selection, a metric left inverse and reconstruction
coordinates for every input matrix. Applied to U − V it computes a
complement of the equalizer. Any independent family of the same
width also spans modulo agreement. Inverting its coordinate matrix
gives the required retraction.

[equalizer_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEqualizerGain.lean)
uses the computed nullity in blocks of width 2f. The two independent
families may be chosen separately for the two lattices. Spanning and
nonsingularity no longer require additional certificates. The integral
pairing multiple and the discriminant and local index data are still inputs.

## Obtain the integral quotient from local lifts

[integer_quotient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalPairing.lean)
computes the rational quotient once. At each tested prime, the congruence
I − K = M S and integral lifts identify it with Nᵀ J S N′ in local
coordinates. Testing primes up to one more than the code of the quotient
suffices since each cell denominator is at most that large.
The sequence bounds used here are now in Foundations.

[equalizer_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEqualizerGain.lean)
now takes local lift data in place of a supplied global integer matrix.
The local identification of the difference, the lifts and the congruence
still need to be realized for the relevant classes.

## Change columns in the local lift identity

[lift_from_generators](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLevelLifts.lean)
uses two representatives of a common reduction and an integral right
inverse. The relative transformation differs from the identity by
the level times an integral matrix. Restricting the difference identity
to two independent sets of columns preserves it. Adding columns in the
equalizer to either side has no effect on the pairing difference.

The remaining geometric hypotheses include the difference identity
on the generators, the integral lifts with their common-space additions,
and the common reduction of the two representatives.

## Factor the determinant and cancel the row indices

[Orthogonal splitting](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOrthogonalSplit.lean)
factors the Gram determinant of two rectangular column families.
A [shear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramShear.lean)
preserves it even if the columns are dependent.
[Clearing the fractions](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/Representations/RationalSplitFractions.lean)
allows separate denominators for three factors.

[The gauge calculation](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadGaugeFactors.lean)
uses the common and exceptional lower bounds, the full determinant upper bound
and the exact gauge scaling. The squared minor and row indices cancel.
Computing the orthogonal factors and proving those geometric estimates for
the two terms are separate steps.

## Compute the orthogonal factors before applying the gain

[Successive residuals](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramFactors.lean)
give the three Gram factors of the supplied columns. Restricting one
left inverse proves positivity of both leading Gram matrices.
Taking absolute values gives natural numerators for the gauge
calculation without any sign hypotheses. The [squared gauge](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadGaugeMaximum.lean)
uses the larger of the discriminant norm and the level-weighted minor.

[Projection along an equalizer](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalResidualEqualizer.lean)
preserves independence modulo it and the pairing difference.
The lift tests can therefore be conducted on the original columns.
The computation still needs bounds on the common, exceptional and full determinants.

## Derive the pair gain from ordered bases

[cut_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCutGain.lean)
uses the computed gauges and the unprojected columns for both terms.
There is no independent complement witness. The first two blocks
have the computed nullity and lie in the equalizer. The last rows
of the basis inverse recover the difference from the last block.
A [retraction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalImageRetraction.lean)
of its image then gives independence at the computed rank.

The input still includes an ordered basis on each side, estimates on
its three discriminants, the two index bounds and the local lift tests.

## Obtain the three estimates from lattice coordinates

[lattice_estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeCut.lean)
bounds the common block by comparing two integral column changes.
For the middle block a test family annihilates the first block, so
its integer pairing matrix can be checked before projection.
Cauchy–Schwarz and the nonzero integer determinant give the required
lower bound. For the full basis an integral column change costs the
square of its index.

This still needs the lattice coordinates, a bound on the test
family, the index cost and the initial full discriminant estimate.

## Prove the complementary determinant identity for symmetric metrics

[complementary](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJacobiIdentity.lean)
works with a right inverse for [B Y] and with Z orthogonal to Y.
Writing Z = B T + Y K shows that det T occurs once in the pairing
calculation and twice in the change of Gram determinant. Cancelling
the nonzero Gram determinant of Z gives the identity for indefinite
forms as well.

[index_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJacobiIndex.lean)
cancels the two copies of a positive border factor from that identity.
The bordered matrix construction and its index data remain to be supplied.

## Realize the border by adjoining extra coordinates

The [lift and graph columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderColumns.lean)
add a symmetric border C to the last Gram block. The triangular
pairing contributes det C to the pairing determinant. The
[correction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderResidual.lean)
uses the inverse of C to kill the cross term with the graph columns.

The [ambient determinant](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderAmbient.lean)
still has absolute value |det C| when the original metric and
uncorrected basis are unimodular. This works even when the bottom
correction has denominators, because every pure border column is in
the frame.

## Derive the initial discriminant estimate from the bordered minor

[border_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderBound.lean)
gives the input to the level change with index t and minor d.
Lift W by zero and extend P by the identity. Correct the complement
V by the negative inverse of the border applied to its pairing with P.
The extended Gram determinant is the bordered minor and the corrected
Gram determinant is the reduced one. Jacobi's identity and cancellation
of the positive border determinant give t² times the absolute reduced
determinant at most d².

This proof requires a unimodular completion, orthogonality of W and V,
the bordered minor computation, identification of the reduced matrix
and the comparison of t with the pairing index.

## Read the bordered determinant from one isotropic half

[isotropic_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsotropicBorder.lean)
uses orthonormal coordinates X,Y of equal width. Only X must be
isotropic for the bordered metric. Reading the rows as X,Y and the
columns as Y,X gives a block triangular matrix with transpose diagonal
blocks. The absolute determinant of the cross pairing therefore supplies
the full determinant after squaring.

The [exceptional tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTestFamilyBound.lean)
use either a scalar Gram matrix of width at most 2f or the full
determinant relation after clearing the minor. The common basis
change has nonzero determinant by restriction of the original inverse.
The arithmetic identification of the minor, the integral completion
and the lattice data are still required.

## Bound the cost of the level congruences by a block determinant

[kernel_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelIndex.lean)
uses W S = C R and an integral retraction U of the columns [S; −R].
Stack U above [W C] and multiply by the block lower triangular matrix
with first column block [S; −R] and second block [0; I]. The product
is upper triangular with diagonal I and C. Taking determinants shows
that |det S| divides |det C|. For q congruences modulo M the latter
is M^q.

The lattice estimate now reads the row equations and their integral
retraction. It still requires the construction of this retraction
for the chosen lattice and the geometric data of the two terms.

## Reduce two consecutive entries of a congruence row

[turn_pair and reduce](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBezoutStep.lean)
give explicit mutually inverse integral matrices. They take a signed coefficient
and a positive pivot to their positive gcd and zero. This works for every sign,
including a zero coefficient. The [tail lemma](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelTail.lean)
extracts the integral retraction from a full row reduction. Iterating the step
over an arbitrary row and bounding its index are separate obligations.

## Construct the one-row kernel and prove the composition law

[reduction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRowReduction.lean)
tracks a forward product and its integral inverse by bounded induction.
[solve](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSingleRestriction.lean)
therefore constructs the change of basis, integral quotient and retraction
for any integral row modulo a positive integer. The
[composition lemma](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCombineRestriction.lean)
lets the next row act on the new coordinates. The new quotient stacks
the old quotient multiplied by the next change of basis above the quotient
of the new test. A second bounded induction proves
[solve](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLevelReduction.lean)
for any number of tests, including zero.

## Pass the computed kernel bound to the lattice cut

[recover and generate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelBasis.lean)
show that the columns generate all integral solutions, with explicit
coordinates for rectangular families. Their absolute determinant divides
the modulus raised to the number of rows and is nonzero for positive modulus.

[Cut.lattice_estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeCut.lean)
now uses an integral test matrix and a row budget. Given a left inverse for
the initial family, it suffices to express its restricted columns integrally
in the chosen basis. The coordinate determinant is automatically nonzero.
The geometric origin of the tests, their number and the containment still
have to be justified for the link.

## Share the arithmetic of Gaussian pullbacks

Extract the signed scalar embedding, pullback forms, their scaling law,
Gaussian Bézout recovery and finite gcd combinations from the neighbor
and source calculations. The declarations retain their namespaces for
compatibility. The extracted modules have no GRH imports. Only the
identification with the certificate reader stays in the source module.

## Reduce the number of congruences using dual coordinates

Given a rational coordinate map C on an image and an integral section J,
[construct](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralProjection.lean)
uses the lattice on which the transpose of C is integral. Its basis produces
integral tests B and an integral section H preserving P H B = P. In this way
the denominator used in the construction does not enter the level cost.

[image_lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalImageTest.lean)
imposes congruences on B X and produces an integral preimage of the divided
columns under P. The determinant cost depends on the number of rows of B.

## Prove the image bound and adjust the lift

[solve](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalImageLattice.lean)
constructs integral S and Y with P X S = M P Y and
0 < |det S| ≤ M^rank(P) for every integral X and rational P.
The selector and coordinates are computed in the identity metric.
A factorization through r coordinates suffices to use exponent r.

[construct](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLevelColumns.lean)
applies this to the stacked first blocks of the constraint and image maps.
Replacing X S by M Y preserves both the zero constraints and the image V S.
The lower block Z S stays integral. The application to the link still
requires identifying these maps and bounding their joint rank.

## Extend the kernel basis to a full integral basis

[construct](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralSplitting.lean)
computes integral matrices K, H, A, B such that [K H] and [A; B]
are mutual inverses and P K = 0. Since B factors through P, every
integral solution X of P X = 0 has integral coordinates A X in K.
This gives a basis adapted to a rational kernel with no index cost.
A second splitting can refine its first block. The selected rank is
unchanged by invertible right multiplication or choice of positive metric.

## Construct the three blocks of the equalizer cut

[CutData.choose](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalAdaptedCut.lean)
starts with a square family W with a left inverse. It splits first
along the difference of the two maps and then along a second family of
equations inside the equalizer. It computes the common, exceptional and
last columns, a left inverse, and integral coordinates for W. Agreement
on the first two blocks and the rank and nullity identities are proved
for every positive metric. The second family of equations and the
arithmetic estimates on its two blocks remain application data.

## Preserve the level lifts through the two kernel splittings

[CutData.with_lifts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLevelCut.lean)
combines the rank bound, adjustment of integral lifts and both changes
of basis. It assumes an initial family with integral lifts, a left inverse,
a bound on its discriminant and a rank bound on the two stacked maps.
It supplies both the full discriminant bound and integral level lifts for
the columns that enter the cut.

[Cut.prepared_estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeCut.lean)
then only needs the common and exceptional block data and the scalar
normalizations. The exceptional pairing must still be shown to have
the right width, integral entries and nonzero determinant.

## Select independent tests on the exceptional columns

The [second image](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLastImage.lean)
always has a left inverse. It is square if arbitrary values can be
prescribed on the equalizer. In general select independent rows of
its transpose factorization. Integrality of the values on the initial
lattice gives an integral minor with nonzero determinant.

The [coordinate selector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectorIsometry.lean)
has orthonormal columns. Thus [select](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSelectedPairing.lean)
preserves scalar Gram and orthogonality to the common part even when
some of the original tests are redundant.

## Obtain the pairing minor from the initial lift

[CutData.with_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTestedCut.lean)
takes a test map that is integral up to a combination of the homogeneous
lift equations. It computes the integral nonsingular pairing minor on
the exceptional columns. At full width the orthonormal row selector
preserves the entire Gram determinant.

[Cut.selected_estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalExceptionalCut.lean)
uses this minor with a scalar or full-width test bound and common
lattice data. Deriving these geometric inputs remains separate.

## Compute a lattice containing the projected common columns

[RationalCommonIndex.projected_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCommonLattice.lean) transfers a lower discriminant estimate from the integral columns in a rational span satisfying G X ∈ M im(P) to the common block, given an integral projection with equal Gram matrix. The proof derives independence from that matrix. [RationalImageIntersection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalImageIntersection.lean) constructs a basis by saturating the span, reading integral coordinates in the image of P, and clearing denominators before solving the congruence. It also recovers integral coordinates for any qualifying family. The geometric projection and the estimate on the computed lattice remain to be supplied.

## Derive all three cut estimates using the same lift

[CutData.estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLiftedEstimates.lean) starts from one integral lift and produces a cut with the computed nullity, rank, equalizer equations and three discriminant inequalities. [Cut.projected_estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalProjectedCut.lean) uses linear and Gram identities modulo the lift and test rows. Restricting to the common columns kills both corrections and yields the image condition and Gram equality needed by the intersection argument. The remaining inputs include the initial cost and rank, these identities, the test budget and a lower estimate on the computed intersection.

## Allow nonorthogonal short test families

[RationalSelectedTests.select_diagonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSelectedDiagonal.lean) preserves individual upper bounds on squared norms when extracting a pairing minor. The nonsingular pairing gives [positive Gram pivots](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMinorPivots.lean) for those columns. Hence a diagonal bound N suffices in the branch of width at most 2f. The other branch still uses the exact full determinant. The lifted estimates theorem was rechecked with the weaker hypothesis.

## Control the index of a second lattice condition

[RationalLatticePreimage.spec](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLatticePreimage.lean) computes S, Y with X S = A Y for integral X and nonsingular integral A. Saturation of the graph of A⁻¹ X gives an integral retraction. Stacking it above the graph equations factors det A as an integral determinant times det S. This proves exact divisibility, including the bound needed for the discriminant. [Recovery](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPreimageCoordinates.lean) gives integral coordinates for every solution and [image](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalImageObstruction.lean) imposes the new condition given a factorization through A.

## Compute both common bounds from one pair lattice

[RationalCommonIndex.pair_bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairLattice.lean) constructs one joint image lattice and proves its discriminant is a positive integer for an integral positive definite metric. It compares this value to both common lattices, allowing different bases for the same span. Each comparison uses the opposite frame index squared. [JointLower.frame_cost](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCost.lean) derives the required integral factorization by transporting the first lift and reading the divided difference in a saturated frame. The assumptions include frame transition identities on the rational span, level congruence and upper bounds for the two frame indices. Their geometric instantiation remains open.

## Identify the common kernel and align independently computed widths

[Cut.span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCommonSpan.lean) recovers any column killed by the difference and the tests. Independence of the tail kills its last coordinates. The test minor kills the exceptional coordinates. [Cut.projected_span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSameKernel.lean) therefore obtains equal dimensions and both changes of spanning columns from a shared projection and test rows agreeing modulo the difference. [checked_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCheckedGain.lean) takes the two computed tail widths directly.

## Use the computed discriminant in the pair gain

[CutData.side](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLiftedSide.lean) now constructs each side before the pair value is known. [Side.joint](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJointCuts.lean) identifies the spans using their tests and shared projection, computes one positive discriminant and feeds both lower bounds back to the cuts. [Side.pair_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJointGain.lean) obtains the gain for this value. The transition, metric, rank, local index and pairing hypotheses remain inputs. The two sides also need the individual lift, projection, test and initial cost data.

## Derive the integral pairing quotient from the opposite frame transition

[Side.lifted_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLiftedGain.lean) uses the integral tail lifts produced by the two cuts and the existing reverse frame congruence. A difference identity on the generator matrices suffices modulo the two constraint systems. [Side.tail_quotient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTailQuotient.lean) proves the quotient integral at the computed rank. The frame bounds now feed the gain directly, and their positivity follows from nonsingularity. Separate local index witnesses and prime-dependent lifts are no longer hypotheses here. The geometric identities on the original maps still need proof.

## Preserve the exceptional determinant factor on the diagonal

[Side.diagonal_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalDiagonalGain.lean) handles equal isometries by reducing the empty tail determinant to one and keeping a lower bound z for each selected determinant throughout the Cauchy–Schwarz and splitting estimates. It gives the gain at z with no tail divisibility premise. [rows_lower](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMeetRows.lean) supplies a determinant bound from a congruence between two row blocks at full width. The congruence and full width still require justification for the intended geometric data.

## Obtain the diagonal gain factor before making either lattice cut

[CutData.diagonal_side](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalDiagonalSide.lean) accepts a left factorization of the integral test map on the original lift. For equal maps the tail is empty. A positive scaled Gram determinant supplies the test map with a right inverse, so its rank on the exceptional block is exactly the number of rows. The factor survives both integral changes and full selection, giving the required determinant lower bound without a premise on the selected minor. The original factorization and the scaled Gram identity remain geometric inputs.

## Computing rate labels from the actual cuts

[Mixed labels](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCutRates.lean)
can use a vanishing term on either side of a pair of equal maps. A selected
nonsingular minor forces positive Gram determinant, excluding the full test
for that side. Both exceptional widths coincide, so the same bound holds
on the first side. The diagonal label only needs equality of maps.
The [programs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCutPrograms.lean)
compute the two labels, joint discriminant power and two gauge powers from
the sides. The original equalizer route still supplies the same rate inputs.
The RH instance still needs valid cuts and integral block dimensions, as
well as the pair selection and matrix norm estimates.

## Reading both pair tables in the ordinary query

[The orbit criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPairPrograms.lean)
takes two cut programs and uses their computed labels and powers at the
selected level. The [individual entries](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCutEntries.lean)
follow from the lifted and diagonal comparisons. Given the row address
and matching configuration at even exponent, the [two match lemmas](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalProgramNorms.lean)
reduce a positive contribution to two single-term norm tests with their
own indices. The geometry providing these tests, the enumeration of
rows, the reference moment and the projections are still required.

## Shared block coordinates

The [address calculation](../../../Derivations/Lean/IPRADerivations/Foundations/BlockCoordinates.lean)
uses Euclidean uniqueness. The [Gaussian delta](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/Embeddings/GaussianBlockDelta.lean)
then splits over quotient and remainder. The trace probe and the leading
minor argument import the general results and re-export the existing names.

## Counting rational rank in field blocks

[The block rank theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockRank.lean)
counts the pivots of a primitive recursive scan. For a field of rational
dimension h, a nonzero residual column contains an invertible h by h block.
Correct the retraction by the residual so that it continues to fix the
previous columns and its trace increases by h. At the end the computed
rational projector and this retraction have the same trace. Thus both
rank and nullity are multiples of h for any positive definite metric.
The field law and block linearity of the concrete maps remain inputs.
The proof uses bounded induction with the field law outside the invariant.

## Deriving both dimension conditions of the cut

[The mixed entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCutEntries.lean)
now uses field linearity of both maps. The rational nullity is computed
from the block scan. For the tests, stack the field difference and the
field rows. The common columns span the resulting kernel even when the
rational rows are given in different coordinates. Its width is a whole
number of blocks. Subtracting it from the equalizer width gives the
[width dichotomy](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFieldTests.lean)
for free given the test minor. A diagonal bound and the normalized
determinant identity are still required, as is the field representation.

## The full determinant bound in trace-dual coordinates

[The dual test calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalDualBound.lean)
shows how to clear the square of the trace determinant from a two-block
field norm identity. An upper bound suffices in the full test case. A
positive term also gives the nonsingularity used for the diagonal case.
The field norm identity, the single-block diagonal bounds, the integral
nonsingular trace matrix and concrete test geometry remain inputs.

## Both test regimes on the computed side

[CutData.field_side](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalDualSide.lean)
discharges the selected-width bound using two field tests. It also forces
full width for equal maps at a positive term. The remaining test conditions
include a scalar block diagonal, a norm identity and a bound for the inverse
trace metric. The last follows for a positive definite matrix of the form
`I + BᵀB`, or more generally from a short dual family.

## Computing the norm from the upper triangle

[TracePair.of_entries](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairNorm.lean)
reduces the full determinant identity to three pairing blocks and
`(1 − u* u) δ δ* = D` in the field. For a minor norm `k d`, the equation
`k c = N^h c` handles both choices of normalization, including a zero term.
The input data still include the field identity, the scalar norms,
the pairing entries and an inverse trace bound.

## From a coordinate summand and two minors to the test bounds

[TracePair.isometry_entries](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairMotion.lean)
computes the three pairing blocks from the inverse image of a coordinate
summand. [The two minor formulas](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairMinors.lean)
use either the cofactor equation or a norm-one coordinate. In the latter
case the estimate holds for every minor value. Concrete isometries, the
coordinate relations, the nonzero term norms and the trace data remain to
be supplied.

## Computing the coordinate and reducing the two cases to the map action

[TracePair.of_vector and TracePair.of_invariant](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairCases.lean)
read the field element from the second block of the coordinate matrix.
For the zero term, factoring the transported coordinate through the
original one forces proportionality. For consecutive minors a vector
with specified image and last coordinate gives the cofactor equation.
The frame construction of this vector, the invariant-kernel condition
and the remaining metric and norm hypotheses still require work.

## Constructing the vector for a factored frame map

[TracePair.of_frame](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairFrame.lean)
uses two matrix equations on the whole frame to construct the required
vector. The last coordinate of the scaled solution has field norm equal
to the determinant of the preceding rational principal block, even when
that block is singular. The difference in the term hypothesis uses this
particular coordinate. Identifying it with the preceding field minor
would require more than equality of norms. The metric, frame equations
and norm data remain assumptions.

## A rational determinant for the solved difference

[TracePair.coupled_norm](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCoupledNorm.lean)
writes the norm of the solved difference as a determinant of twice
the frame dimension. The diagonal blocks are the frame and its adjoint.
Each off-diagonal block is zero except for the final scalar block
`−N I`. This bypasses identification of the previous field minor when
computing the term norm. Integrality and the square-root calculation
are separate issues.

## The integer square root of the term determinant

[TracePair.frame_root](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameRoot.lean)
computes the term by integer square root when the determinant has
denominator one. A fixed basis and its multiple by a field element
give two copies of the same matrix for the action of the solved
difference. The proof also accepts any integral representative of
the norm. The normalized minor uses a quotient under a separate
divisibility condition.

## Computing both numerical test inputs

[TracePair.of_integral](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIntegralFrame.lean)
derives the test estimates with the minor and term computed from the
matrices. The hypotheses include a nonsingular frame, the last-row scale
factorization, an integral representative of the adjoint, columns adapted
to conjugation, the trace conditions and the two frame map equations.
No independent numerical minor or term hypothesis is needed here.

## Compatibility of the moving test families

[TracePair.compatible](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalDualCompatibility.lean)
derives the compatibility used in the comparison of the two sides.
The trace factors cancel, leaving a scaled coordinate and the same
coordinate after applying the map. The difference between the two
stacks factors through the difference of the maps. A constrained lift
can use the source and target coordinate rows.

## The induced map needs only a rational section

[RationalMetricGraph.field_map](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGraphField.lean)
constructs an isometry from the two coordinate maps on a constrained
space. A balance equation and a lift of an invertible source matrix
give the graph equation everywhere, including its correction through
the constraints. Field linearity of the three maps suffices even for
a rational section. Instantiating these hypotheses on the actual
frame and constructing the integral lifts remain open.

## Balance and the difference identity by exchanging coordinates

[Coordinates.balanced and Coordinates.difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGraphBalance.lean)
exchange the negative coordinates between two indefinite spaces.
For a single frame the ambient contributions cancel. For a pair
they give the ambient pairing difference used for divisibility.
This leaves the original coordinate decompositions and the
mixed pairing after changing frame to be supplied.

## The two identities in a common ambient coordinate chart

[Coordinates.frame_balance and Coordinates.frame_difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGraphFrames.lean)
recover the separate pairing decompositions from a presentation of
the ambient form and an ambient isometry. The mixed identity uses
the same transition equation as the frame comparison. A concrete
chart, ambient maps, and constrained lifts are still needed.

## The two frame equations on image columns

[Coordinates.frame_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameColumns.lean)
derives both required equations by applying the graph identity to the
scaled image frame. The final coordinate is read by a fixed projection.
It remains to construct the image in the chosen chart, justify integrality,
and verify the trace metric and lattice hypotheses.

## Inverse images and the integral product matrix

[Coordinates.frame_pull](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFramePull.lean)
transports a fixed frame through an ambient isometry. The last summand
and its inverse image realize the two tests. Integrality of the evaluated
rows suffices for the product and its descaled representative, even for
rational charts. The integral adjoint representative, nonvanishing and
concrete chart still require lattice arguments.

## Realizing the metric and evaluating the graph

[TracePair.moving_pair](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMovingPair.lean)
builds the regular Hermitian pair and its motion for the scalar border.
[TracePair.graph_sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGraphSizes.lean)
deduces the minor and term formulas using the graph equation. They still
require a chart, a trace basis with inverse diagonal bounds, real columns,
and a nonsingular integral frame with an integral adjoint.

## The degree bound for multiplication by an odd number

The Kummer ladder was built for the septic model, but its two invariants
hold for every packet of odd modulus and every curve parameter a of
y² + axy = x + x³.
[multiplication_degree](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerLadderDegree.lean)
reads them at the last step for any term m < 2^K. The pair (B, V)
satisfies T^(2K)·(V(x) − x_m·B(x)) = 0, and both vanish above degree m².
For odd m, `multiplication_degree_odd` adds that V has coefficient 1 at
m² and B has none there. So the first coordinate of [m] has a monic
numerator of degree m². The numeral form was `Kummer.odd_multiplication`,
a Lean-level recursion for each odd n; this one is a single statement
about a term. The inert criteria do not use the bound. Nothing in this
section bears on the global comparison, which remains open.

## Projecting to the positive coordinates

[TracePair.coordinate_cut](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCoordinateCut.lean)
gives the projection and its reader once the integral positive block
and its level equation are known. The symmetric correction is supported
only on the first test. The proof also derives positivity of the bordered
metric from the trace metric and the positive integer scale.

## A rational section from the product determinant

[Coordinates.chart_section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalChartSection.lean)
constructs the initial frame, its transport and a lift with invertible
source image in the constraint kernel. The same nonzero product
determinant as in the integral frame argument suffices. Integral lifts
with the required index bound remain to be derived separately.

## Determinant bounds from the chart and arithmetic data

[TracePair.chart_sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalChartSizes.lean)
constructs the graph, the moving tests and the two determinant
invariants from one ambient isometry. It requires the chart metric
equation, the trace basis estimates and real columns, and evaluated
integral rows with a nonsingular product and integral adjoint. The
rational graph, frame, and section are all computed internally.
The integral lift index and counting estimates remain open.

## Sharing integer arithmetic and Gaussian trace

Moved the general scalar, polynomial and Gaussian trace proofs under
Analysis. The old module paths re-export the shared results for existing
cyclotomic and vacuum calculations.

## Computing the adjoint over an integral basis

[TracePair.order_sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalChartOrder.lean)
uses the actual trace adjoint in the term formula. Integrality of the
multiplication operators and involution gives the trace form and
adjoint integrality. The two evaluated row matrices, product
nonvanishing, real columns and metric estimates still need to be
verified for the arithmetic instance.

## Shared matrix and cyclotomic identities

Separated the Gaussian matrix operations, lattice geometry and the
general cyclotomic inverse construction from the particular ordinary
block and conductor calculations. The former module paths still
provide the declarations to existing clients.

## Dual Gram bounds for the trace metric

[TracePair.order_bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOrderBounds.lean)
gives positivity and the inverse diagonal estimate from a bounded
dual frame. The witnesses tensor and are explicit for the scalar and
prime-power factors. The equality of the actual trace matrix to the
chosen factorization still needs proof.

## Selecting the real basis

[TracePair.select_real](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRealColumns.lean)
derives the real column hypothesis of the integral norm argument
from a star algebra and a scalar i with square −1 and conjugate −i.
The rank computation supplies the half dimension.

## The volume of the constraint and target rows

[Coordinates.chart_volume](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalChartVolume.lean)
computes the absolute determinant of the stacked constraint and target
rows from a nonsingular frame product and the ambient chart. The factor
from the frame is its minor after removing the row scaling. The full
constraint now supplies an integral kernel basis and a complementary
section. In this basis both diagonal blocks have nonzero determinant.
On a balanced graph the source discriminant equals the target determinant
squared times the metric determinant. The arithmetic lower bound for
the section index and the torsion estimate still need proof.

## The ambient discriminant in the integral lift

[Coordinates.frame_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameIndex.lean)
constructs the integral kernel basis and proves the identity
`|det(section image)|² |disc(lift)| = minor² |det(ambient metric)|`
for a square chart with integral frame products. All denominators
are retained. For a positive minor,
[lift_criterion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLiftEstimate.lean)
proves that the required discriminant inequality is equivalent to
`T² |det(ambient metric)| ≤ |det(section image)|²`.
This isolates the arithmetic issue. A trace lattice can have a
nonunit ambient discriminant. Its contribution has to be accounted
for when comparing the rational estimate with the field estimate.
The torsion and row indices have yet to be related to this section.

## Indices from the two isotropic families

[Coordinates.frame_estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLoss.lean)
identifies the stacked constraint with pairing against columns of the
initial and transported frames. Given an integral frame spanning those
columns with integral coefficients and rank at most their number,
the proof computes two positive indices. Their product is bounded by
the absolute determinant of the section image. The first is the
saturation index used for frame transport. The second is the absolute
determinant of the chosen columns in image coordinates.
When the ambient absolute discriminant is at most `L²`, the estimate
uses `minor * L`. Multiplying both inputs of the trace norm identity by
`L` preserves it. The cost of that scaling in the counting estimates,
the actual integral frames and the reduction by the common isotropic
subspace still need to be handled.

## Counting a scalar norm on each field subspace

[RationalBlockRank.image_volume](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockImageVolume.lean)
uses the block rank scan to evaluate the determinant of multiplication
by a field element in any rational basis spanning the same image.
The rational dimension is the field degree times the pivot count.
The determinant is the scalar norm raised to that count.
[image_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockImageIndex.lean)
computes the positive integral quotient of a nonsingular pairing
when the metric factors through such a scalar and both pairings are
integral. Applying this to the trace discriminant requires the
factorization of the trace form and the field span of the actual
columns.

## Normalization by the discriminant of a power basis

[RationalMetricGraph.power_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPowerTrace.lean)
extracts the exact power of the absolute trace discriminant from
an integral trace pairing. It uses an integral power basis stable
under the involution and an independent rational family spanning
a field image. The highest coefficient of a product defines an
integral pairing. Reversing rows proves unimodularity, and the
adjoint identities identify the change to the trace pairing as a
field scalar. The determinant of the coefficient pairing on the
chosen columns computes the normalized positive integer directly.
Application to the actual common and complementary lattices still
requires their span and integrality data.

## The discriminant on the joint lattice

[Side.pair_power](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairPower.lean)
applies the power basis calculation to the joint lattice in the
pair estimate. The kernel of the stacked field equations supplies
generators. The two image restrictions preserve their rational span.
Replacing the trace metric in the joint determinant by the twisted
coefficient form removes precisely one absolute trace discriminant
per common field dimension and gives a positive integer.
[TracePair.exact_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairField.lean)
retains the reciprocal factor from the two dual tests. The scaled
pairing estimate now accepts any proved lower bound on the absolute
determinant of the divided matrix. The analogous factor on the
complement and the cancellation in the final gain remain open.

## Trace factors on the exceptional columns

[TracePair.full_middle](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFullTestBound.lean)
proves the projected discriminant estimate with the square of the
trace discriminant on the lower side when both field tests contribute.
The lower bound on the selected integral minor is still available,
including the stronger bound for a meet. For one field test we now have
the exact diagonal Gram block and its determinant. Its use requires
selecting an entire independent block, since an arbitrary selection of
individual rows does not preserve this determinant.

## All exceptional widths in trace coordinates

[TracePair.middle](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSingleMiddle.lean)
keeps a trace discriminant for each exceptional field dimension.
At width one over the field, the image of the projected tests has
a rational basis consisting of their values on the extra columns.
If both square blocks of that basis were singular, both field rows
would vanish. Thus an entire independent block can be selected.
Its Gram determinant has the prescribed inverse trace factor.
The computed side now provides integral coordinates before selection.
The complementary pairing still needs a determinant divisor of its own.

## Trace normalization on the complementary columns

[Cut.trace_bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCutBound.lean)
reduces the trace power in the full determinant to that of the complementary
dimension. [Cut.tail_power](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarTail.lean)
computes exactly this power in the determinant of the divided pairing,
provided both versions of the pairing are integral after division by the level.
The argument restricts a scalar to the image of the difference of the two
isometries. The chosen lattice lifts need no field structure.
The gain inequality now cancels this power given a determinant lower bound.
The remaining application needs the twisted integral quotient and the two
normalized cut estimates for the same frames.

## The determinant divisor from the original lifts

[Side.trace_quotient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceQuotient.lean)
derives the determinant lower bound for the complementary pairing in
power coordinates. It uses the same integral lifts twice. Field linearity
of the frame transition, right generator and right constraint lets
the scalar pass through the generator identity. The coefficient form
is integral, so the second quotient is integral as well.
[TracePair.side_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSideTraceBound.lean)
reads the remaining exponent from the rational rank.
The next application must identify both gauges and the normalized joint
determinant for the same two lifted sides.

## Both gains in the original field scale

[TracePair.lift_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLiftGain.lean)
and [TracePair.diagonal_gain](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagonalGain.lean)
use the coefficient form on the joint lattice and the unscaled field
term and minor for the two gauges. The mixed estimate obtains the
complementary determinant divisor from the lifts. The equal-map estimate
uses positive terms and retains the meeting minor. Both estimates assume
the integral side and frame data and a bound on the square of the scaled
minor by the corresponding trace power times the original square.
The pair programs must read these normalized quantities, and concrete
frames, representations and counts remain to be constructed.

## Normalized entries for the orbit tables

[TracePair.mixed_entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMixedEntry.lean)
and [TracePair.same_entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSameEntry.lean)
produce the entries expected by the two existing table tests.
The rank comes from exact division of the equalizer width.
The gauges use the original term sizes and the joint determinant
uses the coefficient pairing. Reading the normalized row commutes
with substitution, so the existing orbit criterion can consume the
tables once the frames, row enumeration, and remaining per-term
norm and projection estimates have been supplied.

## Finite sums in the orbit size estimate

[Weighted sums](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedOperatorSum.lean)
now take one squared norm bound per summand with a common scale and
natural weights. The squared cost of the sum uses the square of the
total weight. For [isometries](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalUnitarySize.lean)
the metric contributes just the dimension. The input estimates then
involve only the rational coefficients. We still need the decomposition
of the actual orbit terms and bounds on their coefficients and total weights.

## Keep the two orbit masses separate

The finite [Schur estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSchurOperatorSum.lean)
accepts squared bounds proportional to the product of a direct and
an inverse weight. The bound on the sum uses the product of the two
totals, including when some weights vanish.
[SchurSum.projected](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSchurMass.lean)
applies the estimate to scalar multiples of metric isometries with an
orthogonal projection on either side. The actual representation of an
orbit, its coefficient bounds and the two counting estimates remain open.

## From projected sums to the local tests on pair rows

[SchurSum.of_prices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSchurCoefficients.lean)
reduces the coefficient test to a comparison of natural products of
squared numerators and denominators. The local estimate uses the
discriminant branch only above the scaled minor.
[PairRow.schur_split](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSchurSplit.lean)
supplies both local tests from the same two projected sums. This
keeps the original index of each cut and allows separate projections
and denominators for the main and error terms. The representations,
weight totals and the corresponding arithmetic bounds on each branch
still have to be supplied for the actual orbit terms.

## Arithmetic of the minor branch

[Schur.minor_price](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurPrice.lean)
multiplies two estimates with half the even exponent on the leading
minor. It accounts for the count denominator and retains both row
indices. The level absorbs the two kernel factors, the second
coordinate count and the low moment denominator.
[PairRow.low_size](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSchurLow.lean)
now gives the local test for positive rank with zero discriminant from
a projected representation, two mass estimates and a scale inequality.
The finite kernel bounds themselves and the open cell still need proofs.

## Split an orbit mass into cosets and lattice addresses

[Translate sums](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurTranslate.lean)
handle both distinct and repeated addresses. In the latter case the
packing estimate must control the total in each fiber.
[Schur.kernel_weights](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurKernel.lean)
combines this count with local kernel inequalities and a comparison
with the product of local integrals. Only a lower bound for the product
of squared minor norms is used. The local inequalities, the actual
packing and the lattice sum comparison are inputs.

## Factor the kernel sum on finite product grids

[Grid.sum_product](../../../Derivations/Lean/IPRADerivations/Foundations/GridProduct.lean)
allows a different function at each digit of a radix word.
[Schur.grid_weights](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurSum.lean)
uses this identity to replace the global product-grid estimate with
individual bounds at each place. This applies when the address weights
are a product on that grid. Constructing the packing, the product
majorant and the local estimates for the actual terms remains open.

## Normalize cutoff weights within a frame

[Schur.normalized_shares](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurReduction.lean)
constructs integer weights with a common positive denominator, including
when a frame has zero total cutoff. After scaling, the weights sum to
at most one kernel value per frame at a given coset and lattice address.
[Schur.frame_count](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurFrameCount.lean)
allows any bounded code distinguishing the frames in each such fiber.
Realizing the separation and bounding the actual coefficients by these
weights are still required.

## Use frame coordinates to bound a directional sum

[Schur.cells](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurCells.lean)
packs coordinate quotients into a single radix word. Equal codes force
all coordinates to differ by less than the bucket width. Under the
frame separation hypothesis this gives a valid count.
[Direction.directional](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadSchurGridCost.lean)
accounts for its cost in the local grid bound and computes the cutoff
normalization. Coordinate ranges, separation, local sums and kernel
estimates for the concrete tables are still inputs.

## Pay only for the rank of the right projection

[SchurSum.projected_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSchurProject.lean)
uses the number of independent columns selected in the right projector
in place of the ambient dimension. Multiplication on the right is
distributed before summing, so each scaled isometry contributes the
trace of the projector times its scalar square. The left projector
still acts by contraction. This does not yet exhibit the projections
for the determinant application.

## Combine the two cutoff tables in the minor branch

[PairRow.minor_program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSchurAssembly.lean)
applies the rank estimate to the two computed cutoff tables. The
products of all frame denominators cancel. Only the two denominators
belonging to an individual coefficient occur in its scalar test.
The directional bounds are in the form returned by Direction.directional.
The projected representation, local coefficient and kernel estimates,
and the open cell argument remain to be supplied.

## Signed samples for the two directional sums

[Samples.computed_prices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSchurRowBound.lean) constructs the rational coefficients in the finite Schur estimate. A bound on the absolute value of each signed sample and a comparison of the forward and reverse weights imply the squared entry estimate by finite Cauchy–Schwarz. Reciprocal weights satisfy the comparison identically after clearing denominators, even at zero.

The application still needs to construct the sample tables, control the two weighted sums by the frame tables, and match the resulting operator to the orbit data.

## Schur estimates with changing grids

[PairRow.minor_mixture](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSchurMixture.lean) estimates the minor-dominated branch for a signed matrix quadrature. Reindex the positive terms of each of its two energies separately, then sum first over orbit terms at a fixed node. The two lists of nodes can differ in size. Each node may use its own lattice frame and normalized cutoff. The bound uses the sum of their individual costs.

Clamped phases with reciprocal weights satisfy both pointwise comparisons. Their values agree with the given phases in range. The orbit application still needs concrete grids, the maps on the positive supports, a bound on total cost, and the comparison of the projected operator with the required orbit sum.

## The discriminant branch at both moments

[PairRow.open_moments](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOpenMoments.lean) handles strict dominance of the term discriminant over the scaled leading minor. The proof uses positivity of the original index and does not need an index-one calculation or a positive minor. It bounds the change in exponent from the frame scales, combines the place estimates, and pays for the cutoff error separately using cubic decay.

The principal and cutoff norm estimates are still inputs, as are the real-place comparisons, the volume normalization and bounds on the surrounding arithmetic data. The statement is a conditional local estimate for the two orbit tests.

## Recover the volume bound from the dimension proof

[frame_budgets_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameBudgets.lean) derives the main moment comparison and the cutoff normalization under the existing supply, geometry and cardinality hypotheses. The dimension proof now retains its forward volume estimate and positivity of the denominator through the descent to the marked chart. The same estimate serves both proofs. The existing at_coordinate theorem still returns the dimension comparison alone.

The cutoff normalization uses the explicit degree numerator, unipotent order, and a bound for each factorial in the frame denominator. No new upper bound on the rank is required. The geometric and cardinality hypotheses themselves remain open.

## Compute the place constants in the discriminant branch

[PairRow.open_table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOpenTable.lean) combines the two comparisons from the dimension argument with explicit rational frame columns. At a place with scale M/D the column at position i has squared scale (M/D)^(2(ρ−i))/N. The calculation keeps the denominator, bounds the weighted product, and uses the maximal radius. Positivity and the local comparisons follow directly from bounds on the scale and degree programs.

The remaining geometric estimates include the principal pairing with the computed constant, the cutoff error and the comparison of volumes. The scale and degree programs still have to be matched to the actual action.

## Cancel the open-cell volume factors

[PairRow.open_measure](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOpenMeasure.lean) derives both local size bounds with an explicit rational normalization. Count classes separately from the matrix dimension in the reference moment and the two selection tests. For D classes of C coordinates each, the dimension covers D C. This saves one factor C in the pair count. The two unipotent factors in the squared covolume pay for the labels and the truncated level rank.

The odd frame interval gives an exact product of factorials and a common power of the root clock. The [sphere bound](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadOpenSphere.lean) cancels that product, allowing a factor two per place for rounding. The [ordinary conductor estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOpenClock.lean) supplies the fourth-power inequality from the supply guard.

The remaining inputs include the degree and coordinate comparisons for the actual table, the geometric pair count, the principal pairing with this computed constant and the cutoff error.

## Compute the degree at the ordinary query

[open_measure_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOpenMeasure.lean) applies the volume calculation at the query with the same rank, primes, root clock and π sample as the dimension proof. The degree numerator at a place uses the large weight in the marked block and the off weight elsewhere. A [two-block product](../../../Derivations/Lean/IPRADerivations/Foundations/TwoBlockProduct.lean) evaluates the numerator product, including an empty block. The unit denominator is constant. This discharges the degree comparison and positivity for the specified rational table.

It remains to realize the geometric inputs and prove the principal and cutoff bounds with these constants. The theorem takes the separate class and label counts, scale estimates and dimensions explicitly. Both local conclusions use the same principal matrix and error.

## Match the two local estimates to the same pair programs

[PairRow.pair_size](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentSplit.lean) combines the discriminant and minor bounds. At positive link corank take the identity moment times M^(k f) / b^(5 k f), saturating the mixed rate inequality. The existing comparison for the frame amount pays this price. The minor estimate transfers to the same ratio or the smaller identity moment at corank zero. The dimension inequality pays for the diagonal test. The [ordinary pair program](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPairPrograms.lean) no longer needs the coordinate bound to evaluate its rates.

For a mixed pair, [equal_term_flags](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEqualTermRank.lean) proves both normalized terms vanish at corank zero. The off-diagonal hypothesis only gives one original vanishing. It forces a short exceptional block on both sides, incompatible with a positive normalized term at equal maps.

The [minor estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMinorMixture.lean) now uses the ordinary prime, level, even rank and coordinate estimate. Constructing the actual quadrature, its operator representation, and the geometric bounds on both families of slices remains necessary.

## Split on the local gauge inside the ordinary query

[pair_size_of_supply](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPairSize.lean) uses a single cut, matrix and product of the label and class counts. Compare the term with the level times the minor inside iPRA. On the strict side use the computed place table and explicit principal and error bounds. On the complementary side, including equality, apply the two signed quadratures. The coordinate estimate and shared dimension step supply both transfers of scale.

The local conclusions now have the precise rates used by the pair programs. Applying them to whole tables requires realizing the cuts and matrices, proving the branch-specific bounds and accounting for every contributing pair.

## Separate row estimates from locating a contributing pair

The [ordinary orbit test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPairPrograms.lean) now takes the actual pair sizes at each entry of the mixed and diagonal tables. [Verification](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentRows.lean) reads the matrices at the recorded output, left and right indices. It uses the same level and exponents throughout. A contributing pair only needs a row with the correct indices. The second term determines the piece. Nonpositive pairings need no row.

The proof derives the two selection predicates, including the mask bounds. The remaining location data include reference counts, both projections and the combinatorial assignment of contributing pairs. Actual table realizations, cut geometry, analytic bounds and the other orbit estimates are still required.

## Compute the contributing pairs

[Filtered triples](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredTriples.lean) enumerate a decidable subset of an array of square blocks, including empty dimensions. Each retained address has a rank and each rank recovers its address.

For either orbit test, [compute the location](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairScanRouting.lean) of every positive required pairing at an enabled output. [Every row](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairScanRows.lean) has bounded indices, an enabled output, the correct label relation and positive pairing. The size, reference count and projection estimates still require geometric input.

## Specialize the two scans to their output masks

[The orbit location theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitScans.lean) uses the unlisted mask for the mixed terms and the threshold mask for the diagonal terms. The two projections now take the computed table lengths and parameters. Their decoders and multiplicity bounds, the shared reference moments and the row estimates remain to be supplied.

## Compute the projection decoder and identify disjoint matrix blocks

[Bounded key lookup](../../../Derivations/Lean/IPRADerivations/Foundations/FiniteKeyLookup.lean) constructs the inverse needed for the frame count. [A projection, a mark and two frame numbers](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameProjection.lean) suffice if the projection preserves the label and divisor comparison, the indices fit their bounds and the four coordinates separate the rows.

Self-adjoint maps can move across the Hilbert–Schmidt pairing on either side. Thus matrices separated by a block projector cannot give a positive contribution. The application still needs the geometric frames, their bounds and separation on each reference fiber.

## Recover both projections from lists of individual terms

[Pair projection by ranks](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFramePairs.lean) implements the injection used in the reference pair count. The output and each matrix index form a term index below the product of the two dimensions. Their ranks in the list over the common mark and reference row suffice to decode the pair.

[Both orbit locations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitFrameLists.lean) follow from the reference moments, tag range and row tests. Each row needs the projection comparison, block separation for distinct marks, membership of both terms and a bound on the number of individual terms. The geometric construction of those lists and the reference moment estimates are still open.

## Instantiate the finite frame lists at the ordinary query

[The query theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) chooses both filters, lengths, index programs, configuration terms and decoders. Its remaining frame premises are the shared reference moments and checks on individual retained rows. The mixed and diagonal rate tables, size tests, matrix model and geometric comparisons still need proofs from the underlying data.

## Count terms by six frame coordinates

[Bound a filtered count](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredInjection.lean) by the range of a key that separates retained terms. [The six-color estimate](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameColorCount.lean) combines the cell rank, product matrix, lift, definite residue, short vector and isotropic residue. Their product fits the single-term exponent even when both occurrences of the isotropic dimension are bounded by the frame length.

[Apply the estimate to the pair tables](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairFrameColors.lean) using the label of the projected reference row. The geometric constructions of the colors, their range and separation, the lattice data and the reference moments remain open.

## Recover short integral vectors from residue words

[Quadratic separation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeBall.lean) holds for every positive definite integral metric. A difference divisible by q either vanishes or has squared length at least q². Two points of squared length at most T have difference of squared length at most 4T.

[Encode a list of lattice vectors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeList.lean) with one residue per scalar coordinate. For the two frame radii, [the next exponent gives strict separation](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadFrameRadii.lean) when the base is at least nine and bounds the place count. The actual arrays, their norm estimates and the remaining frame coordinates still need to be supplied.

## Compute the six frame colors from lattice columns and residues

[Count a filtered list](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameWordCount.lean) from a rank, two short arrays and three residue lists. Use the same integral form for the two arrays and the corank of the reference row for the complement radix. [Both pair selections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairFrameRealization.lean) now admit this test. The geometric application still needs the actual columns and residue labels, their length bounds and the proof that agreement identifies the retained term.

## Supply the frame encoding arithmetic at the ordinary query

[Bound the number of places](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameBase.lean) by the base through the conductor estimate and the off-place weight. The same conductor bound serves the Euler and zeta comparisons.

[The two pair selections](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) now use the calculated frame counts. Both take the same positive definite integral form. Construction and separation of the frame data, the pair size tests and the moment and orbit estimates remain open.

## Program the quotient labels along the congruence solver

[Decompose an integral column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicLift.lean) as a multiple of one generator plus a vector in the kernel basis. Reduce its signed coefficient modulo the absolute determinant of the basis. The scaled inverse transfers the excess multiple to the next coordinates.

[The label program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCosetIteration.lean) runs alongside the existing kernel solver. The next steps are to prove integrality of the scaled inverse, carry the bound and the difference invariant through the recursion, and apply this to the three residue lists.

## Construct determinant-bounded labels for an arbitrary integral lattice

[The two label theorems](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLatticeLabel.lean) give a primitive recursive key below |det A| and recover an integral column z with X − Y = A z when keys agree. This handles either sign of the determinant. The proof computes the congruence lattice of the absolute determinant times the inverse modulo the absolute determinant, then proves containment both ways.

The frame application still needs to instantiate the three families of lattices and columns, prove their index bounds, and derive frame separation from the recovered differences.

## Compute all three families of frame residues

[The frame lattice tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLatticeTests.lean) use a basis, a dimension and a list of columns for each family. When the cell rank and product array agree, the bases must agree. Label equality then supplies integral difference witnesses in the lift, complement and isotropic lattices.

[Both pair selections](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) now use these computed labels. The remaining geometric inputs include the choice of bases and columns, determinant and length bounds and the moves recovering equality from the differences.

## Compute the scalar index on a saturated complement

[The kernel label](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelScalarLabel.lean) uses fewer than or exactly d^r possible values, where d is the absolute determinant of the represented scalar and r the field corank of the constraint matrix. A collision on the same affine fiber computes an integral kernel vector whose scalar multiple is the original difference.

This proves the complement calculation for an integral ambient basis. The frame application needs the ambient coordinate map, the constraint matrix and the norm estimate on the scalar coming from the leading minor.

## Compute the complement lattice in both frame counts

[The complement programs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelFamily.lean) take ambient columns, a constraint matrix and a scalar. [The frame tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) now use the scalar norm and field corank to bound every label. For columns with equal constraint values the comparison returns the original difference as a scalar multiple of an integral kernel vector.

The geometric argument must supply the actual constraint, the ambient columns after aligning the lifts, the norm estimate for the scalar and the move realizing this difference. The lift and isotropic lattice inputs and short-vector estimates also remain open.

## Recover integral vectors for the lift comparison

[The lift family](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramResidueFamily.lean) now computes its matrix as Xᵀ G X. [A collision](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramResidueLift.lean) supplies an integral vector in the span of the columns of X whose pairing against X is the original difference. This is the linear equation needed for the move aligning lifts.

[The index estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramResidueBound.lean) factors out the field discriminant from a trace determinant bound. Its application still needs the order data and the actual column family with that bound. The unipotent move using the resulting vector remains to be constructed.

## Assemble integral corrections for the frame comparison

[Recover the correction matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramCorrection.lean) from a list of Gram residue collisions with a variable number of columns. Both frame counts now supply its integrality and the equation P E = U − V.

[The common fiber theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramFiberAlignment.lean) moves A to A − E J when P A = U J and P B = V J. The difference from B is then in the kernel of P. The application must still realize the change by a permissible group action and justify the complement comparisons for the moved columns.

## Construct the level transformation in split coordinates

[An integral Eichler map](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEichlerMap.lean) is now available over a rational split metric with integral middle form G = Hᵀ + H. The map has determinant one, preserves the metric, and differs from the identity by M times an explicitly computed integral matrix. An integral trace-one operator supplies H without division by two.

The [action on stacked columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitColumnAction.lean) changes the middle coordinates by −M E J. The application still has to specialize the split coordinates, verify the frame stabilizer conditions and use the resulting alignment in the complement comparison.

## Fix the reference frame and preserve its products

[The split action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEichlerFrame.lean) realizes the change of middle coordinates by a level transformation fixing every perpendicular reference frame with zero bottom block. The products with such a frame are unchanged.

[Extend a Gram correction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEichlerTransport.lean) along a pair of coordinate maps intertwining the two projections. This retains one label per original column. [The stabilizer calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEichlerTraceFrame.lean) works with the regular representation of an integral trace-one scalar. The arithmetic application must supply the scalar, the coordinate maps and a common choice of lift in each class.

## Evaluate scalar extensions and choose one lift per class

[The evaluator](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBasisEvaluatorAction.lean) is built from the multiplication table and intertwines every block-linear map. [Factoring through the lattice projection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBasisEvaluatorLift.lean) now reduces compatibility to matrix identities.

[Bounded search](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameAnchor.lean) finds an enabled term with the same rank, products and lift residues. Frames with all colors equal choose the same term. The next comparison must use this common target when forming the two moved middle blocks.

## Move both retained terms to the selected lift

[The two frame counts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLatticeTests.lean) now use the same bounded-search representative for both terms of a matching pair. The search depends only on the filter and the first three colors. From the individual lift equations and split metric data, [each move](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMotionAction.lean) fixes the reference frame, preserves the metric and gives the representative's projected middle block.

This leaves the input geometry, matching the complement columns with the normalized differences, the last isotropic comparison and separation of the resulting frame orbits.

## Recover divisibility on the complement for both moved frames

[Read the complement list](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameDifference.lean) in the coordinates of the normalized block relative to the selected representative. Compatibility of the two projections and the verified moves imply that the packed columns are in the kernel. [Cancel the representative](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameDivisibility.lean) to obtain an integral multiplier matrix for the difference between the two projected blocks.

The separation step now receives the scalar divisibility equation directly. It remains to specialize the scalar to the level times the leading minor, clear the inverse of the padded matrix, remove the short tail and compare the final isotropic entries.

## Short columns and padded products

[truncate_short](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPaddedTruncation.lean) proves that if A − B = M Z Y with Z integral and Y invertible, we can replace Y by any matrix agreeing on the initial rows whenever the remaining columns of both A Y⁻¹ and B Y⁻¹ have squared norm at most T in the same positive definite integral form and 4T < M². Each corresponding column of Z vanishes. The frame application still needs the factorization, the metric bounds and the agreement on the initial rows.

## From field-scalar divisibility to a product with the original lower block

[reduce_difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPaddedReduction.lean) extends the integral quotient V by the regular representation and multiplies the extension by an integral D satisfying D Y = I ⊗ δ. When the original scalar is M δ, the extended difference factors through Y. Truncation and evaluation at the algebra unit yield A − B = Z (M J) on the original columns with integral Z. The lemma takes the padding, scalar identity, invertibility and metric bounds as inputs. The next step is to act by this correction in the ambient lattice.

## A second level transformation on normalized frames

[Padding.realign](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameRealignment.lean) embeds the recovered multiplier in the middle lattice and acts on the first transformed frame. It proves that the resulting transformation fixes the reference and that the two projections agree. This uses an integral embedding orthogonal to the reference with the projection as left inverse. It also requires the padding data, the two metric bounds and the projected difference from the kernel calculation. Equality of the isotropic parts remains separate.

## Apply the second move in both frame counts

[FrameLattices.unique](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) uses a separate shortness bound at each row. Agreement on the padding data transports the other row's bound. The kernel residue now supplies a second level transformation fixing the reference and aligning the complement projections. The remaining identification implication takes this action and the isotropic congruence. This reduction still needs actual data for the row tests and the last implication, including the final isotropic comparison.

## The integral skew equation for the isotropic correction

[solve_integral](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSkewSystem.lean) constructs an integral skew matrix S with S P = Dᵀ X K when Pᵀ X is skew, D P = P K and X A P = X K, for integral P, X, A and D. The two actions allow separate rational coordinates on the domain and codomain. This is the algebraic step for the third comparison. Its use on frames still requires the residue quotient, the Gram identity and the adjugate relation on the relevant columns.

## A central level transformation matching the top blocks

[central_solution](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCentralSolution.lean) constructs a level transformation carrying one split frame to another and fixing the reference. The proof cancels the positive level and nonsingular scalar action from the mixed Gram product to obtain the skew hypothesis on the quotient. The action has determinant one. The application still needs the top-block congruence, the adjugate identity on the quotient, and agreement on the lower and middle blocks.

## Recover the adjugate equation in the two rank cases

[central_pair](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCentralPair.lean) replaces the equation on the quotient with two alternatives. On the shared columns the top differences vanish after multiplication by the adjugate, so the extra rows can be discarded. At the top rank a projection selects the lower rows and its transpose fixes the top difference. Skew symmetry transfers the kernel relation to that difference. In both cases cancellation of the nonsingular weight gives the needed equation on the integral quotient. The actual comparison still has to furnish the rank data, the scalar congruence and the matching blocks.

## The matrix quotient from the third residue comparison

[RationalGrid.factor_difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGridWitnessProduct.lean) turns N² congruences on h-dimensional columns into a single difference M Kᵀ X K with integral X and K the repeated minor action. Each block of X comes from an explicit residue witness in the regular representation, multiplied by a fixed integral matrix L. It suffices to check the compatibility of the modulus with L and the minor action on one block. The application still has to identify the differences in the residue array with the top blocks of frames normalized to a common representative.

## Return the central transformation to the original frame columns

[Closing.move](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCentralStep.lean) combines the grid of witnesses with the central shear and restricts the extended matrix equation to the unit columns. It reuses the field and padding hypotheses from the second comparison. The fourth label now refines the choice of representative while retaining the first representative, so the upper blocks for the final residue can be chosen separately at each row. Constructing the actual coordinate and rank data remains necessary.

## Apply all three movements in both ordinary frame counts

[move_to_second](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLatticeTests.lean) normalizes each row against representatives chosen by the first three and first four labels. Both choices agree on rows with the same full color. The final residue then gives a [central transformation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMeeting.lean) carrying one normalized frame to the other. [FrameLattices.unique](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) now invokes the identification implication only after this matrix equation has been proved.

The reduction is conditional. The remaining tests include the actual lattice and padding data, the equality of the middle and lower blocks, the extended Gram equation, the rank and shared-column data, the identification of the residue array with top differences, and uniqueness of the chosen orbit representatives. Both ordinary pair selections use the strengthened proof.

## Recover the lower and middle blocks from products

[ProductCoordinates.lower](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameDecoder.lean) reads the lower block from the matrix of products. [ProductCoordinates.middle](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameAxisAgreement.lean) combines the remaining pairings with the complement projection. Both corrections preserve the reference pairings by orthogonality. The complement projections coincide because both frames use the same second representative. A left inverse for the two coordinate maps recovers the middle block. This needs common reading maps and one reconstruction identity at each row.

## Apply product reconstruction in the two pair counts

[FrameLattices.unique](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) now derives agreement of the middle and lower blocks. The per-row checks specify the product maps and a joint left inverse. The remaining pairwise comparison includes the extended Gram equation, the rank or shared-vector test, the upper residue array and orbit uniqueness.

## Read the upper coordinates of a pair

The [rank split](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameTopProjection.lean) now follows from one condition per row and equality of two decoded arrays. In full rank, the transpose fixes the difference because it fixes each row. In lower rank the tail columns agree through their common labels. A third representative gives an origin that is independent of the last residue.

## Use the fifth label in both frame counts

The [pair proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLatticeTests.lean) transports the third representative using the first five labels. [Closing.from_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMarkedTail.lean) supplies both the rank alternative and the difference equation. The extended Gram equality and three restrictions are still inputs, as is identification of representatives after a meeting.

## Recover the restricted columns and compare extended forms

[FrameExtension.views](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCommonGram.lean) proves all three restrictions and the pairwise Gram identity from individual extensions, their common target and agreement of the normalized middle and lower blocks. The extension maps need only act by the identity when evaluated at the unit.

## Use individual Gram tests for both pair counts

[FrameLattices.unique](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) now proves the three restrictions and extended equality using the same two representatives on both sides. The data for each row must still supply its extension maps and realize the common Gram matrix. The final implication from a meeting to equality of indices is still a hypothesis.

## Compose transformations fixing the reference frame

[OrbitMap.compose_allowed](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameOrbitComposition.lean) computes the integral level correction and all three off-diagonal blocks. It proves that a product is a shear of determinant one preserving the metric and the reference columns. The action on any input matrix composes by the same product.

## Compare the original frames by two products

[OrbitMap.collide](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameOrbitPair.lean) takes the two normalizations and the central meeting. It produces admissible transformations of the original columns and proves equality of their images. This is the instance used by the reference proof of frame-set separation. The transformations are explicit, so the test needs no unbounded search for group elements.

## Apply frame-set separation to the original columns

[FrameLattices.unique](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) no longer assumes that a meeting after normalization identifies two indices. It composes the shears and uses separation on the resulting pair of images of the original frames. This instance of separation still has to be supplied by the construction of the retained list.

## Transport the first target calculation

[Motion.realize_other](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameRealizationTransport.lean) uses the two complement readings and the common lower coordinates to move one row's target equation into the other row's basis. The readings may use different representatives.

## Remove a pairwise target equation

[FrameLattices.move](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLattices.lean) recovers equality of the lower blocks from the product grid. The representative now needs only its own constraint reading and target equation, with a common level and target map.

## Reduce the coordinate checks to one comparison per retained row

[FrameLattices.common_coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLatticeTests.lean) derives alignment from two comparisons with a common first representative. Equality of that representative holds at both uses, for the second move and for the final comparison. The remaining pair test concerns separation of the original frames under the computed products.

## Start the double-coset calculation

[transition_factor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameTransitionFactor.lean) writes Y as (V⁻¹ U) X ((U X)⁻¹ (V Y)). The right factor fixes any columns on which U X and V Y agree. The left factor preserves the metric, determinant and level when U and V do. The source class and right subgroup tests are still needed.

## Certify the left factor of the two-sided equation

[OrbitMap.factors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameOrbitFactors.lean) computes a left factor that is itself a level shear fixing the reference frame. The right factor fixes the source columns. To conclude double-coset equality one still needs to identify the source class and prove the right factor belongs to its level subgroup.

## Apply the factorization to the actual frame collision

[OrbitMap.collision_factors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameOrbitWitness.lean) transports both products to the same reference data. For nonsingular representatives carrying the specified source columns to the two frames, it computes a level shear on the left and a matrix fixing the source on the right. Identification of the source class and right level subgroup remains open.

## A contraction for the positive definite part of a level isometry

For U = I + M A preserving a positive definite integral form, [contraction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLevelContraction.lean) bounds M² times the squared length of A X by four times that of X. If A² X vanishes, A X is already zero by orthogonality. These results give a finite descent argument for the definite part of a source stabilizer.

## Triviality of a definite lattice stabilizer at level greater than two

[RationalLatticeBox.level_free](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLevelFreeness.lean) proves in iPRA that U = I + M A preserving a positive definite integral form is the identity for integral A and M > 2. Bounded induction on the starting squared length suffices. The application to frame separation still needs the induced change of the definite middle space.

## Recovering coordinates of split isometries

[fixed_foot](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitFramePairing.lean) reads the last block of every image of an isometry fixing the first coordinate frame, even when the two middle forms differ. The three coordinate inclusions determine a matrix, and their images under a shear are explicit.

## Determining the split stabilizer from the middle action

[fixed_level_shear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitFrameRigid.lean) identifies every level isometry fixing the first coordinate frame as a specific shear when the middle lattice is positive definite and integral and M > 2. For two different middle forms the projected block still transports the forms and retains the congruence. The comparison of representatives must justify the level, fixed frame and source class hypotheses.

## The right factor of two congruent representatives

Given L X B = Y and L = I + M D, [factor_level](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameFactorLevel.lean) proves B = I + M X⁻¹ L⁻¹ (A − D X) if Y − X = M A. The increment is integral when X, X⁻¹ and A are integral and L is special at the given level. The metric comparison needs no congruence hypothesis.

## Two admissible factors within a source class

[double_of_factored](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameDoubleAction.lean) turns the computed factorization into a pair of allowed maps, assuming congruent integral lifts, a definite common source form at level above two, a fixed first block and a source reference in the span of the fixed columns. The shear formula implies determinant one. Before identifying the classes, the middle block still gives an explicit transport between the source forms at the specified level.

## Extending a fixed frame across different scalar actions

[right_respects](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameScalarFactor.lean) proves scalar compatibility of the computed right factor when the transformations and representatives respect their respective actions. Thus a fixed frame gives a map between the two extended frames. Padding columns sent to the same top coordinates are fixed separately by the right factor.

## Generating the fixed first summand

[fixed_head_of_padded](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameScalarSpan.lean) eliminates the fixed-head hypothesis given the scalar action on each map and two linear expressions of the first summand in the extended source columns and padding. These are individual matrix equations. The middle comparison still works before the two source classes are identified.

## Marked middle spaces

[padded_marked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMiddleMarked.lean) gives the induced map between middle spaces at the prescribed level, including scalar compatibility and the fixed mark. This uses the inclusion and projection equations for the scalar actions, and reads the mark from the fixed source columns. The projection of a pair of inverse maps fixing the first summand again gives inverse maps.

## An integral inverse for the induced map on the marked lattices

[padded_iso](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameClassTransport.lean) produces a scalar-linear isometry with an integral inverse and the required congruence and marked columns. The inverse comes from reversing the two representatives, using the same padding equations. The statement still requires the original congruence, the scalar actions and the integral lift data.

## Class and term order comparisons

[term_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameDoubleCoset.lean) derives equality of term indices from a factorization of scalar-compatible padded lifts. Two class order tests at the computed marked isomorphisms give equality of the class indices, hence a common form. Two term order tests at the resulting scalar-linear double actions then give equality of the term indices. The tests are hypotheses to be verified by the choice of representatives.

## Comparing frame reductions before identifying the lifts

[frame_quotient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLiftLabel.lean) computes a quotient of the difference of the reduced frame images by M from the factored collision and individual lift equations. The two reduction matrices can differ. Once they are identified, subtracting their two increments gives the level witness needed in the class comparison.

## A residue key for the whole frame

[pair_of_frame](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameResidueReduction.lean) derives the common lift congruence from individual matrix lifts and an integral frame. The explicit quotient forces equality of the packed frame keys, including for signed entries. Each reduced matrix is checked against a common decoder at its own key. A choice of the decoder for each fixed label is still needed.

## Discharging the frame separation implication from explicit lifts

[tests_of_selected](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameChoiceSeparation.lean) derives the full frame lattice tests from the individual lift data and order tests on retained pairs. It uses the actual three-move and two-move products, the residue decoder, marked middle isomorphism and two admissible factors. The input has no implication from equality of the moved frames to equality of indices. It still needs representative programs, compatibility of the scalar actions, decoding and the order tests in both directions. The two ordinary pair lists have yet to be specialized to this input.

## Representative selection at both ordinary frame counts

[orbit_from_frame_lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) now takes choices under the pair and two term binders for each mask. The mixed and diagonal frame tests use the derived separation implication. Construction of the actual representative programs and their checks, including scalar compatibility and the two orders, remains open.

## Context for selecting lifts

[ReductionTable.reduced](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameReductionTable.lean) implements the residue decoder with finite key lookup. Repeated keys are allowed when their matrices agree. The decoder and the class form program receive the shared context in addition to their key, so residues and class indices can be reused across levels, labels and queries. The table itself and the proof of agreement for the ordinary data are still needed.

## Deciding the two representative comparisons

[classTest_spec](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMarkedBits.lean) and [termTest_spec](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameOrderBits.lean) reflect the actual isomorphism and double action conditions into primitive-recursive bits. The formulas include the inverse, integrality, fixed columns and scalar equations. These supply predicates for the two minimum searches.

## Searching the scores of bounded predicates

[BoundedSyntax.minScore_le](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedScoreSearch.lean) bounds the computed minimum by the score of any admissible index. The predicate and the score have the same variables. All parameters except the index can be instantiated in a new context. A strict improvement over the cap yields a witness for the new score.

## Selecting in either direction

[BoundedPairSelection](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedPairSelection.lean) computes a capped minimum along either coordinate of a bounded relation. The two comparison theorems apply inside the same context with both indices present. The coordinate swap fixes all trailing parameters.

## Reusing row checks under a pair of binders

[preferred_pair](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedPairMinima.lean) derives both conditional score bounds from equality with the computed minima at each retained row. [onRows_compare](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedRowPairs.lean) supplies the same row check in both positions, preserving the per-row data and the pair-specific premises.

## Ranking frame classes and terms by one row check

[ranked_of_chosen](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMinima.lean) uses the class program for the first score and the row index for the second. The predicates may use both rows. [comparison_of_ranked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameComparisonTable.lean) adds the geometric premises and recovers all four order implications required for frame separation.

## One lift per row in both frame lists

[orbit_from_frame_lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) now uses [minimumTests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameChosenRows.lean) for each of the two masks. The two positions read one lift program, with one class score per term. The quantified order implications are derived from equality with the four search results at every retained row. Constructing the retained tables and proving that each retained term passes these checks remain open.

## Checking scalar actions by rows

[respectsRect_stack](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitActionStack.lean) reduces compatibility with the coordinate action to the three projected blocks. Source and target may have different dimensions. The proof uses the actual Kronecker extension by an identity of variable size.

## Scalar compatibility of both frame products

[full_compatible and normal_compatible](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitActionMoves.lean) compute the scalar actions on the summands by inclusion and projection. [comparison_of_ranked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameComparisonTable.lean) now derives scalar compatibility of both products using the component equations. The remaining checks concern the projections, each correction and its dual and Gram block, and the final central correction.

## Scalar compatibility for arbitrary columns

[respects_extend](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarTensorMap.lean) reduces compatibility of an extended correction to the single source map. It applies to every choice of columns. [respects_linear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarRegularMaps.lean) derives the corresponding result for a regular representation by testing each basis scalar.

## Computing the two scalar-compatible columns

[Motion.respects_correction and Padding.respects_second](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarMovement.lean) reduce the two column equations to the source map, the embedding and the adjugate. [respects_adjugate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarAdjugate.lean) derives the last equation from the regular blocks of the padded matrix, its nonsingularity and the scaled inverse relation.

## The root of the residue polynomial over ℤ/q and the embedding of E

[tower_root](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerRoot.lean) proves, in the tower packet (ℤ/q)[Y]/(f₀(Y)^D − pU₀) of `monic_substitution` with q = p^k, that X = f₀(Y) in packed form satisfies X^D = pU₀ and that Newton's iteration from Y gives an exact root W of f₀ with f₀'(W) invertible and W = Y + X·C. Its one hypothesis beyond those of the packet is an inverse u₀ of f₀'(Y) modulo X, stated as 1 − f₀'(Y)·u₀ = X·b₀ for given vectors u₀, b₀; no such certificate is produced for an actual f₀. The lift is `parameter_hensel_exact_root` of HenselNewtonLift; its unit law is `monic_unit_action`, which holds in every monic packet, so the theorem assumes nothing on the coefficient interface beyond the four classes of `monic_substitution`. `relation_of_root` and `root_inclusion` state for any monic packet that a root w of f₀ satisfies the relation of E = (ℤ/q)[w]/(f₀) and that evaluation at w is a coefficient homomorphism from E; `tower_inclusion` is the instance at W, the embedding of E into the tower packet. This replaces, in the paragraph on the presentation without the power matrix, the statement that the lift of the root to ℤ/q and the embedding of E are not in the library. Still open there: the certificate for an actual f₀, the residue map of the tower packet to k[X]/(X^I), the isomorphism with E[X]/(X^D − pU), and the conditions `wordLow` and the read of `originalJet`. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Dual actions in rational coordinates

[respectsRect_transpose](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarAdjointMap.lean) transports compatibility through the transpose. The dual matrix is computed by evaluating the action on conjugated basis columns and transposing each result. [dualActions_reverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarDualInvolution.lean) proves the reverse relation for an involution by bounded induction on the scalar vector.

## Scalar compatibility from the half form

[correction_of_column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarCorrection.lean) derives the dual and Gram block equations from a compatible column, a balanced half form and the symmetrization identity. [respects_solution](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarSolution.lean) handles the alternating central correction by transposition and composition.

## Scalar action on residue witnesses

[quotient_factor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarGridFactor.lean) splits the quotient into a repeated pairing and regular blocks. [respects_quotient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarGridAction.lean) proves compatibility with the conjugate dual action. The pairing hypothesis holds for the basis trace Gram matrix of a star algebra.

## Checking scalar compatibility before choosing anchors

[full_of_data](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarLocalMoves.lean) works for every second frame and both anchor addresses. Its [scalar data](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarLocalData.lean) refer to the individual frame only. The proof also uses the setup, padding checks and central data already included in a ready row.

## A common reference for selected lifts

[shared_via](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCommonFields.lean) and [admissible_at_source](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameSingleChecks.lean) transfer the degree, dimension, metric and level of a selected lift via its reference address. The [row comparison](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedRowPairs.lean) now has a specialization with one premise for each row and no pair-specific premise.

## Individual row checks in both frame lists

[minimumChecks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameChosenRows.lean) now quantifies once over retained terms, checking each term against one common reference. [geometry_of_single](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCommonGeometry.lean) combines the rows, reusing their setup, padding and closing data. [orbit_from_frame_lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) uses this derivation for both masks. The actual retained lists, their scalar structures, lifts and minimum checks remain to be constructed and verified.

## The speed of the inert tests at every prime

[translated_speed](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TranslatedSpeed.lean) produces the speed α of the inert criterion in the translated extension of a weighted packet, the extension of degree 2D with X = Y² + δ for which `translation_split_linear` supplies `splitCoeffMap` and `coeffLinear`. For q = p^k, a unit u modulo q and inverses of 2 and δ modulo p, the term `translatedSpeed` satisfies the two hypotheses of `inert_polynomial_tests` on the speed in their literal form: the unit fixes α, and `coeffMul α α` equals `coeffScale (pred q) (coeffScalar δ)`; in addition α is Y plus a multiple of X. `translated_speed_prime` takes a prime p with 2 and δ nonzero modulo p and computes the two inverses. The proof starts the square-root lift `parameter_square_root` at the generator, using Y² = −δ + X, X^D = pu and the inverse −Y/δ of Y modulo X. Before, a speed in a coefficient extension was produced only at the prime 3 for δ = 7. Of the six inputs of the inert case this supplies the speed for every odd prime not dividing δ and every δ, in that one extension; the scalar b with the congruence on the derivative of order p², the generator with its residue tests, the action at α and the theta data remain inputs, and the criterion has not been instantiated with this speed. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Constructing the full split action

[frameScalars](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitScalarBlocks.lean) stacks the action on the conjugate dual, the middle summand and the free module. Both the projection equations and the compatibility of the middle inclusion follow for the computed action in iPRA.

## Constructing the middle scalar action

[retract_inclusion and retract_projection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarLatticeCoordinates.lean) construct the action on a retract of a free module. Its coordinate dimension can differ from the dimension of the surrounding space. [balanced_trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarLatticeForms.lean) transfers a trace form with regular coefficient blocks to those coordinates.

## Computing frame actions from coefficients

[scalarData_of_coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarModelInputs.lean) obtains the single-frame scalar equations from algebra coordinates, including the half form and a weighted trace pairing. The input still checks the source and padding in free coordinates.

## Computing the actions on a lifted frame

[admissible_of_image](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarModelData.lean) constructs both scalar tables of a representative from its matrix. The checks on the original space include commutation with the conjugated middle projection and a spanning equation for the image of the first summand.

## Compute scalar actions in both frame lists

[PairScan.Choices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairFrameSelection.lean) supplies one chart per pair and one matrix representative per retained term. [tests_of_chart](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarActionPair.lean) builds both scalar actions of each lift and uses the common action computed at a fixed address. Both masks in [orbit_from_frame_lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) use this construction. Concrete charts, representatives, their image checks, and the required minima remain open.

## Read the matrix increment from the frame residue

[rectKey_quotient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeRectQuotient.lean) recovers an integral quotient for any two integral rectangles with equal packed residues. [lift_of_decoded](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameDecodedLift.lean) uses the matrix returned by the decoder on the image columns. It requires the decoder to return an integral matrix with the right residue.

## Only the class and matrix vary in a representative

[Representative.lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarModelData.lean) computes the reduction and level increment as well as both scalar actions. Both lists at the ordinary query use the computed lifts in the class and term comparisons. The chart still needs a decoder with the correct matrix residues, and the representatives must satisfy the image and minimum tests.

## The extension and the speed in the form of the inert criterion

[translated_inert_data](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TranslatedInertData.lean) states, for a prime p, d ≥ 1, `rem p two ≐ one`, b nonzero modulo p and `noRoot p δ`, with q = p^(2d), j = `primePowerInverse p (d+d) b`, D = `inertDegree p`, u = `pred q * j`, R = `weightedRoot q p u`, J = `two * D`, r = `translatedRelation q p D u δ`, x = `translationEmbeddingData q p D s u δ`, y = `translatedData q D R S δ` and α = `translatedSpeed p (d+d) D s u δ (primePowerInverse p one δ) (primePowerInverse p one two)`: `splitCoeffMap packedEvalBody evenRetraction q D R S J r s x y`, `coeffLinear` for the same data, `coeffMul q J r s (coeffUnit q J r s) α ≐ α` and `coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ)`. These are the first two conjuncts of the hypothesis `data` and the hypotheses `hα` and `sqα` of `inert_generator_tests` (TerminalNullCouplingThetaInertGenerator) at φ = `packedEvalBody`, ψ = `evenRetraction`, with the same q, j, D, u, R as in that theorem. The inverse of u is (q−1)·b (`weighted_unit_inverse`), 2 is nonzero modulo an odd prime (`two_nonzero_of_odd`), δ is nonzero by `noRoot_not_dvd`, and D ≥ 2 (`inert_degree_two`). Not written: the instance of `inert_generator_tests` at these data, which would leave as its hypotheses the implication for `primeSquareResidue`, the certificate of the action at α (`hA`, `hB`, `cert`) and the theta data (`hP`, `norm`, `he`, `balance`, `test`); that module rests on about 2,270 modules that are not compiled on the machine where this was written. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Lookup in the retained list

[onRows_match](../../../Derivations/Lean/IPRADerivations/Foundations/PackedRowAgreement.lean) transfers a property of retained rows to a representative selected by key. [rowDecoder_at](../../../Derivations/Lean/IPRADerivations/Foundations/PackedRowSelection.lean) computes its value from the row terms with all parameters packed. No separate key table is needed.

## Height two at an inert prime from one complex multiplication

[projected_prime_square_of_speed](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ProjectedSpeedSquare.lean) proves, for a prime p > 2 with `par p ≐ one` and `noRoot p δ`, a coefficient packet at precision p^k with k > d ≥ 1, a curve parameter a, an element α fixed by the unit with α·α = `coeffScale (pred q) (coeffScalar δ)`, and a series g with `jetRescale α Y ≐ evalJet Y g` for the translated coordinate Y of a: the multiplication series of p of the reduced curve, `scalarAction p D U zero d A p` in the packet reduced modulo p, vanishes below p² when p² ≤ d + 1. The proof is that of `projected_prime_square` with the speed and its realization as hypotheses in place of the construction from a fourth root of 63: the reduced series has no rows prime to p, commutes with the reduced multiplication by `primitiveSeed p` and with the reduction of g, whose linear row satisfies ᾱ^p = −ᾱ by `frobenius_opposite_root`, and `prime_square_vanish` concludes. It holds for every δ; the packet may be an extension that contains α, such as the translated extension of `translated_inert_data`. This is the vanishing half of the input `primeSquareResidue` of the inert case, derived from the action at α; the unit scalar at row p² is not derived, and the action at α itself remains an input. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Construct the shared matrix decoder

[commonData](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarActionRows.lean) builds the decoder and packs the list parameters. [minimum_of_chart](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScalarActionPair.lean) recovers integrality of each decoded matrix from the selected row. The remaining residue test compares the full matrix key with that of the selected matrix at the same column key. Both masks use this construction.

## Restrict the residue comparison to exact collisions

The reference proof of [IsNearTermAt.eq_of_frameImage_eq](../../../../grh/Lean/grh/src/New/Spanning/RemainingTerms/FrameCount.lean) uses equality of transformed frames. [checks_of_scored](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameResidueOrders.lean) lets each row carry its own label. Only exact collisions force these labels to agree. A forward and a reverse search use the same bounded predicate even though the two frame moves differ.

## Use full matrix residues for both masks

[score_selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMatchedKeys.lean) returns an integral representative in the right residue class. [tests_of_keyed](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameKeyedSelection.lean) supplies the comparison for both masks of [orbit_from_frame_lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean). This removes the column-key agreement premise. The actual rows must still pass the two exact-collision searches and the four class and term searches.

## Extension, speed and generator of the inert case in one statement

[translated_inert_seeds](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TranslatedInertSeeds.lean) composes `translated_inert_data` with `quadratic_seeds`. For a prime p, d ≥ 1, `rem p two ≐ one`, b nonzero modulo p and `noRoot p δ`, and with q, j, D, u, R, J, r, x, y, α as in `translated_inert_data`, G = `maximal p two (rem δ p)`, l = `rem G p`, m = `coef p G one`, c = `primePowerInverse p one (mixedNorm δ l m)` and Z = `mixedSpeed q J r s l m α`, it proves ten statements: `splitCoeffMap` and `coeffLinear` for `packedEvalBody` and `evenRetraction`; `inverseNormResidue p (d+d) J r s Z c (inverseNormError …)`; `primitiveResidue p (d+d) J r s (coeffLift p (d+d) J r s Z) (pred (pw p two))`; the two statements on the speed; `le one l`, `le one m`, `neg (dvd p c)` and `rem (c * mixedNorm δ l m) p ≐ one`. These are the first four conjuncts of the hypothesis `data` of `inert_polynomial_tests` and its hypotheses `hα`, `sqα`, `hl`, `hm`, `hc`, `inv`, at φ = `packedEvalBody`, ψ = `evenRetraction`, W = `inverseNormError`; `mixedSpeed` and `linearSpeed` have the same defining term. So for the translated extension the inert criterion is left with `hp`, `hd`, `odd`, `hb`, the fifth conjunct of `data` (the implication for `primeSquareResidue`), the certificate of the action at α (`hA`, `hB`, `cert`), `hδ` (from `noRoot_not_dvd`), and the theta data (`hP`, `norm`, `he`, `balance`, `test`). The instance of the criterion is not written here: its module rests on about 2,270 modules not compiled on this machine. Compiled alone against stored objects of its imports, after compiling the 29 modules beneath `QuadraticSeeds` that were missing here; axioms propext, Classical.choice, Quot.sound.

## Certifying the minimum searches

[preferred_iff_bounds](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedRowOptimality.lean) proves that both searches succeed exactly when all eligible pairs obey the two score bounds. [preferred_iff_equal](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedScoreEquality.lean) specializes this to a single relation, including asymmetric relations such as the exact frame comparison.

## Exact conditions for all six searches

[keyed_iff_comparisons](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameKeyedList.lean) separates the individual row checks from two pair conditions. The residue labels agree on exact frame collisions, and the class and term scores obey the applicable inequalities. The theorem goes in both directions, so a construction proving these properties supplies the searches directly. Proving them on the RH lists remains open.

## The leading coefficient at p² squares to one, for every packet

[prime_leading_square](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/KummerHeightTwo.lean) proves, for a prime p = 2h + 1, a packet (p, F, W, 0) of modulus p with 1 ≤ F and W < p^F, and any parameter a: if the multiplication series `scalarAction p F W zero D a p` at D = 2p² + 2p vanishes below p², then its coefficient b at p² satisfies unit·(b·b) = unit. `square_rows_of_ladder` is the model from the Kummer ladder for an arbitrary packet and parameter (the numerator of the first coordinate of the p-th multiple has degree p² and top coefficient one), and `leading_square_of_rows` compares leading terms. Both are the proofs of `square_rows_model_of_ladder` and `septic_leading_square_rows_at` with the algebra of a fourth root of 63 replaced by parameters; `squareRowsFor` is the model formula with the packet and the parameter as arguments. `speed_leading_square` combines this with `projected_prime_square_of_speed`: for a prime p > 2 with `par p ≐ one` and `noRoot p δ`, a packet at precision p^k with k > 2p² + 2p, an element α fixed by the unit with square −δ and a series realizing the speed α on the translated coordinate, the multiplication series of p of the packet reduced modulo p vanishes below p² and has a coefficient with square one at p². So an action of a square root of −δ gives height exactly two at every such prime, for every δ. The input `primeSquareResidue` of the inert criterion asks for more: a scalar b, and the congruence at precision p^(p+1) for the derivative of order p² of the second coordinate; neither the scalar nor that congruence is derived here. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Transport the full residue before comparing labels

[The two directed maps](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameFactorReverse.lean) relate the source lattices of a collision. The level changes on the left disappear on reduction. No equality between the original matrix residues is needed to prove integrality, transport of the forms or the two inverse identities. The label argument still has to identify positions in a common finite set.

## Compare labels across different finite presentations

[Filtered rank transport](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredRankTransport.lean) proves that enlarging a list can only move the item at a fixed position to the left. Two inclusions and a common position identify the item even when the two filters use different parameters. This supplies the counting part of comparing two residue labels.

## Transport relative keys for a finite coset search

[Changing the base matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameRelativeResidue.lean) transports every relative residue by the same right factor. The argument works for arbitrary integral candidate representatives and uses the equality of residue keys in place of an equality of integral matrices.

## A square root of one near a scalar

[scalar_square_root](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarSquareRoot.lean) proves, in any monic packet (q, F, R, S) with q ≥ 2: if m is reduced and nilpotent, s·s ≡ 1 and 2·s·w ≡ 1 modulo q, and (s·1 + m)² = 1, then m = 0; `square_root_is_scalar` restates it as s·1 + m = s·1. The square expands to 1 + 2s·m + m², so m = N·m with N = −w·m nilpotent, and `nakayama_zero_of_fixed` applies. It is meant for the coefficient b at p² of `prime_leading_square`, whose square is one: in a packet whose reduction modulo p is local, b is a scalar plus a nilpotent, the scalar has square one modulo p, and the lemma then makes b that scalar. Three steps of that argument are not written. First, the decomposition of an element of the reduced weighted packet 𝔽_p[X]/(X^D) as its constant coordinate plus a multiple of X, with X^D = 0 there. Second, the descent of the vanishing below p² from an extension that contains the speed (where `projected_prime_square_of_speed` applies) to the base packet, through the retraction of the split coefficient maps. Third, the choice of the scalar as one term before the precision, as `QuarticAction` and `projectedCurveAction` require. With them, the inert input on the action of p would follow from the action at the speed for every discriminant. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Compare coset labels by position

[The finite coset test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetMatch.lean) requires integral representatives, membership of the identity and closure under products. The two matrix changes must belong to the reduced stabilizer. These hypotheses and equal positions now give equal residues. Constructing the particular table and proving its membership tests for the orbit calculation remain open.

## Extract the two changes before identifying the contexts

[Collision transport](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetCollision.lean) reads both source forms independently, with the two context tags still distinct. [The catalogue criterion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetSources.lean) asks that inverse integral isometries between listed source types fixing the columns and respecting scalars reduce into the membership test. It makes no reference to a search or to the equality of two scores.

## Supply the two residue searches by a mark on each retained row

[The list theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetSelection.lean) now derives collision labels from individual geometric data and the position of each representative in the translated residue list. This is a sufficient criterion for the existing checks. The concrete source catalogue, finite coset data, row geometry and ordering proofs remain to be supplied.

## Compute the representatives of the finite coset table

[The canonical decoder](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetDecoder.lean) reads a nonnegative integral square matrix from any candidate key. It recovers the original key when given the key of a matrix. This discharges integrality and coverage, leaving the reduced stabilizer membership program, its closure and its compatibility with the listed source types to construct.

## A square root of one is a scalar when the generator is nilpotent

[square_root_scalar](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/FrobeniusConstant.lean) proves, for a monic packet (p, F, R, S) of prime modulus with F ≥ 2 whose generator Y = `basis p F one` satisfies Y^(p^m) = 0, and for a reduced vector x with x·x = 1 and p^m = 2j + 1: x equals `coeffScalar p F R S (entry x zero)`, the scalar given by its constant coordinate. `frobenius_power_scalar` is the general fact behind it: x^(p^m) is that scalar for every reduced x, because x is the evaluation at Y of its own coordinates (`monic_eval_self`), the power p^m moves inside the evaluation (`frobenius_eval`), and the evaluation at the zero vector is the constant row (`tower_eval_origin`). An element with square one is fixed by an odd power, which gives the conclusion. This supplies the first of the three steps listed in the entry "A square root of one near a scalar", in a form that needs no decomposition into a scalar and a nilpotent part and no inverse of two: applied to the coefficient at p² of `prime_leading_square` in the reduction of a weighted packet, it makes that coefficient the scalar read from its constant coordinate, a term that does not depend on a case distinction. Not written: that the generator of the reduced weighted packet is nilpotent (from X^D = p·u and the reduction homomorphism), the parity of p^m for an odd p in the form `succ (j + j)`, and the two other steps of that entry. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Evaluate form and scalar tests on matrix keys

[Gram congruence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeRectGram.lean) and [extension congruence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeRectExtension.lean) allow the form and the scalar tests to use the canonical matrix reader. Both the action and the candidate may be replaced by integral representatives of their residues.

## Check invertibility and the three stabilizer equations over the level

[The inverse program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeInverseSearch.lean) tests the entire packed key range. Every integral inverse modulo the level supplies a candidate in this range. The unit, fixed-column, form and scalar tests now each accept the identity and compose. The form and scalar comparisons allow a change between two integral presentations with the same residues.

## Recognize the two source maps by congruences

[Both directions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeSourceInverse.lean) of an inverse pair of scalar-compatible isometries fixing the columns pass the modular stabilizer equations whenever the two source forms and actions have the prescribed integral residues. This is a sufficient finite stabilizer test. Identification with the reduced adelic image and cardinality estimates are separate questions.

## Use a common nonzero convention for compiled tests

[Bounded retention](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedRetention.lean) gives the nonzero form of bounded reflection used by filters. It also supplies general equality-bit and positive-index lemmas previously local to a prime-window character proof. The latter now uses the existing common lemma to recover equality from a zero complement.

## Compute the stabilizer and catalogue from one frame

[The table readiness proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeStabilizerTable.lean) now takes only integrality of the reference matrices and a positive level. Its program decodes the candidate, tests for a modular inverse, then checks the column, Gram and scalar equations. The source catalogue tests integrality and two equalities of residue keys.

## Divisibility by p descends along a retraction

[divisible_descent](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/DivisibleDescent.lean) proves: for a coefficient map f with `coeffRetraction f g q F x y` and `homNatScale g q J q F y` (two of the parts of `splitCoeffMap`), and a reduced coefficient e of the base packet, `coeffDivisible q J p (f e)` implies `coeffDivisible q F p e`. The same module has the two links between divisibility and the reduction modulo p: `project_divisible_zero` (a multiple of p has zero image under `projectBody`, for p ≥ 2 dividing the modulus) and `divisible_of_project_zero` (a reduced coefficient whose reduction `scalarVector p F one A` is zero equals p times `coordQuotient p F A`). They are the coefficient-level part of the second step listed in the entry "A square root of one near a scalar": moving the vanishing below p² of the reduced multiplication series from an extension that contains the speed back to the base packet. The series-level statement, which applies them to each row through `scalar_action_map` for the forward map and for the reduction, is not written. Compiled alone against stored objects of its imports, after compiling two missing imports here (HalfReduction, ProjectedScalars); axioms propext, Classical.choice, Quot.sound.

## Remove external coset data from the frame comparison

[The marked-row criterion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMarkSelection.lean) takes an integral form and scalar action in every retained row, fixed residue codes for both, and a common computed position. It derives the pairwise label condition with no external filters or closure proofs. Actual row construction must still realize these conditions and give the right count of marks, as well as the geometric and ordering tests.

## Restrict a list by a bounded predicate

[Filter refinement](../../../Derivations/Lean/IPRADerivations/Foundations/BoundedRowFilter.lean) proves both directions of the membership rule for a refined row list, and supplies the test on every retained row. It applies to arbitrary numerical parameters and preserves the old filter value on passing rows.

## Compute a filtered list without circular dependence on the decoder

[The candidate formula](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMarkFilter.lean) uses the chart, the original term and the query. It does not refer to the final filter or the selected matrix decoder. [Filtering a list](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMarkProgram.lean) therefore leaves only geometry and ordering for the six tests in a common parameter. In an ambient query the compiled test must specialize to the correct row formula. Showing that the ordinary pair tables provide such parameters and retain the required terms is still open.

## The base packet: vanishing below p² and the square of the leading coefficient

[base_leading_square](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ReducedRowDescent.lean) is stated for a base packet (q, D, R, S), q = p^k, an extension (q, J, r, s), a coefficient homomorphism f with `coeffRetraction f g q D x y` and `homNatScale g q J q D y` (the parts of `splitCoeffMap`), a parameter a of the base packet, and over the extension an element α fixed by the unit with square −δ and a series G realizing the speed α on the translated coordinate of f(a). For a prime p > 2 with `par p ≐ one`, `noRoot p δ` and k > 2p² + 2p it proves that the multiplication series of p of the base packet reduced modulo p, `scalarAction p D U zero d A p` with U = `residueRelation q p D R` and A the reduction of a, vanishes below p², and that its coefficient b at p² satisfies unit·(b·b) = unit. The speed is used only in the extension, by `speed_leading_square`; `reduced_vanish_descent` brings the vanishing back row by row (`reduced_row_descent`: the row over the extension is a multiple of p by `divisible_of_project_zero`, the row over the base is one by `divisible_descent`, and its reduction is zero by `project_divisible_zero`), and `prime_leading_square` is then applied in the base packet. This is the second step listed in the entry "A square root of one near a scalar". With `square_root_scalar` the coefficient b is a scalar once the generator of the reduced base packet is nilpotent and p^m is written as an odd number; those two facts, the nonvanishing of the scalar modulo p, and the packaging as `projectedCurveAction` are not written. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Inject coset candidates into the relative residues

[Every bounded key](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeRectEnumeration.lean) is recovered by decoding and packing. [Left multiplication by the lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeRelativeInjection.lean) recovers the original key from the relative residue. Thus two different positions in the candidate range cannot give the same stabilizer residue. The label-count comparison with the filtered stabilizer size remains to be made.

## Counting by injection between filtered lists

[FilteredImageBound](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredImageBound.lean) proves a general iPRA comparison of two finite counts. Only retained rows need bounded, distinct images passing the second test. Ranking those images gives an injection into the target count, including when the source is empty.

## Computed upper bound for the frame mark

[The relative program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetImage.lean) maps each retained matrix key into the member list. [Injection into that list](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetCount.lean) bounds the position of a basis lift strictly by its length. [The resulting mark bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeMarkBound.lean) uses only the fixed form and action codes, columns and dimensions. A separate estimate of the modular stabilizer count is still needed.

## Use the stabilizer count in both ordinary frame lists

[The frame-list reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) takes a form code and an action code at each pair together with the representative choices. [The first term](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairFrameMarks.lean) witnesses that the list is nonempty. [The mark range](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameChartMarkCount.lean) and [collision agreement](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameMarkedSelection.lean) follow from the same local geometry and marks. The two masks still require actual charts, term membership, separation of different marks, geometry, order comparisons and a uniform bound on the computed stabilizer count.

## A single two-input program for filtering marked lists

[Specialize the chart and representative](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameChartProgram.lean) under an arbitrary row binder. For an indexed source form, [the bounded test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameProgramMarks.lean) ignores the packed ambient variables. [The list program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameListProgram.lean) therefore works with any list length. It reads the target mark from the list parameter and needs only the computed width equality to derive the mark condition on retained rows. Membership of particular terms is separate.

## Generate the marked pair table from individual terms

[FrameProgram.marked_of_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairListProgram.lean) derives the marked-row premise for either mask. [The label calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameListValue.lean) can run before [the label is attached](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameListParameter.lean). [The term construction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairTermLabels.lean) uses the first term's reference index for the projection. For either term, membership follows from agreement with that index and the base and source-type tests. The latter still require actual term data.

## Common matrix reductions determine both pair marks

[Coset positions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCosetCongruence.lean) agree by comparing retained prefixes in both directions using the identity as relative change of basis. [The list program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameLabelCongruence.lean) therefore computes equal labels at a shared reference from congruent lifts. [The pair checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairCommonReduction.lean) follow from the reference checks, the count bound and compatibility. Compatibility requires the same reference, a common matrix reduction and successful base and source-type tests. These data still have to be supplied for the retained pairs.

## Recover the common row class from a positive pairing

[Disjoint row and column supports](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDisjointProduct.lean) imply a zero product entry in iPRA. [Block diagonality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowClassSupport.lean) preserves the row support of any rectangular matrix. [The Hilbert–Schmidt pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowClassPairing.lean) therefore vanishes on distinct classes for any source metric. This gives a criterion for common reference classes in the pair scan without constructing a separating projection.

## The action of an inert prime on a weighted packet from the action of the speed

[weighted_curve_action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/WeightedLeadingScalar.lean) is stated for a prime p > 2 with `rem p two ≐ one`, a discriminant term δ with `noRoot p δ`, the weighted packet (q, D, R, S), q = p^k, R = `weightedRoot q p u`, D ≥ 2, an extension (q, J, r, s) with a coefficient homomorphism f, `coeffRetraction f g q D x y` and `homNatScale g q J q D y` (the parts of `splitCoeffMap`), an element α of the extension fixed by the unit with α·α = −δ, and a series G with `jetRescale α Y ≐ evalJet Y G` on the translated coordinate Y of f(a), at a length d with 2p² + 2p ≤ d < k. It proves `neg (rem c p ≐ zero)` and `projectedCurveAction p k D (inertDegree p) D R S zero zero d a (coeffScalar q D R S p) c (scalarAction q D R S d a p)`, where c is the term `entry (entry (scalarAction p D zero zero (p*p) A p) (p*p)) zero` and A is the reduction of a. The term c contains p, D and A only: not k, d, u or S. For D = `inertDegree p` this is the hypothesis `scalarCurveAction` of `inert_input_of_action` and `inert_action_tests` with b = c, so the fourth of the six inert inputs listed in `rh_curve_c.tex` (the scalar b with its residue test) follows from the fifth (the action of √−δ). Two conditions remain with the caller. First, those theorems take the unit of the packet as u = −1/b; since c does not contain u, this is a choice of u after c whenever the reduction A does not depend on u, for example when a is a scalar. Second, the length must satisfy d ≥ 2p² + 2p, because the square of the series is read up to order 2p²; the range p² ≤ d < 2p² + 2p is not covered.

The steps: `weighted_generator_nilpotent` ([WeightedNilpotence](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/WeightedNilpotence.lean)) gives X^m = 0, m ≥ D, in the reduction of the weighted packet, whose relation is zero by `projection_hom` and `weighted_root_low`; `odd_power_succ` ([OddPower](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/OddPower.lean)) writes p^m as `succ (j + j)`, and `par_of_rem_two` passes from the remainder modulo two to the parity bit; `prime_leading_scalar` combines `prime_leading_square`, `square_root_scalar`, `coeff_scalar_mul` and the constant coordinate of a scalar (`scalar_constant_entry`) into: the coefficient at p² is c·1 and `rem (c*c) p ≐ one`; `reduced_vanish_descent_hom` is the descent of the previous entry for arbitrary reductions modulo p of the two packets, here relation zero on the base and `residueRelation` on the extension; `scalar_vanish_prefix` passes the vanishing to the shorter series of length 2p² + 2p that `prime_leading_square` reads. Each module compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound. Still inputs of the inert case: the action of √−δ on a curve with complex multiplication by the actual field, and the theta data.

## Pair compatibility by checks on single terms

[Positive pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairingNonzero.lean) excludes zero padding. [The term table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairTermCompatibility.lean) asks for a row class and a lift at the output residue for each nonzero matrix. The support condition identifies the two references. [The pair scan](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairScanSupport.lean) therefore derives a common reduction and both source tests in either mask. The derivation requires block diagonality of the metric and a consistent residue for each output and reference.

## Use generated term tables at the ordinary query

[The term table criterion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairTermLists.lean) separates the individual nonzero terms from the reference projection and the chart and list checks. [The reduction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairTermSelection.lean) uses the zero program for both separators because every retained pair already has equal marks. [The ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) now computes both lists from term tables. The application still needs the tables, compatible row support and output residues, projection bounds, list geometry, orders and the numerical count estimate.

## Compute the least positive label range in iPRA

[LabelRange](../../../Derivations/Lean/IPRADerivations/Foundations/LabelRange.lean) computes the successor of the finite maximum, proves positivity and strict containment, and compares it with every positive bound on the entries. This applies to retained rows even when a filter selects no pairs.

## Remove the free label bound from the ordinary query

[The ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameLists.lean) takes the maximum of the two least positive label ranges. Both cost tests use this number and neither list asks for a bound on the chart count. [The comparison theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairChartRange.lean) recovers the uniform chart estimate as a sufficient condition for bounding either range. Support, projection, geometry, order, moments and costs are still conditional.

## Separate the mixed and diagonal matrix costs

[The two row verifications](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentRows.lean) check one rate per term on the active mask. Both ordinary query theorems drop the unused cross estimates and the rank-zero vanishing premise. The mixed rows still need agreement with the chosen level product and the correct rank-dependent rate. [Smaller positive multiplicities](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentSizeOrder.lean) preserve either test, so coarser uniform chart estimates can still be used.

## Select one local calculation for each term of a retained pair

[The rate theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentCases.lean) uses the discriminant comparison separately for each term. At and below the threshold both masks follow from the two quadratures for any pair rank. Above it use the projected main term and error with place bounds. Only the mixed estimate above the threshold needs nonzero rank. The arithmetic assumptions can be shifted to the context of a table row.

## Derive the two size tables under their actual row binders

[The table verification](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentTableCosts.lean) allows separate samples, place tables and decompositions for the left and right terms at every retained row. It derives the positive cut indices from the clearing equations and transports the rate tests through the row equalities for the order, number of places, level and auxiliary prime.

## Route the ordinary orbit check through the local matrix calculations

[The new orbit theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) uses the same multiplicity, auxiliary prime and geometry for both masks. The supply guard and dimension comparison provide the arithmetic for both tables. The remaining numerical counts bound multiplicity times coordinates by the identity amount and control the coordinate count. The two local calculations and actual geometric data are still required.

## The scalar of the inert criterion is defined before its packet

[inert_weighted_action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertWeightedAction.lean) removes the first of the two conditions left with the caller in the entry "The action of an inert prime on a weighted packet from the action of the speed". The scalar is the term `inertLeadingScalar p D a`, the constant coordinate of the coefficient at p² of the multiplication series of p over the packet (p, D, zero, zero) at the reduction of a. It is a term in p, D and a, so the weighted packet with unit −1/b, b = `inertLeadingScalar p (inertDegree p) a`, is defined from it without circularity: the relation of the reduced packet is zero for every unit. For that packet, an extension with `splitCoeffMap`, a normalized α with α·α = −δ, `noRoot p δ`, p > 2 odd, and the action of α on the translated coordinate at a length d ≥ 2p² + 2p and precision p^(d+d), the theorem proves `neg (rem b p ≐ zero)` and `scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b (scalarAction q D R S d a p)`. These are the hypothesis `hb` and the last conjunct of `data` of `inert_scalar_equation`, `inert_input_of_action` and `inert_action_tests`; there is no hypothesis on b.

The second condition, the length, is moved to the hypothesis. `scalar_action_rows` and `scalar_vanish_length` prove that the rows up to an index of a multiplication series, and its vanishing below that index, do not depend on the length of the series. `weighted_action_of_vanish` and `inert_action_at_length` then prove the same conclusion at every length d ≥ 1 and precision p^(d+d) from one fact about the reduced algebra: the series `scalarAction p D zero zero e A p` vanishes below p² at one length e ≥ 2p² + 2p. `weighted_reduced_vanish` proves that fact from the action of α at the length e, at any precision above e and in any weighted packet, for a parameter with the same reduction A. The blueprint list `rh:curve-open` in `sections/rh_curve_c.tex` is updated for this and for the three inert inputs made uniform earlier (extension, speed, generator); the PDF is not rebuilt and the pin is not moved, so the new links resolve only after the next rebuild. The module compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound. Not written: the instance of the criteria in GRH/Completion at these data (their modules are outside the stored objects of this session), and the congruence `primeSquareResidue` of `inert_polynomial_tests`.

## Reduce the open-cell input to a bound on one matrix

[The common estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentHalfPower.lean) uses half of the even order and allows a factor of four for adding an error. [The place calculations and minor quadratures](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentOpen.lean) imply the two branches of the new norm test. The ordinary query no longer requires sample programs or place tables as parameters. The bounds on the actual matrices remain to be proved.

## The inert criterion from one statement on the reduced curve

[inert_action_inputs](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertActionInputs.lean) joins `inert_action_at_length` and `translated_inert_seeds`. Hypotheses: p prime, `rem p two ≐ one`, `noRoot p δ`, d ≥ 1, e ≥ 2p² + 2p, and the vanishing below p² of `scalarAction p D zero zero e A p` at the length e, for D = `inertDegree p` and A the reduction of the parameter a. Conclusion, for b = `inertLeadingScalar p D a`, the weighted packet with unit −1/b at precision p^(d+d), its translated extension, the speed `translatedSpeed` and the generator of `quadratic_seeds`: `neg (rem b p ≐ zero)`; `splitCoeffMap`, `coeffLinear`, `inverseNormResidue`, `primitiveResidue`; the normalization and the square of the speed; `le one l`, `le one m`, `neg (dvd p c)`, `rem (c * mixedNorm δ l m) p ≐ one`; and `scalarCurveAction` for multiplication by p with the scalar b. These are `hb`, `hc`, `hl`, `hm`, `hα`, `sqα`, `inv` and all conjuncts of `data` except the action of the speed in `inert_action_tests`; with `noRoot_not_dvd` for `hδ`, the hypotheses of that criterion that remain are the action of the speed on the translated coordinate (`sym`) and the theta data (`hP`, `norm`, `he`, `balance`, `test`). So the inert case now has three inputs: the vanishing on the reduced curve, which `weighted_reduced_vanish` derives from the action of the speed at one long length in the split extension of any weighted packet; the action of the speed at each length; and the theta data. The blueprint list `rh:curve-open` names the theorem. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Check each term once for both ordinary masks

[The orbit theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) uses one cut program per term, evaluated at the term index and the output with its matrix parameter. Positivity of a retained pairing ensures that both terms qualified for the norm estimate. [The table comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentMasks.lean) requires equal rank, term, minor and index on the individual and paired cuts. It permits different auxiliary bases.

## Generate the shared numerical fields of both pair rows

[The ordinary orbit theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now fills both cut gauges from the source term programs. The order, number of places, level and auxiliary prime travel in the shared payload with the extra row data. The two row matching hypotheses disappear. The open-cell rank condition on mixed rows, the actual pair gains, term estimates and geometric inputs are still required.

## Supply the rank condition with the normalized trace entry

[TracePair.mixed_entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMixedEntry.lean) now also proves the two rank-zero inequalities from the same lift, using vanishing of the two normalized terms. [The generated rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMomentRankTable.lean) transport those inequalities to the open-cell test. The orbit theorem uses one ranked mixed table. Its concrete lifts and the diagonal table are still needed.

## The action of the speed comes from the quadratic packet

[speed_action_map](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/QuadraticActionTransport.lean) proves that an identity `jetRescale α Y ≐ evalJet Y g` on the translated coordinate Y of a parameter a passes through a coefficient homomorphism φ: the same identity holds over the target packet for φ(α), the translated coordinate of φ(a) and the series `jetMap φ g` (by `jet_map_rescale`, `jet_map_eval`, `jet_map_translated_y`). `quadratic_inclusion` shows that the quadratic packet (q, 2, `weightedRoot q (pred q) δ`, S₀), in which the generator w has w² = −δ, maps by evaluation into every monic packet (q, J, r, s) with an element α fixed by the unit and α·α = −δ, and that w goes to α (`monic_eval_weighted_hom`, `monic_eval_basis`). `quadratic_action_transport` and `quadratic_action_at` combine them: an action of w on the translated coordinate over the quadratic packet at a parameter a₀ gives the action of α over (q, J, r, s) at the image of a₀, and at any parameter provably equal to that image; `scalar_parameter_image` shows that a scalar of any packet is such an image. Consequence for the inert case: the hypothesis `sym` of `inert_action_tests` (the action of the speed in the translated extension of the weighted packet with unit −1/b) is the image of the action of w = √−δ over (ℤ/q)[w]/(w² + δ), a packet without the uniformizer and without b, whenever the parameter comes from that packet. The same holds for the action in the auxiliary weighted packet from which `weighted_reduced_vanish` derives the vanishing on the reduced curve. The statement that joins this with `inert_action_inputs` for a scalar parameter is not written. Compiled alone against stored objects of its imports, after compiling six existing modules beneath `TranslatedMap` and `JetMapRescale` here; axioms propext, Classical.choice, Quot.sound.

## Read the integral and normalized trace data from the same program

[TraceProgram.read_raw](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceProgram.lean) identifies the row returned by a filtered pair lookup with the normalized trace comparison. The rank and index are read from individual terms before forming the clearing product. The trace test keeps the integral minor. The output uses the normalized minor. [Positive dimensions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCalibration.lean) follow from shared moment data under the row binder, including for filters that retain no rows. The geometric hypotheses of the two comparisons remain to be supplied.

## The inert criterion for a scalar parameter, from the quadratic packet

[inert_scalar_inputs](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertScalarInputs.lean) is the statement announced as not written in the entry "The action of the speed comes from the quadratic packet". Hypotheses: p prime, `rem p two ≐ one`, p > 2, `noRoot p δ`, d ≥ 1, e ≥ 2p² + 2p, a scalar c, and the action of w on the translated coordinate of the curve with parameter c·1 over the quadratic packet (p^k, 2, `weightedRoot (p^k) (pred (p^k)) δ`, S₀), given twice: at k = e+e through the length e, and at k = d+d through the length d (series gE and g). Conclusion, for the parameter a = `coeffScale q D c (basis q D zero)` of the weighted packet, q = p^(d+d), D = `inertDegree p`: the whole conclusion of `inert_action_inputs`, and the action of the speed `translatedSpeed` on the translated coordinate of the image of a over the translated extension, with the series `jetMap packedEvalBody (succ d) ξ g`. With `noRoot_not_dvd` these are all hypotheses of `inert_action_tests` except the theta data (`hP`, `norm`, `he`, `balance`, `test`). The proof transports the first action to the translated extension of the weighted packet with unit −1 at precision p^(e+e) (built by `translated_inert_data` for b = 1), applies `weighted_reduced_vanish`, and moves the vanishing to the parameter a by `scalar_reduction`: the reduction modulo p of the vector c·X⁰ is the same term at every modulus. It then applies `inert_action_inputs` and transports the second action. For a scalar parameter the inert case is thereby reduced to two inputs: the action of √−δ on the curve over the unramified quadratic ring, at each precision, and the theta data. The blueprint list `rh:curve-open` says so. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## The scalars of the theta data from its constant

[inert_theta_scalars](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertThetaScalars.lean) concerns three of the five theta hypotheses of `inert_action_tests`: `norm` (the image H of the coefficient h is normalized), `he` (−e = 2w) and `balance` (p·w + α²·H = δ·H). With α·α = −δ the balance is p·w = 2δ·H, so w and H are determined by the constant e of the theta test. For a scalar constant e = e₀·1 the theorem takes w = w₀·1 with w₀ = `pred q * (i2 * e₀)` and h = (iδ·p·i2·w₀)·1 in the base packet, where i2 and iδ are `primePowerInverse p k two` and `primePowerInverse p k δ`, and proves the three conditions in the literal form of the criterion, for any coefficient homomorphism φ into a packet with a normalized α, α·α = −δ, at an odd prime with `noRoot p δ`. The general form `theta_scalar_balance` takes any inverses of 2 and δ modulo q. The proof reduces each side to a scalar multiple of the unit (`map_scalar_value`, `scale_mul`, `scalar_add_vec`, `coeff_scalar_mul`, `coeff_power_two_eq_mul`) and compares the scalars modulo q (`rem_mul_congr`, `rem_add_congr`, `rem_add_mul'`); `scale_of_rem` says that scalars with equal remainders scale alike. For a scalar constant the theta data that remain are `hP` and `test`: the table P with P(0) = 1, the term t, and the test with the constant e₀·1. The blueprint list `rh:curve-open` says so. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## A series commuting with the primitive residue vanishes below the prime

[seed_vanish_below_prime](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SeedVanishing.lean) is stated over a packet of prime modulus q: a series f fixed by the unit whose rows 0 and 1 vanish, a series G without constant term with linear row `coeffScalar (primitiveSeed q)`, and `commuteRows q F R S d f G`, with q ≤ d + 1. It proves that f vanishes below q. The induction over the rows 2 ≤ m < q uses the lowest-row identity `commuting_lowest_row`, which gives g^m·f_m = g·f_m, and [primitive_power_ne](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimitivePower.lean): g^j is not congruent to g for 2 ≤ j < q. It is the engine of `prime_square_vanish` without the rows divisible by q, and it serves actions whose multiplier reduces to zero, as the endomorphism of the ramified case does at the width p − 1. The application to the ramified packet is in progress and is not in this entry. Compiled alone against stored objects of their imports; axioms propext, Classical.choice, Quot.sound.

## The projected action of a multiplier that reduces to zero vanishes below p

[projected_null_speed_vanish](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/NullSpeedVanishing.lean) is stated for a packet (q, D, R, S), q = p^k, a coordinate projection to a packet (p, I, U, T) of width I ≤ D that is a coefficient homomorphism, a multiplier s fixed by the unit, and a series g with `jetRescale s Y ≐ evalJet Y g` on the translated coordinate, for 1 ≤ d < k and p ≤ d + 1. If the projection of s is zero, the projected series `jetMap projectBody (succ d) (pairT p I) g` vanishes below p. The proof applies `seed_vanish_below_prime`: the projected series has no constant term and linear row the projection of s (`projected_width_realization`, from the full-width `projected_realization` by `width_of_full`), and it commutes with the projected multiplication by `primitiveSeed p` (`null_speed_rows`, from `translated_commute` by `shrink_scalar` and `jet_map_eval`). The lemmas `projected_width_commute` and `projected_width_series_fixed` are the forms of `projected_commute` and `projected_series_fixed` at an arbitrary width and target relation. In the ramified criterion the endomorphism −b·X^(p−1) projects to zero at the width p − 1 (the hypothesis `_killed` of `exists_ramified_action`), so this is the first half of the residue test of `scalarCurveAction` there: the vanishing below p. The second half, the coefficient b·1 at p with b nonzero modulo p, is not derived. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Compositions of actions with equal multipliers agree in the projection

[translated_compositions_agree](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ProjectedCompositions.lean) generalizes `translated_commute`: if series f, g, h, e realize multipliers r, s, t, w on the translated coordinate and r·s = t·w in the packet, the rows m ≤ d < k of the compositions `evalJet f g` and `evalJet h e` agree modulo p (both realize the product by `rescale_action_composition`; `eval_descent` concludes). `projected_width_compositions` states it for the projected series at any width I ≤ D, without the unit factor, and `projected_composition_vanish` transfers vanishing below M from one composition to the other. [vanish_of_unit_composition](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/UnitCompositionVanishing.lean) is a general statement on finite series: if A(G) vanishes below M, G has no constant term and its linear row is c·1 with e·c ≡ 1 modulo the modulus, the normalized series A vanishes below M. These are the tools for the coefficient at p of the ramified endomorphism: its square is the multiplication by −p, whose series is compared with the composition of the multiplications by p and by q − 1. That application is not in this entry. Compiled alone against stored objects of their imports; axioms propext, Classical.choice, Quot.sound.

## The coefficient at p of a square root of −p

[ramified_leading_product](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RamifiedLeading.lean) is stated for a packet (q, D, R, S), q = p^k, p an odd prime, a coordinate projection to (p, I, U, zero) with 2 ≤ I ≤ D that is a coefficient homomorphism and whose generator is nilpotent, a multiplier s fixed by the unit with s·s = −p·1 and zero projection, and a series f realizing s on the translated coordinate at a length d with 2p² + 2p ≤ d < k. For the projected series F of f it proves three statements. F vanishes below p (`projected_null_speed_vanish`). The scalar c, the constant coordinate of the coefficient at p² of `scalarAction p I U zero (p*p) A p`, has `rem (c*c) p ≐ one`. And the coefficient β of F at p satisfies β·β^p = `coeffScalar p I U zero (pred q * c)`. The proof compares compositions: F(F) vanishes below p² (`eval_jet_vanish`); F(F) and the composition of the projected multiplications by q − 1 and by p realize the same multiplier −p, so they agree row by row (`projected_width_compositions`, `projected_composition_vanish`); the multiplication by q − 1 has linear row −1, so the projected multiplication by p vanishes below p² (`vanish_of_unit_composition`) and `prime_leading_scalar` gives its coefficient c·1 there; `eval_jet_leading_order` reads the rows p² of both compositions. `ramified_scalar_nonzero` concludes for a scalar coefficient: if β = b·1 then `neg (rem b p ≐ zero)`, because ((q−1)·c)² ≡ 1. For the endomorphism −b·X^(p−1) of the ramified criterion this is the second half of the residue test once the coefficient at p is known to be a scalar; that it is one when the action comes from the quadratic packet w² = −p is not in this entry. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## The ramified action from the quadratic packet

[ramified_quadratic_action](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RamifiedQuadratic.lean) derives the first input of the ramified criterion for a scalar parameter. Hypotheses: p prime, `rem p two ≐ one`, I ≥ 2 with `succ I ≐ p`, 2p² + 2p ≤ d < k, and over the quadratic packet (q, 2, `weightedRoot q (pred q) p`, S₀), q = p^k, a series g₀ realizing the generator w on the translated coordinate of the curve with parameter `coeffScalar c₀`. With b = `entry (entry g₀ p) zero`, j = `primePowerInverse p k b`, D = I + I, R = `weightedRoot q p (pred q * (j*j))`, P = `coeffScale q D (pred q * b) (generatorPower q D R S I)`, a = `coeffScalar q D R S c₀` and f = `jetMap packedEvalBody (succ d) (packedEvalData q D R S P two) g₀`, it proves `neg (rem b p ≐ zero)` and `scalarCurveAction p k D I R S d a P b f`. These are `hb` and the second conjunct of `data` of `ramified_scalar_tests` at k = d + d, with the endomorphism in scalar form; [ramified_product_form](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RamifiedMultiplier.lean) shows that the product form X^I·(−(b·1)) of the criterion is the same element. `ramified_multiplier` supplies, for any j·b ≡ 1 modulo q: P is fixed by the unit, P·P = −p·1, the coordinate projection to (p, I, zero, zero) is a coefficient homomorphism, the projection of P is zero (`project_basis_width`), and the generator of the projected packet is nilpotent. [null_point_image](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationKernel.lean) shows that a homomorphism killing the point of evaluation sends a₀ + a₁·X to a₀·1 (`coeff_map_packed_eval`, `packed_eval_two_origin`), so the projected coefficient at p of the transported action is b·1. The proof first works in the packet with unit −1 (j = b = 1), where `ramified_leading_product` and `ramified_scalar_nonzero` give b nonzero modulo p; then the packet with unit −1/b² is formed and `projected_null_speed_vanish` gives the vanishing below p there. For a scalar parameter the ramified case thereby has the same kind of input as the inert one: the action of √−p on the curve over the quadratic ring. The other ramified inputs (the quadratic correction h = X^(p−1)·A and the comparison `ramifiedCurveRead`, or the theta certificate) are untouched. The blueprint list `rh:curve-open` says so. Compiled alone against stored objects of their imports, after compiling two existing modules beneath `MonicParameter` here; axioms propext, Classical.choice, Quot.sound.

## The inert criterion for a scalar parameter, from an odd rational map

[inert_scalar_inputs_of_model](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertModelInputs.lean) composes `exists_translated_odd_tests` with `inert_scalar_inputs`. Hypotheses: a commutative ring L with `OddIdentities v y V P W r`, V(0) = 0, P(0) = 1; p prime, odd, p > 2, `noRoot p δ`, d ≥ 1, e ≥ 2p² + 2p; and for each of the two table contexts of the quadratic packet (p^k, 2, `weightedRoot (p^k) (pred (p^k)) δ`, S₀), at (k, length) = (d+d, d) and (e+e, e), a ring homomorphism from L to its table ring that sends v to the scalar parameter c·1 and y to the generator w, with `tableScalar δ = 2r + 1` and a term ε with `constantTable ε = 2·φ(P.coeff 1)`. Conclusion: there are g, t, T such that the whole conclusion of `inert_scalar_inputs` holds with the series g, the table T has T(0) = 1, and `curveThetaTest` holds over the quadratic packet at the length d with the constant ε. So the inert case for a scalar parameter is stated in terms of the model that the existing criteria `inert_model_tests`, `inert_realizations` and `inert_bounded_model` use, with the prime a term. Two things are not written: the passage of the theta test from the quadratic packet to the translated extension, where the criterion states it, and the model itself for a term prime, for which the library has homomorphisms only at a numeral prime with a numeral bound on the precision. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## The theta test over the extension from the same model

[inert_tests_of_model](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertModelTests.lean) completes the entry "The inert criterion for a scalar parameter, from an odd rational map": the passage of the theta test to the translated extension is now written. With the hypotheses of `inert_scalar_inputs_of_model`, it returns g, t, T such that: the conclusion of `inert_action_inputs` holds for a = `coeffScale q D c (basis q D zero)`; `jetRescale α Y ≐ evalJet Y g` on the translated coordinate of the image of a over the translated extension (q, J, r, s); `entry T zero ≐ coeffUnit q J r s`; and `curveThetaTest ctx (inst2 packedEvalBody a x) (coeffZero q J) α δ t T (constantTable ctx (inst2 packedEvalBody εD ξ))` for the table context ctx of the extension at the length d. The proof composes the realization φD of the model over the quadratic packet with `initialMap cD ctx packedEvalBody ξ`, the ring homomorphism of table rings given by the initial coefficient and the evaluation at the speed (`quadratic_inclusion`); the composite sends v to the constant table of the image of a (`scalar_parameter_image`), y to the constant table of the speed, and respects `tableScalar` and the shift 2·P.coeff 1; `exists_translated_odd_tests` is then applied over the extension. With `noRoot_not_dvd` for `hδ`, the hypotheses of `inert_action_tests` that are not returned are `norm`, `he` and `balance`, which `inert_theta_scalars` proves for w and h defined from a scalar constant. So for a scalar parameter and a scalar theta constant, the inert criterion is reduced to one object: an odd rational map `OddIdentities v y V P W r` over a commutative ring with ring homomorphisms to the table rings of the quadratic packets (p^k, 2, w² = −δ) at two precisions. That object, for a prime given by a term, is not constructed. The application of `inert_action_tests` itself is not written here (its module is outside the stored objects of this session). Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Compute the trace comparison from the two actions

[The moving program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceProgramAction.lean) uses a single coordinate inclusion and the inverse image of that inclusion under each isometry. The positive trace form supplies both metrics, and the border identity transports each action to the target metric. [Compatibility](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceComparison.lean) follows by factoring the difference of the two test matrices through the difference of the actions. The integral lifts and the size calculations are separate obligations.

## An instance with no hypothesis on the curve

[lemniscatic_inert_tests](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/LemniscaticInert.lean) applies `inert_tests_of_model` to the curve y² = x³ + x (parameter a = 0) and δ = 1. Its hypotheses are: p prime, `rem p two ≐ one`, `lt two p`, `noRoot p one`, d ≥ 1. There is no hypothesis on the curve, on an action or on a model. It returns g, t, T such that, at precision p^(d+d): the scalar b = `inertLeadingScalar p D a` is nonzero modulo p; `splitCoeffMap`, `coeffLinear`, `inverseNormResidue`, `primitiveResidue` hold for the translated extension of the weighted packet with unit −1/b; the speed is fixed by the unit and has square −1; the conditions on l, m and the inverse norm hold; `scalarCurveAction` holds for multiplication by p; g realizes the speed on the translated coordinate over the extension; T(0) = 1; and `curveThetaTest` holds over the extension. The model is the automorphism (x, y) ↦ (−x, iy): `gaussian_odd_identities` proves `OddIdentities 0 y (−X) 1 (C y) 0` over any commutative ring with y·y = −1, and `quadratic_generator_square` shows that the generator of the quadratic packet w² = −δ squares to −`tableScalar δ` in its table ring. The ring of the model is the product of the two table rings, with the projections as realizations. So the chain from `projected_prime_square_of_speed` to `inert_tests_of_model` is exercised on an actual curve with complex multiplication, with the prime a term: its hypotheses are not vacuous. The discriminant is 1 and the curve is not the one of the intended family; the three scalar conditions of the theta data and the application of `inert_action_tests` are not included. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Derive the two ordinary trace tables from frame and lift data

[The filtered comparisons](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceProgramTables.lean) give the ranked mixed table and the diagonal table under the actual retained-row bounds. In the mixed case the difference of two isometries supplies the correction. In the diagonal case using the same action twice proves equality directly. [The ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) takes the geometric comparisons in place of both output tables. The source of the integral cuts, transitions, and local size estimates still needs a construction.

## Derive the two diagonal minor bounds from integral factors

[The full-width argument](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMinorFactors.lean) uses the positive normalized term and the repeated action to recover the full number of test rows. An integral left factor therefore contributes its whole determinant to the selected minor. [The diagonal comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSameChecks.lean) now accepts factorizations on the two sets of entries. Constructing these factors with determinant at least the required power of the prime remains open.

## All hypotheses of the inert criterion for y² = x³ + x

[lemniscatic_inert_hypotheses](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/LemniscaticTheta.lean) extends the entry "An instance with no hypothesis on the curve" by the three scalar conditions of the theta data. The constant of the theta test of the automorphism is the image of zero (the denominator of the map is 1), which equals the scalar 0·1 over the extension; `inert_theta_scalars` with e₀ = 0 gives `norm`, `he` and `balance` for w = (pred q·(i2·0))·1 and the base coefficient h = (i1·p·i2·w₀)·1. The theorem returns g, t, T with: the conclusion of `inert_action_inputs`, the action of the speed, T(0) = 1, the three scalar conditions, and `curveThetaTest` with the constant `constantTable ctx (coeffScalar q J r s zero)`. With `noRoot_not_dvd` for `hδ`, these are all hypotheses of `inert_action_tests` for a = 0, δ = 1, at every odd prime p with x² + 1 rootless modulo p and every d ≥ 1; the hypotheses of the theorem are only p prime, `rem p two ≐ one`, `lt two p`, `noRoot p one` and `le one d`. The application of `inert_action_tests`, which would give the packet, the dilation, the integral twist and the logarithm result for this curve, is one step in a session that has that module compiled; it is not written here. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Compute the diagonal power from rectangular row congruences

[The row calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRowCongruence.lean) extracts a triangular factor when the final f rows are integral combinations of the other rows modulo q. The determinant magnitude is exactly q^f for any modulus q. [The index proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceEntryIndex.lean) also accepts a factor with a direct bound. The two sides can use different methods. The exponent in the ordinary trace table is obtained by reading the common place count. The actual row congruence or factor still has to be constructed on each side.

## Construct a scaled cut from one set of integral lift matrices

[TraceLift.price](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLiftData.lean) computes the integral entries, then bounds the minor rescaling by a power of the trace discriminant. [TraceLift.lifted](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLiftChecks.lean) uses the same norm identity, scaled on both sides, to prove the test bound on the integral cut and the two lift equations. The projection, rank and volume checks are on the original columns. The row programs still need to read these matrices and apply the construction to both sides.

## Evaluate the integral lift construction at a selected pair

[The substitution proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLiftRead.lean) follows the level basis, both splittings and the projected columns. [The diagram](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagram.lean) uses the two motions on mixed rows and repeats the first on diagonal rows. [The lookup identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramRows.lean) identifies the integral source under the row binder with the one built from the normalized output keys. These identities concern syntax. The matrix equations must still be verified inside the calculus.

## Verify the diagonal index before the kernel splittings

The index and factor checks now take a rectangular matrix directly. [Column transport](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceEntryProduct.lean) preserves the same left factor and its determinant. [TraceLift.index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLiftIndex.lean) applies this successively to the stacked lifts, the level basis and the coordinates of the exceptional directions. Either form of the original test equation now suffices to bound the computed minor.

## Supply the two ordinary comparisons from the original integral matrices

[The paired construction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramLifts.lean) derives both lifted cuts and their normalized estimates. The mixed comparison computes the constraint and image matrices by concatenating the original blocks. The diagonal comparison carries the two original indices through the changes of coordinates. [The table proofs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramTables.lean) apply these facts at each retained pair of [the ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean). The original matrices must still satisfy the field, projection, volume, transition and comparison equations, and the term estimates and global orbit inputs remain.

## Calculate both changes of frame from the two individual lifts

[FrameLift.change](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameMoves.lean) uses the common reduction to compute the quotient of I − X⁻¹Y by the level, including its sign. The hypotheses follow from the existing matrix lift predicate. [FramePair.valid](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFramePair.lean) applies the calculation twice to the same projection and embedding. Frame spans and index bounds still need geometric proofs.

## Build the ordinary frame moves from the two reductions

[The lift diagram](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramLifts.lean) now takes individual lifts with one common reduction, one projection, and the two residual span checks. Both changes of frame, their integral quotients and their action on the projected maps are computed inside the derivation. The mixed determinant comparison uses the very same reverse change. Existence of the lifts, the remaining span identities and the two index estimates are open.

## The inert criterion for the curve of discriminant −7 with a scalar parameter

[septic_scalar_inert_hypotheses](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticScalarInert.lean) applies `inert_tests_of_model` and `inert_theta_scalars` to the curve y² + a·x·y = x³ + x with a⁴ = 63, the model of discriminant −7 of the examples at three and seven. Hypotheses, all on numbers: p prime, `rem p two ≐ one`, `lt two p`, `neg (rem (num 3) p ≐ zero)`, `noRoot p (num 7)`, d ≥ 1, and a term c with `rem (c*c*(c*c)) q ≐ rem (num 63) q` for q = p^(d+d) and for q = p^(e+e), e = p·p+p·p+p+p. Conclusion, for a = c·1 and δ = 7, at precision p^(d+d): there are g, t, T such that b = `inertLeadingScalar p D a` is nonzero modulo p; `splitCoeffMap`, `coeffLinear`, `inverseNormResidue`, `primitiveResidue` hold for the translated extension of the weighted packet with unit −1/b; the speed is fixed by the unit and has square −7; the conditions on l, m and the inverse norm hold; `scalarCurveAction` holds for multiplication by p; g realizes the speed on the translated coordinate; T(0) = 1; the normalization of the image of h, −e = 2w and the balance hold for e₀ = 4·(1/3)·c²; and `curveThetaTest` holds with the constant e₀·1. These are the hypotheses of `inert_action_tests`. The model: `septic_of_fourth_root` gives the tangent coordinate of the endomorphism √−7 (numerator `septicA`, denominator `septicP`, degree 7) over any ring with v⁴ = 63 and 3 invertible, with k = v²/3; `TangentCoordinate.with_speed` and `OddCoordinate.toOddMap` turn it into `OddIdentities` once a square root of −7 is given, 2 is invertible and the speed is invertible. `septic_table_facts` proves these in the table ring of the quadratic packet (p^k, 2, w² = −7): tableScalar(c)⁴ = 63, 3·(1/3) = 1, w² = −7, the inverses of 2 and of w, 7 = 2·3+1, and the code of 4k. The ring of the model is the product of the table rings at the two precisions. Not proved: the existence of c. By a hand calculation (not formalized) it exists for an inert prime exactly when p ≡ 3 modulo 4, the classes 3, 19, 27 modulo 28; the complementary classes 5, 13, 17 are those of `septic_internal_tests_at`, where the speed lies inside the packet. Not written: the application of `inert_action_tests`. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Derive the restricted span identity on both computed cuts

[FrameInput.span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameInput.lean) reads the inclusion coordinates and ambient coordinates separately. The cut kills both the action difference and the test rows, so two corrections to the ambient identity disappear. [The matrix calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameKernel.lean) concatenates the resulting coordinates and restores the projection term. Both ordinary comparisons now take these equations on the original matrices. The frame columns, their integral values, ambient equations and volume estimates still need to be constructed.

## Use the saturation indices of the supplied frames directly

[FramePair.frames](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFramePair.lean) computes the two costs from the actual columns. Each volume estimate must now cover its exact index. This removes the two free bounds and their comparison proofs, and matches the index used by the geometric frame estimate.

## Recover the trace lift volume from the isotropic columns

[FrameModel.estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameModel.lean) applies the geometric discriminant estimate to the actual saturation index and the coordinate index. [FrameModel.volume](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameVolume.lean) derives the inverse equation, positivity of the selected index and the discriminant inequality for the lift. This requires the original metric and chart equations, isotropic column coordinates and identification of the selected image, index and minor. The rank estimate for the first block remains separate.

## Supply both ordinary lift volumes from geometric data

[The bordered calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameGeometry.lean) derives nonsingularity from positivity and reads integral frame columns from the span data. [Both lifts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramLifts.lean) now use the resulting chart volume estimates in the mixed and diagonal comparisons. The metric, motion, chart and column equations still require actual witnesses. The size and scale estimates and the rank bound remain inputs.

## Obtain the action and the magnitude of a term from the same chart

[The order calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceChartSizes.lean) reuses the metric equation, the nonzero determinant and both integrality facts of the volume model. It supplies the isometry and block action, the positive minor and the normalized size identity. [The selection proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceChartRead.lean) transports those conclusions to the program. The input still includes field and real basis data, linearity and identification of the selected action and term, and the scale bound.

## Read both ordinary actions from their volume charts

[The lift proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramLifts.lean) shares a real basis and inverse trace bound between its two sides. [The geometric checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameGeometry.lean) compute the actions and the normalized term bounds using the same charts and integral evaluations as the volume estimates. Both masks in the ordinary orbit theorem use a dimension in field blocks. Actual chart witnesses, the scale and rank bounds, the comparison identities, the moment estimates and global counts remain open.

## Unimodular coefficient pairings for products of orders

The ordinary conductor uses a product of bases. A single generator with consecutive powers in that order is unnecessary for the determinant calculation. [The tensor basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorBasis.lean) computes each multiplication matrix from the two factors. [The pairing formula](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorPair.lean) factors the coefficient at each mixed index. At the last index it gives absolute determinant one whenever both factors have that property, including products of power bases. This does not assert that the tensor algebra is a field.

## The curve of discriminant −7 at every inert prime p ≡ 3 mod 4

[septic_inert_three_mod_four](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticInertThreeModFour.lean) removes the root hypothesis of `septic_scalar_inert_hypotheses`. Hypotheses: p prime, `rem p two ≐ one`, `lt two p`, `par (half p) ≐ one` (that is (p−1)/2 odd, p ≡ 3 mod 4), `neg (rem (num 3) p ≐ zero)`, `noRoot p (num 7)`, d ≥ 1. Conclusion: for the explicit number c below, every hypothesis of `inert_action_tests` for a = c·1 and δ = 7 at precision p^(d+d), as listed in the entry "The inert criterion for the curve of discriminant −7 with a scalar parameter". No hypothesis concerns the curve, an action, a model or a root. The number: K = (d+d)+(e+e), e = p·p+p·p+p+p, H = half p · p^(pred K), c = 63^((half H + 1)·(half H + 1)). [septic_fourth_root](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticFourthRoot.lean) proves `rem (c*c*(c*c)) (pw p K) ≐ rem (num 63) (pw p K)` for every K ≥ 1, and `septic_root_at_precisions` lowers it to p^(d+d) and p^(e+e). The steps: `sixty_three_half_power`, 63^(half p) ≡ 1 modulo p: `pow_cases` (Euler's criterion) for 7 gives 7^h ≡ ±1; in the case −1 the number w = 7^(half h + 1), h = half p odd, has w² = 7^h·7 ≡ (p−1)·7, so rem w p is a root of x² + 7 below p, against `noRoot`; hence 7^h ≡ 1, and 9^h = (3^h)² ≡ 1 by `pow_cases` for 3 and `pred_square_rem`. In [OddOrderFourthRoot](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/OddOrderFourthRoot.lean): `teichmuller_lift_one`, from X^m ≡ 1 modulo p to X^(m·p^(K−1)) ≡ 1 modulo p^K (by `teichmuller_congr`); `fourth_root_of_odd_order`, if X^h ≡ 1 modulo P and h = 1 + (g+g) then c = X^((g+1)(g+1)) satisfies c⁴ ≡ X, because 4(g+1)² = h(h+2)+1; `congruence_at_lower_power`, a congruence modulo p^N holds modulo p^M for M ≤ N. No Newton iteration and no inverse is used. Scope: the primes are the inert primes of ℚ(√−7) in the classes 3, 19, 27 modulo 28 other than 3; the classes 5, 13, 17 are those of `septic_internal_tests_at`, which assumes a parameter with a⁴ = 63 inside its packet. Not written: the application of `inert_action_tests` to these hypotheses (its module is outside the objects stored in this session). Each module compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Admit tensor bases in the ordinary trace comparisons

Both the joint discriminant and the divided complementary pairing use only the absolute determinant of the last coefficient form. The mixed and diagonal tables now accept [this condition](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTopUnit.lean) directly. A power basis implies it by `power_top`. A tensor product inherits it by `tensor_top`. The ordinary orbit theorem has been checked with this change. The field, involution and trace bounds on the actual order still need proofs.

## Compute the trace form of a tensor basis

[Regular multiplication by a column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorRegular.lean) can be computed one row at a time from coefficient pairings. On tensor bases this gives the Kronecker product for each column of a tensor matrix. [Taking traces](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorGram.lean) proves the product formula for the actual trace Gram matrix, without field or positivity assumptions. The individual factors and field proof still need to be supplied.

## Build bounded dual frames on tensor orders

[Conjugation of the basis actions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorStar.lean) follows from the regular multiplication formula. [The product order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorOrder.lean) now inherits an integral basis, integral involution, unimodular top pairing and a bounded dual frame given the commutative algebra structure. The prime power case supplies the frame from the trace identity. That identity and the arithmetic of the factors still require proofs for the conductor.

## Select the real columns in both orbit comparisons

[The order calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceBoundedOrder.lean) selects a basis of the fixed subspace from an imaginary unit and proves that the number of selected columns is the requested half dimension. The bounded dual frame implies positive pivots and the diagonal estimate for the inverse. [Both comparisons](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramLifts.lean) now take the order, its field proof and an imaginary unit in place of the separate metric and real column hypotheses. These are sufficient inputs. Their construction for the actual conductor and the geometric, counting and price estimates remain open.

## Carry one imaginary unit along the product of orders

[Faithfulness of the regular action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceImaginaryAction.lean) turns a square of minus the identity and anticommutation with conjugation into the two scalar identities. [The product construction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorImaginary.lean) tensors this action with the identity on each new factor. Only the first factor needs an imaginary unit. The individual orders, initial unit, commutative algebra structure and final field proof remain inputs.

## Compute the signed shifts for the power of two factor

[The multiplication table and conjugation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicTables.lean) encode Xʰ = −1 using quotient parity and the remainder modulo h. [Their actions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicActions.lean) on the first two periods of the power basis follow from the sign change after h steps. These formulas also work when h is not a power of two. The order and field conclusions are separate.

## Verify the algebra of the signed power table

[The shift product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicComposition.lean) adds exponents. It agrees with regular multiplication by the computed signed column even across the sign change. [The table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicAlgebra.lean) is a commutative unital rational algebra in a power basis at every positive dimension h. No field assumption is used. Conjugation and the trace metric need their own proofs.

## Construct the imaginary unit on the binary factor

[Conjugation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicStar.lean) acts on the multiplication operators by reflecting their exponents. Both tables are integral. [The middle power](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicImaginary.lean) squares to minus one and changes sign under conjugation in every positive even dimension. In particular the dimension 2^(e+1) case has an explicit unit for every e. The trace metric and field proof are separate.

## Compute the trace order of the power of two factor

[The trace calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicPairing.lean) gives h on the diagonal and zero off it. [The order theorem](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicOrder.lean) uses the identity frame and scale h. For h = 2^(e+1), `binary_order` supplies both the bounded order and an imaginary unit with no hypotheses on e. This is the first input to the tensor construction. The odd factors, the quadratic order and the proof that the resulting algebra is a field remain separate.

## Derive the algebra structure at every tensor step

[The unit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorUnit.lean) is the tensor of the two given units. [The product laws](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorAlgebra.lean) use the individual regular representations. As a result [the order construction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorImaginary.lean) needs only two bounded orders and an imaginary unit on the first factor. It can start at the binary order, with no algebra hypothesis on the product. Nonvanishing of norms for the final field remains open.

## The condition p ≡ 3 mod 4 in its usual form

[three_mod_four](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ThreeModFour.lean): from `rem p (num 4) ≐ num 3` it derives `rem p two ≐ one`, `lt two p` and `par (half p) ≐ one` (p = 4k+3 = 2(2k+1)+1, and half p = 2k+1 by `odd_of` and `two_mul_cancel`). `septic_inert_mod_four` in [SepticInertThreeModFour](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/SepticInertThreeModFour.lean) is `septic_inert_three_mod_four` with the hypotheses on the prime reduced to: p prime, `rem p (num 4) ≐ num 3`, `neg (rem (num 3) p ≐ zero)`, `noRoot p (num 7)`. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Read a pair of rows after extending the coordinates by zero

[Row lookup](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowLookup.lean) at an in-range index commutes with a matrix product. [The difference matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowDifference.lean) subtracts two such readings after extending the input by zero. This supplies integral matrices for taking differences from the omitted coordinates in the odd prime-power factors. The index maps still have to be constructed.

## Transport the images of the power vectors in reduced coordinates

[Quotient coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowQuotient.lean) subtract one reference row per class. [Descent](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowDescent.lean) gives an integral matrix for every compatible index map. [Its action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowOrbit.lean) transports a projected standard column when its index has a unique preimage. The odd prime-power factors still need the concrete reference rows, cyclic shifts and reflections.

## Share modular cancellation between characters and power tables

[Additive cancellation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/AdditiveCancellation.lean) works for every translation on reduced residues. Reflection in an upper bound respects congruences modulo any positive divisor. Both follow from balanced sums. [Character digit cancellation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Characters/Tables/RetainedCharacterDigitCancellation.lean) now uses the first result without having to bound the translation.

## Construct the shift and conjugation matrices for odd prime powers

For h = s m and s positive the [reference row](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicIndices.lean) for i is h + (i mod s). [Rotation and reflection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicPermutations.lean) respect this partition. Their [preimages](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicPreimages.lean) give [integral matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicTables.lean) sending the projected power j to t+j and to −j modulo h+s. The first h powers are standard columns. Taking m = p−1 and s = pᵉ supplies these tables for every odd prime-power factor. The algebra laws and trace formula for these matrices remain to be proved.

## Identify multiplication on the projected powers

The [column rule](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSymmetricProduct.lean) only requires the chosen basis vector to commute with the others. It identifies [regular multiplication by every power](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicRegular.lean) with its shift. This gives the [power basis, unit, associativity and commutativity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicAlgebra.lean) for h = s m, h and s positive. The proof of the algebra laws uses no irreducibility. Conjugation, trace estimates and the field property still need separate proofs.

## Verify conjugation on the odd cyclotomic factors

The [exponent identities](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicInversion.lean) handle all powers, including multiples of the period. The [conjugation matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicStar.lean) squares to the identity and conjugates multiplication by Xᵗ to multiplication by X⁻ᵗ. This establishes the star algebra laws for h = s m with h and s positive. We still need to identify the trace form to obtain the bounded order.

## Align the prime-power dual frame with the actual power basis

The power table enumerates exponents in increasing order, so the residue modulo s is the inner tensor coordinate. The [dual frame](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicFrame.lean) uses the prime block first and the scalar block second. For p = m+1 at least two and s positive, only the trace identification remains for the bounded order. The [target metric](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicMetric.lean) at i,j is p s times the indicator of equality minus s times the indicator of congruence modulo s. The trace identity and the field property are still open.

## Compute a trace before eliminating redundant coordinates

[Factor the induced row map](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowFactor.lean) as row differences followed on the right by zero extension. In the reverse order, the product subtracts the reference row at every coordinate. [The cyclic trace identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowTrace.lean) therefore gives the trace as the full trace less the reference trace. The formula only needs the reference and range conditions. The two terms still need to be evaluated on the cyclotomic rotations.

## Reduce the trace on the odd power tables to two rotations

The [rotated reference rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicReference.lean) factor through the s residue classes. In the reverse order these factors give rotation modulo s. Thus [the shift trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicReduction.lean) is the trace of the rotation on all h+s coordinates less that of the same rotation modulo s. Evaluating the rotations on differences of exponents remains.

## Prove the bounded trace order for all odd prime-power factors

[A rotation trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicRotationTrace.lean) is determined by the image of any one index. Apply this to the full rotation and to the rotation on residues. For h = m s the [actual trace pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicPairing.lean) at i,j is h+s times the indicator of equality minus s times the indicator of congruence modulo s. This identifies the metric in increasing exponent order. [The bounded order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclotomicOrder.lean) now follows for every p = m+1 at least two and s positive, including s = p^e. No trace or field hypothesis is used. The product field, quadratic order and actual global data remain to be constructed.

## Construct the ordinary five-factor cyclotomic order

[Tensor products of trace orders](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrderTables.lean) give the [ordinary tables](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryCyclotomicOrder.lean) for conductor q = 2^(a+2) · 3^(b+1) · 5 · 7 · 11. For arbitrary a,b the dimension is φ(q), both the dual row count and scale are q/2, and the binary factor gives an imaginary unit. This supplies the cyclotomic part of the proposed order. The quadratic factor and field proof for the enlarged algebra remain open.

## Share the small matrix calculations used by the quadratic block

The [four-entry equality test and three-row Gram formula](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianSmallTables.lean) and [integrality and multiplication tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianSmallProducts.lean) now live with the general linear algebra. The ordinary block and adjugate computations use them. These computations concern the target matrices. The multiplication table for the order still needs to produce that trace pairing.

## Construct the two quadratic generators and check their products

[Two-by-two tables](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTwoByTwo.lean) reduce [matrix products](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTwoByTwoProduct.lean) to four scalar identities. The [integer code tactic](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/Representations/NaturalCodeTactic.lean) proves those identities by normalizing representations. For the [quadratic companion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticTables.lean) with w² − w + c = 0 the involution sends multiplication by w to multiplication by 1 − w, and the product of the two matrices is cI. This includes c = 2310. The regular algebra, trace and dual bound remain.

## Verify the quadratic power basis and star algebra

[Commuting matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCommutingBasis.lean) sending one vector to the standard columns give an associative commutative algebra. A commuting map is determined by its value on that vector. For [two generators](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTwoByTwoAlgebra.lean) consisting of the identity and a companion matrix, the first column of the latter is enough. This gives the [star algebra](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticStar.lean) for the quadratic factor. Integrality, the metric and its inverse bound remain.

## The curve of discriminant −3 at every inert prime p ≡ 3 mod 4

[cubic_inert_mod_four](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CubicInertThreeModFour.lean): hypotheses p prime, `rem p (num 4) ≐ num 3`, `noRoot p (num 3)`, d ≥ 1; conclusion: every hypothesis of `inert_action_tests` for the curve y² + c·x·y = x³ + x with the explicit c = 48^((g+1)²), c⁴ ≡ 48, and δ = 3, at precision p^(d+d), in the same form as for discriminant −7; the constant of the theta test is e₀·1 with e₀ = 2·(1/2)·(1/2)·c². No hypothesis concerns the curve, a model or a root. The pieces: [cubic_tangent](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CubicTangent.lean), over any commutative ring with k² = 3, a² = 4k and 2 invertible: `TangentCoordinate a (−3) (cubicV (C k) X) (cubicP (C k) X) 1` for V = −(3x + 2kx² + x³) = −x(x+k)² and P = 1 + kx, with Jacobian −k(x+k)(x²+1) (`cubic_jacobian`), the pullback identity H·J² = −3·oddCubic (`cubic_cubic`) and coprimality of P and V (`cubic_coprime`, which uses the inverse of 2 because P(−k) = −2); `cubic_of_fourth_root` from v⁴ = 48 and 4j = 1 with k = j·v². [cubic_scalar_inert_hypotheses](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CubicScalarInert.lean): the instance of `inert_tests_of_model` and `inert_theta_scalars` over the quadratic packets w² = −3, given c with c⁴ ≡ 48 at the two precisions (`cubic_table_facts` for the identities in one table ring). [RootlessHalfPower](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RootlessHalfPower.lean), general in δ: `rootless_half_power` (δ^(half p) ≡ 1 for an odd prime with half p odd, p ∤ δ, x² + δ rootless), `square_half_power` ((s·s)^(half p) ≡ 1), `fourth_root_at_prime_power` (X^(half p) ≡ 1 modulo p gives c = X^((g+1)²) with c⁴ ≡ X modulo p^K). `forty_eight_half_power` writes 48 = 3·((2·2)·(2·2)). The curve has invariant j = 0; the primes are the inert primes of ℚ(√−3) that are 3 modulo 4, that is p ≡ 11 modulo 12. Not written: the application of `inert_action_tests`. Each module compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Compute the integral quadratic trace form

[Entrywise integrality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTwoByTwoIntegral.lean) gives [integral multiplication and conjugation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticIntegral.lean). The [trace form](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticTrace.lean) on 1,w has diagonal 2 and 2c and both cross terms equal to 1. At c = 2310 this recovers the block with determinant 9239 from the algebra itself. The dual frame bound and field proof are still needed.

## Bound the inverse quadratic trace metric

The [adjugate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticAdjugate.lean) multiplies the metric to (4c − 1)I and has diagonal bounded by 4c − 1 for c ≥ 1. [Stacking two-column blocks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTwoByTwoGram.lean) realizes it as the [Gram matrix of six rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticFrame.lean) when four squares sum to 2c − 1. The last two rows are (1,−1) and (0,1). This supplies the [quadratic order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticOrder.lean) from explicit arithmetic tests. The ordinary instance still needs the tensor product with the cyclotomic part and a field proof.

## Construct the combined order and bound its actual trace metric

The [ordinary trace order](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceOrder.lean) uses 4619 = 1² + 9² + 21² + 64² in the six-row frame. For every conductor q = 2^(a+2) · 3^(b+1) · 5 · 7 · 11, the product has dimension 2φ(q), an imaginary unit, 3q dual rows and scale 9239q/2. Its trace metric has positive pivots and inverse diagonal bounded by one. The field condition in TraceProgram.orderData still requires a nonzero norm for each nonzero multiplication matrix. The global lattice and quantitative estimates remain open.

## Realize a principal ideal by a regular idempotent

The [orthogonal image projector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalImageProjector.lean) factors through the original matrix, including when its columns are dependent. An operator [commutes with the projector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalImageCommutation.lean) if it and its adjoint commute with that matrix. In a commutative star algebra with positive trace metric this puts the [projector onto the image of multiplication](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularImage.lean) in the regular algebra. To prove the field property it suffices to exclude nontrivial idempotents there.

## Reduce the ordinary field test to connectedness

For a positive trace algebra [the field test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalConnectedField.lean) follows by applying connectedness to the projector onto each principal ideal. Conversely an invertible idempotent is the identity. [Installing a connected order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrderField.lean) gives the order data of a trace program. In the [ordinary instance](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceField.lean) at dimension 2φ(q) these data are equivalent to the absence of nontrivial regular idempotents. Connectedness of that tensor product is open.

## Prove the field property for the ordinary quadratic factor

A [regular idempotent](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularIdempotent.lean) equals the orthogonal projection onto its image, so the involution fixes its coordinates. For w² − w + c = 0 the first row of conjugation is (1,1), which forces a [fixed vector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTwoByTwoFixedLine.lean) onto the scalar line. [Scalar idempotents](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalScalarIdempotent.lean) are trivial. This [quadratic field criterion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticField.lean) proves [quadratic_field](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceField.lean) at discriminant −9239 with no hypotheses. The field test for the full tensor product remains.

## Rule out a nonzero solution to a local Sylvester equation

[Signed entrywise bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMatrixValuation.lean) add under matrix multiplication and survive subtraction at a common lower bound. If A and B vanish modulo p, [X = AX − XB](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSylvesterContraction.lean) has only the zero solution. A nonzero entry of least valuation would have valuation at least one higher. This works even for a rectangular X with denominators divisible by p. It will be used to turn congruences for idempotents into exact commutation.

## Lift commutation with an idempotent from one prime

Suppose P² = P, AP = PA and P − A vanishes modulo p. For every M commuting with A, [the block X = PM(I − P)](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdempotentContraction.lean) satisfies X = (P − A)X − X(P − A), so it vanishes. The complementary block vanishes by the same proof. Hence [M commutes with P](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdempotentCommutation.lean) over the rationals. Applying this to an operator on one tensor factor still requires the congruence with an operator on the other factor.

## Read a regular operator from one tensor factor

Take a linear functional L on the first algebra with L(a) = 1 at its unit a. [Projecting onto the line of a](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorLine.lean) in the first factor fixes the tensor unit. A regular operator P commuting with that projection therefore sends the unit to a ⊗ y. [Its entire multiplication matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorBlock.lean) is I ⊗ R(y), with y read from that image by L ⊗ I. The calculation is independent of the field test.

## A local criterion for adjoining a tensor factor

Suppose B is a field and A has a linear functional taking the unit to one. If every regular idempotent in A ⊗ B is congruent modulo p to I ⊗ R(y) for some y in B, [exact commutation and restriction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorDescent.lean) express it as a repeated block, hence [as zero or one](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorIdempotent.lean). For [bounded orders with first standard unit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorField.lean) this proves the field property from the one congruence condition. Producing these congruences remains open.

## Reduce the ordinary trace field to five residue tests

The [ordinary tables](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceOrder.lean) start with the quadratic factor and adjoin the cyclotomic parts for 11, 7, 5, 3 and 2 in that order. The dimension, unit, metric and scale proofs hold for this parenthesization. [field_of_residues and data_of_residues](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceField.lean) reduce the entire order input to five congruences for regular idempotents, one for each new prime. The congruences are open, including uniformity in the exponents of 3 and 2.

## Pass entrywise valuation bounds through Smith reduction

[Integral multipliers](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalValuationProduct.lean) on either side preserve any signed lower bound on the valuations of a rectangular matrix. The bound can be recovered for unimodular multipliers. Thus a locally integral matrix and its computed Smith diagonal have exactly the same entrywise lower bounds. This permits local changes of basis in the residue tests. The trace of a matrix whose square vanishes modulo the prime still needs a divisibility proof.

## Trace vanishing modulo any prime for a square-zero reduction

If A is locally integral and A² vanishes modulo p, [its trace vanishes modulo p](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSquareZeroTrace.lean). In Smith coordinates D = U A V and W = V⁻¹ U⁻¹ the matrix D W is similar to A while D W D is divisible by p. Each [diagonal entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSquareZeroDiagonal.lean) of D W therefore has square divisible by p and is itself divisible by p. This includes p = 2 and arbitrary dimensions. Applying this to regular products and inverting the trace pairing remain to be done.

## Detect square-zero regular matrices with the trace pairing

Given a locally integral regular multiplication matrix A with A² divisible by p, the trace of C A B vanishes modulo p for [integral B and C commuting with A](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSquareZeroProduct.lean). Test on each basis operator and each conjugate basis operator. This proves that [the trace Gram matrix times A](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGramReduction.lean) vanishes modulo p without assuming any field property. Recovering A requires a dual form integral at the chosen prime.

## Prove reducedness away from the scale of an integral dual frame

For a bounded trace order with integral dual frame and p not dividing its scale, [reduced_of_dual](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalReducedOrder.lean) shows that any locally integral regular matrix whose square vanishes modulo p vanishes itself modulo p. The [dual Gram action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalDualReduction.lean) recovers the scaled matrix from its trace pairing, and [unit cancellation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitScale.lean) removes the scale. This supplies the general reducedness argument for the smaller factors. The frame integrality and prime conditions for the ordinary products and the ramified extension argument remain.

## Check reducedness in the five ordinary tensor steps

The quadratic and cyclotomic tables have [integral frames](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceIntegralFrame.lean), preserved under tensor products. The [prime condition](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGoodPrime.lean) holds whenever the prime avoids each factor of the dual scale. This proves [reducedness of each smaller algebra](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceReduction.lean) at the prime to be adjoined, including the prime 2 for arbitrary ternary exponent. For each step it remains to prove integrality of the regular idempotents of the enlarged algebra and to produce their repeated block residues.

## Allow nilpotent errors in the Sylvester equation

For X = ±(A X − X B), local integrality of A and B lets any common signed lower bound on Aᵉ X and X Bᶠ [descend to X](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSylvesterPowers.lean). The two inductions use [the same rule for both signs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSylvesterStep.lean). Hence [nilpotence modulo p](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPowerContraction.lean) of the operators forces X = 0 even if X has denominators at p. This will allow the idempotent argument to use a power of the error at the new prime.

## Recover a tensor residue without lifting a polynomial idempotent

The two off-diagonal blocks satisfy [opposite signs of the same matrix equation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdempotentContraction.lean). Thus a commuting approximation with locally integral error nilpotent modulo p gives [exact commutation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdempotentCommutation.lean). For a regular tensor idempotent it suffices to find a repeated block up to such an error. The [exact repeated block](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceNilpotentResidue.lean) is then read from the idempotent itself. It remains to construct the approximation and prove the required local integrality.

## Clear denominators with a power of a locally nilpotent matrix

If Tᵉ vanishes modulo p, [the power with exponent j e](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNilpotentClearing.lean) clears any rational matrix A for j equal to its [computed clearing exponent](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalValuationClearing.lean). Nilpotence modulo p is also preserved under multiplication by a commuting integral factor, using the [product formula for powers](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicPowers.lean). It remains to descend from the cleared product to the idempotent.

## Descend from a clearing power to the idempotent

Suppose T is regular and nilpotent modulo p, and that integrality of T Y and T Y² implies nonnegative valuation of Y for every regular Y. Apply this [radical test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRadicalStep.lean) to Y = Tʲ P with P² = P. The second integrality test follows from the first because T Y² = Tʲ (T Y). [Bounded induction and the clearing power](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRadicalIdempotent.lean) give nonnegative valuation of every regular idempotent without assuming reducedness of the whole algebra. The radical test, nilpotence and the repeated block approximation still need to be proved for the ramified tensor factors.

## Test the radical condition after multiplication by a complementary factor

Write S T = p I and F = T Y. If T Y and T Y² are integral, then S F² vanishes modulo p. For commuting integral B with S(F − B) divisible by p, [transfer](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRadicalTransfer.lean) gives S B² divisible by p. Thus the [radical condition](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRadicalApproximation.lean) follows if S B² detects divisibility of S B. The [prime-power valuation bridge](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeDivisibility.lean) also shows that when T S = p I and T is nilpotent modulo p, the [error itself is nilpotent modulo p](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeMultiple.lean) provided it commutes with T and has normalized entries. The block approximation and the detection step remain.

## Detect the square through one entry of the complementary matrix

[Kronecker bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTensorValuation.lean) recover a right factor from the block at any left entry equal to one. For B = I ⊗ R(y) and an integral S with such an entry, [the repeated block test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTensorRadical.lean) derives divisibility of (S ⊗ I) B from that of (S ⊗ I) B² when the right order has reduced residue algebra. The remaining issue is finding the repeated block for the given regular operator.

## Use one integral approximation twice in the tensor residue test

Let T be regular and nilpotent modulo p, with complementary factor S ⊗ I multiplying T on both sides to p I. Suppose S is integral with an entry one and the right order has reduced residue algebra. If each regular operator of nonnegative valuation admits an integral repeated block after multiplication by S ⊗ I modulo p, [the radical test follows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorApproximation.lean). This clears the denominators of every regular idempotent. Applying the approximation again to the idempotent itself gives a nilpotent difference and [the required residue](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRamifiedDescent.lean) whenever the left unit has a retraction. The concrete cyclotomic generators, complementary factors and approximation for integral elements are still needed at the five primes.

## Read a valuation bound on the unit image

In an integral basis, [the regular matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRegularValuation.lean) inherits any signed valuation lower bound on its coordinate vector by evaluation on one block. For an operator B with Bu = D(Pu), [the error A(P − B)u](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalProjectionValuation.lean) equals (A − AD)Pu. Thus a bound on A − AD suffices when Pu has nonnegative valuation. The tensor projection and its divisibility for the cyclotomic factors remain to be supplied.

## Construct the repeated block using a single left-factor congruence

Take a left multiplier S and an integral row L with S ≡ S(aL) modulo p, where a is the left unit. For any regular P of nonnegative valuation and integral tensor unit u, apply L ⊗ I to Pu to get y. [The action of I ⊗ R(y) on u](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorProjection.lean) gives exactly the projection of Pu onto the unit line. Hence [the desired approximation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceProjectionApproximation.lean) holds for every P at once in integral bases. The congruence, the factorization of p and the nilpotence bound now need verification on the cyclotomic factors.

## Test ramification on one factor at a time

[Tensoring with an identity matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorPrime.lean) preserves powers, the factorization ST = pI and nilpotence modulo p. For trace orders with the standard first unit on the left, [residues_of_factor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRamifiedFactor.lean) only requires a test on that order, plus reducedness and an integral unit on the right. Unit bounds compose under tensor products. The five factors can now be checked separately, without computing powers in the much larger product algebra.

## Construct a complementary factor from the orbit identity

With V = Uˢ, let S be the geometric sum of U of length s times the sum of all proper prefixes of the geometric sum of V of length p. [The two telescoping identities](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitFactor.lean) give (I − U)S = pI whenever the latter geometric sum is zero. The construction preserves regularity and integrality. [Matrix difference symmetry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalDifferenceSymmetry.lean) allows either sign in entrywise valuation estimates. The concrete orbit identity, a unit entry, the rank-one congruence and nilpotence are still required.

## Force every column of the complementary factor to agree modulo p

If the standard columns are successive powers of U applied to the first column, [subtracting the j-th column of S from the first](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrbitColumns.lean) applies S(I − Uʲ) to the first column. When S(I − U) = pI this is divisible by p because U is integral. Thus [the rank-one congruence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrbitProjection.lean) holds for the row of ones. The concrete power action, orbit sum, unit entry and nilpotence remain.

## Locate a unit entry in the complementary factor

[Block regrouping](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicStride.lean) expresses the new summand at step j as the geometric sum of length js. For h = ms and p = m+1, [its coefficient at degree h−1](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrbitLeading.lean) is zero for j < m and one for j = m. This proves [the bottom entry of the first column of S is one](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrbitUnit.lean) in every cyclic basis of this dimension. We still need to verify the power action, the orbit relation and nilpotence for the specific generators.

## Reduce the power-basis case to a geometric sum and a power bound

For h = (p−1)s ≥ 2, the multiplication matrix U of the degree-one basis vector [has the cyclic columns needed above](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePowerColumns.lean). [The ramified factor and the residue test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePowerFactor.lean) follow from two conditions. The sum of the first p powers of Uˢ must vanish, and (I − U)^(ps) must be divisible by p. The next step is to instantiate these tests at the five ordinary factors.

## Apply the two generator tests at the five ordinary primes

[The power-basis specializations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceConductorFactor.lean) cover the odd cyclotomic and binary tables. [field_of_cycles and data_of_cycles](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceCycles.lean) verify the unit bounds at all five stages and use the reducedness proofs for the smaller orders. For each p and stride s, the remaining computations are the sum of p successive powers of Uˢ starting with the identity and divisibility of (I − U)^(ps) by p. Both calculations must be uniform in the ternary and binary exponents.

## Derive the prime-power valuation test from one Frobenius step

[Congruence of matrix powers](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPowerCongruence.lean) uses only integrality and a bound on the difference. When (I − U)^p ≡ I − U^p for integral U, [bounded induction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalDifferenceFrobenius.lean) gives the analogous congruence for every power of p. For s = p^e the geometric relation on Uˢ then implies divisibility of (I − U)^(ps). This leaves the single Frobenius step and the geometric sum for the actual generators.

## Close the ordinary residue test at two

[Modulo two](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBinaryFrobenius.lean), I − U is congruent to the two-term sum I + U. The geometric identity gives Frobenius at exponent two. The [signed shift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceBinaryOrbit.lean) has Uʰ = −I for h = 2^(a+1), so the orbit sum vanishes and iteration gives the bound at exponent 2h. [binary_residue](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceCycles.lean) proves the actual residue condition for every a and b. The field and order implications now take only the four odd cycles, independent of a.

## The universal property of the substitution packet, truncation, and composites of coefficient maps

Three general modules toward the residue map of the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU) (the item "TowerResidue" for the single presentation). [substitution_hom](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SubstitutionHom.lean): for the packet of `monic_substitution` with relation `generatorRelation q F (substitutionVector q F N A D Z)` and an element X of any packet (q, J, r, s) of the same modulus with `coeffPower q J r s (towerEval q J r s X N (scalarImage q J N A)) D ≐ packedEval q J r s X F Z` (that is f₀(X)^D = Z(X)), evaluation at X is a `coeffHom` from the substitution packet; `substitution_root` is the relation itself, obtained from the jet of f₀^D at X, which is Low(X) + X^F, and from `low_power_eval` (the evaluation at X of the vector `lowPower` is the part of that jet below F; `low_power_vector`: `lowPower q F N A D ≐ coeffScale q F one (scalarPow N A D)`). [tower_truncation_hom](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerTruncation.lean): with Z = 0, I + E = D, G = I·a, evaluation at the generator is a `coeffHom` from (ℤ/q)[Y]/(f₀(Y)^D) to (ℤ/q)[Y]/(f₀(Y)^I), because f₀(Y)^D = f₀(Y)^I·f₀(Y)^E = 0 there; at q = p this is k[X]/(X^D) → k[X]/(X^I). [coeff_hom_comp](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/CoefficientMapComposition.lean): for bodies f, g the body `composeBody f g` = (A, (x, y)) ↦ g(f(A, x), y) is a `coeffHom` (Q,D,R,S) → (p′,I′,r′,s′) with data `pairT x y` when f and g are; so the transport theorems for one `coeffHom` apply to reduction modulo p followed by an evaluation. Not done: the identification of the relation of the tower packet reduced modulo p (`residueRelation`) with the relation of (ℤ/p)[Y]/(f₀(Y)^D), which joins `full_hom` to `tower_truncation_hom`; the kernel lift (division by the monic f₀^I); the series and word forms; the witness of `originalJet`. Each module compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Read the initial sum before the final cyclotomic power

For h = ms and s positive, the first column of the sum of the first m powers of Uˢ is [zero away from multiples of s](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStrideMiss.lean) and [one at each multiple of s](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStrideHit.lean) in a cyclic power basis. Before a coordinate occurs it is zero, the corresponding power contributes one, and later powers preserve it. The final power still has to cancel this column in the cyclotomic quotient.

## Prove the orbit relation for the odd conductor factors

For h = ms ≥ 2 and positive s, [the power of degree h](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCyclotomicLast.lean) projects to the negative of the reference coordinate. That coordinate equals the sum of the earlier powers with exponents divisible by s. Their sum therefore vanishes on the unit, and [regularity gives the zero matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCyclotomicSum.lean) in every column. This covers all four odd factors, including every ternary exponent. The remaining calculation is the Frobenius congruence at the four primes.

## Share the polynomial bounds on report costs

[Dyadic polynomial bounds](../../../Derivations/Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/DyadicPolynomialBound.lean) now live in the general inequalities library. The rules for raising a bound, addition, multiplication and fixed powers use the shared numeral lemmas. [Principal report costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/PrincipalReportCostBound.lean) retain the original type abbreviation and export the shared results for existing clients.

## Check the Frobenius congruence with fixed coefficient rows

For a fixed prime q, [scalar congruence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalAdditiveCongruence.lean) accounts for one addition of q in a coefficient. [Horner evaluation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPascalEvaluation.lean) proves that subtracting successive coefficients modulo q multiplies the polynomial by I − U. [Iteration](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPascalPower.lean) gives (I − U)^(q−1). If that coefficient list consists of q ones, [checked_frobenius](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPascalFrobenius.lean) proves the Frobenius congruence in iPRA for every integral U. Only the fixed rows are compared in Lean. The dimension, operator and powers at variable exponents remain internal.

## Prove the field and marked order properties of the ordinary tables

[cyclotomic_cycles](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCyclotomicCycles.lean) combines the orbit sum with the iterated Frobenius congruence at a prime-power stride. [odd_cycles, tables_field and order_input](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceRealization.lean) check the rows at 11, 7, 5 and 3 and combine the results with the binary residue. This proves the field and marked trace order properties in iPRA for arbitrary exponents a and b. Installing these tables supplies the order part of a trace program. The action and lattice inputs for the two trace diagrams still need to be constructed.

## Match both trace diagrams to the ordinary place count

[OrdinaryTraceLevel](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceLevel.lean) takes the two exponents from the field and place-period functions. At the ordinary conductor q the resulting tables have dimension twice the place count, 3q dual rows and scale 9239q/2. For a row with this place count, row_order proves the first clause of the lift geometry for both the mixed and diagonal comparisons. This leaves the two geometric lifts, block form, embedding, positivity, frame comparisons and weight requirements.

## Supply the common metric of the two frame lists

[Every bounded trace order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrderMetric.lean) has a symmetric integral trace form with positive pivots. [The ordinary metric](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceMetric.lean) is computed at twice the full place count. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now uses this matrix for both lists and discharges the three hypotheses on it. The two list checks still have to hold with this choice.

## Read one algebra and dimension in every selected pair

[stored_fields and read_count](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramStorage.lean) recover the three algebra tables and the place count from the shared scan parameters. [stored_orders](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramOrder.lean) transports the order proof to all selected rows. The remaining input slot is free for row-specific computations, and neither scan needs a positive length.

## Remove order hypotheses from the ordinary pair scans

[The lattice tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramLatticeRows.lean) split the two comparisons into the shared order clause and the geometric conditions. [level_order_at](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceLevel.lean) proves the shared clause directly at the count used by the ordinary query. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) stores the algebra with both lists, reads it at each row and fills in the dual frame and imaginary unit. It still requires the geometric lifts, joint form and frame comparison in each row, the mixed difference identity and the diagonal index tests.

## Share the exact integer square root and weighted square sums

[ExactSquare](../../../Derivations/Lean/IPRADerivations/Foundations/ExactSquare.lean) recovers the integer root of any natural square and proves the exact square identity used to scale integral determinants. [PositiveSquareSum](../../../Derivations/Lean/IPRADerivations/Foundations/PositiveSquareSum.lean) reindexes a sum with arbitrary natural weights. [QuadraticSmoothing](../../../Derivations/Lean/IPRADerivations/Foundations/QuadraticSmoothing.lean) compares signed weights under pointwise bounds. [The real-character application](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Characters/Tables/RealCharSmoothingMass.lean) exports the existing names and supplies the character hypotheses.

## Compute the square root of the ordinary trace discriminant

[The tensor formula](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTensorDiscriminant.lean) for the trace determinant magnitude gives D(A ⊗ B) = D(A)^dim(B) D(B)^dim(A). Integrality ensures there are no outstanding denominator factors. [square_disc and level_square](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceDiscriminant.lean) use the even dimensions of the binary part and the remaining factors to prove that squaring the integer square root recovers the full discriminant.

## Set the lift scale to the exact root of the determinant bound

[The frame model](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameModel.lean) uses integrality to clear the denominator of its own determinant. [The common scale](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramScale.lean) is the integer square root of the trace discriminant raised to the number of blocks. [Reading the stored order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramOrder.lean) proves positivity and exact equality with the required bound after squaring. [The ordinary orbit calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now uses this scale for both sides of both scans. The ambient determinant magnitude must still be bounded by the discriminant power, and the two index-weight products must agree.

## Clear the two lifts by the product of the selected indices

[The two weights](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramWeights.lean) read the opposite index directly from the term table. The two products agree by commutativity, and [positivity of the second index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramLifts.lean) from the volume calculation supplies the required positivity of the first weight. [Both ordinary scans](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now compute these weights. The remaining comparisons use the resulting product.

## Compute the mixed correction matrices in a common frame chart

[FrameModel.difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameDifference.lean) derives the two graph equations from the checked frames and computes the corrections from the coordinate maps. It uses the transition between the two motions and nonsingularity of the bordered metric. [difference_congr](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDifferenceCongr.lean) transports the identity through rational matrix equality, as needed when the image and kernel maps are supplied by block columns.

## The residue homomorphism of the tower packet in the single presentation

[tower_residue_hom](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerResidueHom.lean) is the operation "TowerResidue" for the single monic presentation 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU) with a residue field k = 𝔽_p[w]/(f₀) of any degree a. Hypotheses: 2 ≤ p, 2 ≤ q, p ∣ q, `rem (pred q) p ≐ pred p` (true for q = p^k by `pred_power_rem`), F = D·a ≥ 2, `lt (succ F) N`, G = I·a ≥ 2, I + E = D, and for the packet of degree G the two conditions on the coefficient sequence A of f₀ (`jetVanishAbove` above a, the unit at a). Conclusion: with R the relation of the tower packet (`generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))`) and r the relation of (ℤ/p)[Y]/(f₀(Y)^I), the body `composeBody projectBody packedEvalBody` with data `pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)` is a `coeffHom` from (q, F, R, S) to (p, G, r, T). It is reduction modulo p (`full_hom`, into the packet with relation `residueRelation q p F R`) followed by evaluation at the generator of the truncated packet (`monic_eval_hom`), joined by `coeff_hom_comp`. The root condition of the evaluation: the relation vector of the reduced packet is the reduction of the relation vector (`project_basis`, `coeff_map_power`, `generator_vector`); `relation_eval` shows that this vector evaluates, in a packet of modulus p, as the relation vector of (ℤ/p)[Y]/(f₀(Y)^D) (`packed_eval_entries` and the entry computation `relation_entry`: p·U contributes 0, and q − 1 ≡ p − 1); and `tower_truncation_root` (the relation statement behind `tower_truncation_hom`, now a theorem of its own) gives that the generator of the truncated packet satisfies it. Since the conclusion is a `coeffHom`, `jetMap` with this body and the theorems `jet_map_mul`, `jet_map_add`, `jet_map_power`, `jet_map_sum`, `jet_map_eval` apply to series over the tower packet. Not done: the kernel lift for the single presentation (an element with zero residue is X^I times an explicit quotient, by division by the monic f₀^I), its series and word forms, and a witness of `originalJet` over the tower. Compiled alone against stored objects of its imports; axioms propext, Classical.choice, Quot.sound.

## Derive the mixed pairing and linearity from the two frame checks

[chart_comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceChartComparison.lean) uses the two motions in one chart. Their individual volume bounds may differ. The first motion is an isometry for a nonsingular metric, so the transition equation implies that the transition is block linear. The proof also recovers linearity of the second image and kernel maps and supplies both corrections in the difference identity. The image, kernel and transition equations still need witnesses.

## Use a common chart at each mixed pair in the ordinary orbit calculation

[orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) uses [mixed_from_common](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramCommonRows.lean) to generate the comparison at every retained mixed pair. This specialization requires the two motions to use the same coordinates for the ambient space. The two sets of column coordinates may differ. The transition, trace metric, image and kernel equations together imply the required pairing identity and block linearity. The general theorem for independent charts is still available. Constructing the lattice maps and proving the count and cost bounds remain open.

## Construct the lift columns from the kernel basis

[chart_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceChartColumns.lean) uses the frame product and the bordered trace metric to obtain an integral basis of the kernel. [The split](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSlice.lean) cuts both the projection and the constraints at the chosen column and divides that basis into matching row blocks. The resulting columns are integral, annihilated by the constraint matrix and mapped to the computed image. This works at every split of the ambient dimension.

## Use computed preimages on both sides of a trace diagram

[geometric_of_sliced](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSlicedGeometry.lean) supplies the integral preimages, lift equations, image and inverse. [lattice_of_slices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramSlice.lean) combines these results with the data shared by both sides. This construction applies to both mixed and diagonal comparisons. Evaluating the chart and then splitting gives the same lift as splitting at the program level before evaluation.

## Compute the mixed scan from two transported lifts

[MotionPair.common_of_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMotionPair.lean) uses the same change of coordinates on the two frame matrices. Invertibility of the first matrix gives the required transition. The chart supplies the trace metric, images, constraints and integral lift columns. [The scan](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMotionRows.lean) evaluates those matrices from the parameters of each retained row. [The orbit theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now takes these tests in place of separate chart and lift equations. The checks of the motions and frame data, projection and integral test rows, ranks and separation of distinct actions are still required.

## Compute the diagonal lift columns in the ordinary orbit estimate

[diagonal_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagonalCharts.lean) installs a separate chart for each side of a retained diagonal pair. The construction preserves the original test matrices and the widths used in their two index checks. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now obtains both scans from charts. Supplying the charts, their rank and projection estimates and the diagonal congruences remains open.

## Limit the first block by the level rank allowance

[read_limits](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWidth.lean) computes both widths at each selected cut. The first block is bounded by the requested width, ambient dimension and twice the cut rank times the place count. The remaining columns form the second block. The identity factorization bounds the rank of the stacked submatrix by this first width. Both widths are unchanged if the original split meets the bounds. This is an upper bound for the local level index. The global rank lower bound remains open.

## Remove the width and local submatrix rank tests from both scans

The [ordinary orbit calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) limits each first width before forming either set of chart columns. In [the geometric proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSlicedGeometry.lean) the width identity supplies the split and the number of columns bounds the rank. The remaining projection, integral test, frame and index conditions refer to the resulting matrices. A construction still has to satisfy those conditions at the computed widths.

## Retain the third section factor in the ambient determinant bound

The previous frame estimate bounded the determinant of the entire ambient metric by the scale for the projected space. This can be too restrictive when the isotropic blocks increase the dimension. [section_exact](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSectionFactor.lean) keeps the absolute determinant P of the pairing of the saturated frame with the constraint section, in addition to the two lattice indices. [scaled_section_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalScaledIndex.lean) cancels P on both sides. The [frame check](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameModel.lean) now allows the ambient determinant to be as large as the original bound times P². The lift estimate and both prices are unchanged. The size of P for the chosen frames still needs a proof.

## Compare the third factor with the full trace determinant

[uncorrected_limit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceAmbientBound.lean) verifies the obstruction to the former estimate. For a nonsingular integral trace form in b + v blocks, an upper bound by Δ^b forces Δ^v ≤ 1. Here Δ is the absolute trace discriminant. [section_power](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionPower.lean) proves that a symmetric integral trace pairing against a section has absolute determinant at least Δ^v when the saturated frame spans v field columns and the section determinant is nonzero. Consequently the revised ambient bound holds if the underlying integral matrix has determinant of absolute value at most Δ^v.

## Allow trace weights on the constraint rows

For a unimodular underlying form in g + 1 + 2t blocks, the [joint bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMinorBound.lean) allows a factor Δ^t on the minor as well as the full ambient trace determinant. The [split column calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSplitPower.lean) counts the two sets of isotropic columns together. [trace_frame_estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameAllowance.lean) applies both results to a chart with a block-linear isotropic pair and integral frame coordinates. It gives the projected volume bound with the smaller minor. Constructing the frames and checking the underlying form and the minor comparison for the actual charts remain open.

## Compute the constraint weight and recover the original minor

Multiplying the [constraint rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceConstraintWeight.lean) by the block trace matrix keeps the dual rows fixed. The [seed and transported columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedSeed.lean) agree with the original ones because the seed vanishes on the constraints. [weighted_product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedProduct.lean) proves integrality of both new products and the exact factor Δ^t on the minor. The [weighted frame estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedEstimate.lean) now uses the original minor without assuming any minor comparison. It still assumes an integral unimodular underlying form, the weighted chart equations, a block-linear isotropic pair and the rank and integrality tests. Connecting the weighted constraints to the field-linear graph used by the mixed comparison remains open.

## Recover the field action on the weighted isotropic columns

[weighted_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedColumns.lean) computes the two sets of isotropic columns over the field before weighting and transfers linearity across the two matrix equalities. The [volume estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedEstimate.lean) uses the original chart and motion linearity conditions. It requires no field action on the trace-weighted constraint matrix itself. The mixed graph comparison and the actual lattice construction remain to be supplied.

## The kernel of a residue map of a monic packet

[residue_kernel](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ResidueKernel.lean) computes the kernel of a residue map for any monic packet, before any tower structure is used. Data: a monic packet (q, F, R, S) with generator Y; a monic packet (p, G, r, T) with generator y, 2 ≤ p, p ∣ q, 2 ≤ G, G + m = F; a sequence of numbers g that is monic of degree G over the dual numbers (ℤ/q)[ε]/(ε²) (`polyMonic` of its scalar image); a coefficient homomorphism ρ between the packets with ρ(Y) = y and g(y) = 0. Conclusion: for every c with ρ(c) = 0,

    coeffScale q F one c = t(Y)·g(Y) + p·h(Y),

where t = `scalarQuotient` and h = `residueCofactor` are explicit sequences of numbers (evaluated by `packedEval` at lengths m and G). So the kernel is the ideal (g(Y), p), with a computed witness. For the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU) and g = f₀^I this is the step before the kernel lift: there g(Y) = X^I and p = X^D·V, so the right side is X^I times an explicit element. That substitution and the two hypotheses ρ(Y) = y, g(y) = 0 for the map of `tower_residue_hom` are the next section.

Two general modules carry the proof. [scalar_division](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarDivision.lean): for sequences of numbers g (monic of degree d) and c there are sequences t, a with c(X) = t(X)·g(X) + a(X) at every element X of every monic packet of modulus q. The division is `poly_div_spec` for jets over the dual numbers, transported by evaluation at ε = 0 ([scalar_hom](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarInclusion.lean)), whose image is the scalars; so the transported quotient and remainder are scalar images of sequences of numbers and no coordinate of a packet is computed. `residue_zero_multiple`: a sequence that vanishes modulo p below G evaluates to p·h(X), by `exact_vector_quotient`.

All three modules were elaborated alone against cached imports; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `scalar_hom`, `scalar_hom_value`, `jet_map_scalar_image`, `scalar_jet_image`, `scalar_jet_eval`, `scalar_division`, `residue_zero_multiple`, `residue_kernel`.

## Use the same columns for the weighted volume and the field-linear graph

[dual_gram](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDualWeight.lean) transfers a weight from the constraint rows to the dual rows by transposing it. The ambient form is unchanged. [weighted_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedKernel.lean) cancels the invertible weight in both constraint equations. The [graph calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedMap.lean) takes a section from the weighted calculation and produces an isometry over the field with the original constraints. It does not require the weighted rows to be field-linear. Applying the graph and volume calculations to the same actual lifts and proving the remaining local and global estimates are still open.

## Test only the original frame product and coordinates

[weighted_invertible and weighted_pair](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedInvertible.lean) factor the weighted product through a nonsingular block diagonal matrix and compare the first columns of the two seeds and their transports. The [volume bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedEstimate.lean) now takes nonvanishing and the coordinates of the isotropic pair directly on the original chart. It uses nonsingularity of the trace matrix, which follows from its positive pivots. The ambient metric equation still concerns the weighted chart.

## The kernel lift of the tower packet in the single presentation

[tower_kernel_lift](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerKernelLift.lean) is the kernel half of the operation "TowerResidue" for the single monic presentation 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀): the kernel of the residue map onto k[X]/(X^I) is the ideal (X^I), with a computed quotient. Statement: with R the relation of 𝒜′, X = `packedEval q F R S (basis q F one) (succ a) A` (the element f₀(Y)), and ρ the map of `tower_residue_hom`, every c with ρ(c) = 0 satisfies

    coeffScale q F one c = X^I · towerCofactor,   towerCofactor = t(Y) + X^E · V · h(Y),

where t and h are the sequences of numbers of `residue_kernel` for g = f₀^I (`scalarPow N A I`). The left side is c itself when c is a reduced vector.

Hypotheses: those of `tower_residue_hom` (2 ≤ p, 2 ≤ q, p ∣ q, `rem (pred q) p ≐ pred p`, F = D·a ≥ 2, `lt (succ F) N`, G = I·a ≥ 2, I + E = D); `le (succ a) N`; an inverse V of U₀ in 𝒜′; and that the coefficient sequence A of f₀ is monic of degree a in three readings: in 𝒜′ and in the residue packet (`jetVanishAbove` above a and the unit at a, for the scalar image in each packet), and over the dual numbers (ℤ/q)[ε]/(ε²) (`polyMonic` of the scalar image). The three readings follow from one fact about numbers, A_a ≡ 1 and A_i ≡ 0 modulo q for a < i < N ([scalar_image_vanish, scalar_image_top, scalar_image_monic](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/MonicSequence.lean), valid in every monic packet whose modulus divides q). `tower_kernel_lift_monic` is the kernel lift with that single hypothesis: `lt a N`, `rem (entry A a) q ≐ one`, and `dvd q (entry A i)` for a < i < N.

Proof. `residue_kernel` gives c = t(Y)·g(Y) + p·h(Y). Its two hypotheses on ρ hold: ρ(Y) = y (`tower_residue_generator`, from `project_basis` and `monic_eval_basis`) and g(y) = 0 (`tower_residue_nilpotent`, from `monic_substitution` with Z = 0). Then g(Y) = X^I by `packed_eval_scalar_power`, and p·H = X^I·(X^E·(V·H)) because X^D = pU₀ (`monic_substitution`) and U₀V = 1.

The statement for jets is the next section. Still missing: the form for words, and the wrapper in `GRH/Completion` that would be the tower counterpart of `network_lift`.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `packed_eval_scalar_power`, `tower_residue_generator`, `tower_residue_nilpotent`, `tower_kernel_lift`. `TowerResidueHom` was recompiled after its unused binding moved from the statement into the proof.

## Obtain the action, volume and sizes from one weighted frame

The [frame](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedFrame.lean) stores the integral matrix before taking the trace. Its absolute determinant is required to equal one. [weighted_section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedSection.lean) computes a single section of the weighted constraints. The same section satisfies the field-linear graph equations and gives the volume estimate on the projected columns. [weighted_sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedSizes.lean) derives the two size tests for that action with the original minor and the original term. This still needs to be applied to the selected pairs. In particular the underlying unimodular forms, motions, coordinates and rank inequalities have not been constructed.

## Split both lifts and compare their actions with weighted constraints

[The split](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedLift.lean) takes the original constraint matrix and splits the integral preimages computed using the trace weight. [weighted_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedChecks.lean) supplies all lift checks from the weighted frame, the selected values, the projection and test equations and the shared scale and index conditions. [The pairing difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedDifference.lean) uses the transposed weight on the dual rows. [weighted_comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedComparison.lean) reads it on the two split matrices and proves the required linearity of the second image, the transition and the second constraint matrix. The frames, projection and test equations and the comparison when the two actions agree still require actual data.

## Derive the mixed trace program test from the weighted chart

[The two weighted lifts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedDiagram.lean) supply the shared frame checks and both lifted sides. [Row substitution](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedRead.lean) commutes with installing those lifts. [weighted_mixed](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedMixed.lean) uses a common chart and a transition between the motions to obtain the existing mixed test. The trace metric used in both corrections is read from the installed diagram. The transition, the weighted frame and projection data and the exclusion of equal actions with two nonzero terms still need to be supplied at every selected pair.

## Use trace-weighted sections throughout the ordinary mixed scan

[The motion pair](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedMotions.lean) transports an integral model and computes the transition in the mixed test. [weighted_ranked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedRows.lean) applies the mixed calculation under the scan binder. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now uses this ranked table with the ordinary order and discriminant. The weighted row hypotheses, diagonal data, global estimates and other orbit inputs still require proofs.

## The kernel lift of the tower packet for jets

[tower_kernel_jet](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerKernelJet.lean) is the jet form of the kernel lift for 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀). For two jets P, Q of length M over 𝒜′ whose images under the residue map of `tower_residue_hom` agree (`jetMap` of the map, entry by entry),

    jetAdd (jetZero) P = jetAdd Q (jetAct X^I (towerCofactorJet … M P Q)).

This has the shape of `kernel_jet`, the statement used when the residue field has degree one (there the residue map is `projectJet` and the generator power is `generatorPower`). The cofactor jet is `jetMap towerCofactorBody` applied to the entrywise difference `towerDifference q F M P Q`, so its entry at j is `towerCofactor` at P_j − Q_j (`tower_cofactor_body`).

The step for one pair is `tower_kernel_row`: if x, y have the same residue and c = x + (q − 1)·y, then `coeffScale q F one x = y + X^I·towerCofactor(c)`. The image of c is zero because q − 1 ≡ p − 1 modulo p (`coeff_map_difference`, hypothesis `rem (pred q) p ≐ pred p`), so `tower_kernel_lift` applies to c; the rest is associativity of addition. No normalization of x or y is assumed: `coeff_add_one_scaled` (addition does not see the normalization of an argument), `coeff_zero_add_any`, `coeff_add_inverse_any`.

`tower_kernel_jet_monic` states the jet form with the single hypothesis on the coefficient sequence of f₀ modulo q (`lt a N`, `rem (entry A a) q ≐ one`, `dvd q (entry A i)` for a < i < N); the other hypotheses are those of `tower_residue_hom` and the inverse V of U₀.

The forms with a zero initial segment and for words are the next section. Not yet written: the `GRH/Completion` wrapper.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `coeff_add_one_scaled`, `coeff_add_inverse_any`, `coeff_map_difference`, `tower_kernel_row`, `tower_kernel_jet`, `tower_kernel_jet_monic`.

## Construct the integral ambient matrix with its distinguished plane

In the [reference lattice basis](../../../../grh/Lean/grh/src/New/Spanning/Bessel/Basic.lean) a single positive coordinate and the vector of norm −N span a plane with diagonal 0, −N and two off-diagonal entries −1. [The integral inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIntegralPlane.lean) works for an arbitrary integral last block. [lattice_data](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticePlane.lean) adds all the unchanged positive coordinates and the hyperbolic pairs. It proves block linearity, integrality and determinant magnitude one for the ambient matrix before applying the trace. The rational coordinate change to the diagonal form and the motion checks still need proofs.

## The word residual of the tower packet

[tower_word_residual](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerWordResidual.lean) is `packet_word_residual` with a residue field of any degree. Data: the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀) with relation R and X = f₀(Y); a jet P of length `wordLength d L` supported on the word positions (`jetSupport wordMask`), zero below `wordBlock d L * two`, normalized (`jetAdd (jetZero) P ≐ P`); a low word B (`wordLow d L q F B two`); equal residue jets of P and `wordTable d L q F B` under the map of `tower_residue_hom`. Conclusion, with Ew = `towerWordResidual`:

    wordLow d L q F Ew two   and   P = wordTable B + X^I · wordTable Ew.

`tower_residual_jet` is the step before it, for jets: two jets with the same residue jet, both zero below b, differ by X^I times `towerResidualJet`, which is zero below b. Both proofs are the ones for degree one with `tower_kernel_jet_monic` in place of `kernel_jet`: `cut_below_vanish`, `cut_below_equation`, `word_table_vanish`, `word_projection_low`, `word_residual_equation` are stated for any packet and any multiplier.

Hypotheses on the packet: those of `tower_residue_hom`, the inverse V of U₀, and f₀ monic of degree a as a sequence of numbers modulo q.

With this the general-library side of the tower step is complete in the single presentation: the residue map is a coefficient homomorphism (`tower_residue_hom`), its kernel is (X^I) with a computed quotient (`tower_kernel_lift`), and the quotient exists for pairs, jets, jets with a zero initial segment, and words. What remains is in `GRH/Completion`: the wrapper that plays the part of `network_lift` for this packet, and the witnesses it needs (the packet as the coefficient packet of an original jet, the unit U₀ and its inverse from the trace calculation). Those are not written and depend on modules that do not yet compile in my cache.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `tower_residual_jet`, `tower_word_residual`.

## Derive the metric tests for the distinguished plane

[Symmetry of the split model](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceModelSymmetry.lean) implies symmetry of the ambient trace pairing via the chart equation. [weighted_of_lattice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeTests.lean) supplies that fact and the three integral metric tests from the ordinary field data and the choice of the plane basis. The remaining frame geometry includes the chart equation, the motion isometry, coordinates on the saturated columns and the frame product tests.

## Compute the ambient matrix in the ordinary mixed scan

[The two motions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) read the field degree and N from the common parameters. The resulting plane lattice computes the dimension and the integral metric used in the [ranked table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeRows.lean). [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) uses this construction directly for mixed pairs. It still requires positive rank, the coordinate and motion equations and the remaining projection, count and moment conditions.

## Compare the distinguished plane to the diagonal form

[The triangular change](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneChart.lean) and [its specialization](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneNorm.lean) send the first coordinate to (P/N, I/N) and fix the last coordinate. Given a matrix P with multiplier N for T, [the resulting Gram matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneMetric.lean) is exactly the trace form of the integral plane. [A direct sum identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDirectSum.lean) and [middle_gram](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMiddleChart.lean) keep the other positive coordinates fixed. A suitable similarity P for the ordinary data is still needed.

## Construct all four coordinates of the weighted lattice chart

[The hyperbolic calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceHyperChart.lean) puts the trace on the constraint half of the pairs. [The ambient Gram identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceAmbientChart.lean) combines that calculation and the middle chart. [Row projections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneCoordinates.lean) turn the basis into four coordinate programs. [lattice_chart](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeChart.lean) verifies their weighted equation in the dimensions of a trace frame. [middle_linear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneLinear.lean) carries linearity of the norm similarity through the plane change. The norm similarity itself and the motions are still required.

## The tower packet with a scalar unit: hypotheses on numbers only

[tower_word_residual_scalar](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerScalarUnit.lean) and `tower_kernel_lift_scalar` are the word residual and the kernel lift for 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − p·u) with a scalar unit u. The two hypotheses that were still statements about the packet are now derived: `rem (pred q) p ≐ pred p` from p ∣ q (`pred_rem_of_dvd`, for every positive multiple of p, not only a power), and the inverse of U₀ = u·1 from `rem (u * v) q ≐ one` (`scalar_unit_inverse`, in every monic packet of modulus q). The hypotheses on the packet that remain are 2 ≤ p, 2 ≤ q, p ∣ q, F = D·a ≥ 2, G = I·a ≥ 2, I + E = D, `lt (succ F) N`, `lt a N`, the monic coefficient sequence of f₀ modulo q, and uv ≡ 1 modulo q. This is the case the blueprint names first ("for instance a scalar unit"); a unit U₀ outside the scalars still needs its inverse as a hypothesis (`tower_word_residual`).

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `pred_rem_of_dvd`, `scalar_unit_inverse`, `tower_kernel_lift_scalar`, `tower_word_residual_scalar`.

## Use the computed chart in the mixed orbit estimate

[The four projections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeLinear.lean) preserve algebra linearity. [weighted_of_similarity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSimilarityTests.lean) derives the linear chart and its Gram equation from a single block P with multiplier N. [Both motions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) now share that test in [the orbit calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean). The input no longer includes a chart. Constructing P, the motions and the column data and proving the global estimates remain open.

## The network lift for the tower packet, in the general library

[tower_source_lift](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerSourceLift.lean) is the statement of `network_lift` (GRH/Completion, `TerminalNullCouplingThetaNetworkLift`) with every part that does not mention a network: for the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀), X = f₀(Y), a word table W, an exponent jet P on the word positions (zero below the second block, normalized) and a low word B whose table has the same residue jet as P,

    wordLow d L q F Ew two   and   W · exp(B + X^I · Ew) = W · exp(P),

where Ew = `towerWordResidual`, exp is `jetExponential p k F R S X d N · m` for arbitrary k and m, and the products are `jetMul`. With q = p^(2d), k = 2d, m = ⌊d/2⌋ and B the coupling exponent, the left side is `perturbedJet a b I d F R S X W Λ Ew` and the right side is `extendedSource` at X; `jetPerturbation` unfolds to `jetAct` by X^I. `tower_source_lift_scalar` is the case U₀ = u·1, with hypotheses on numbers only.

So the wrapper still to be written in `GRH/Completion` has no mathematical content left: it substitutes the coupling exponent (low by `coupling_exponent_low`), reads `coeffPower`, `coeffMul`, `coeffScale` through the scoped instances as `monicPower`, `monicMul`, `scalarVector`, and adds the four packet conditions (1 ≤ F, R < q^F, X^D = pU, UV = 1), which are `generator_relation_lt`, `monic_substitution` with `tower_eval_scalar`, and `scalar_unit_inverse`. It cannot be compiled here until the closure of that directory is in the cache.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `jet_exponential_congr`, `tower_source_lift`, `tower_source_lift_scalar`.

## Import the scalar and tower inverse lemmas together

The [tower lemma](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerScalarUnit.lean) on multiples of the zeroth basis vector is now `monic_scalar_unit_inverse`. The [lemma on multiples of the coefficient unit](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarUnits.lean) retains `scalar_unit_inverse`. Both coexist in the same namespace.

## Construct the trace similarity for the selected level prime

[The Gram calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceComplexGram.lean) cancels the two cross terms for any pair of matrices with opposite cross pairings. [Multiplication by the imaginary unit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceImaginaryNorm.lean) is skew-adjoint and preserves the trace form. Thus x + yi acts by a linear similarity of multiplier x² + y². [field_similarity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySimilarity.lean) uses the two coordinates from the existing prime interval theorem and the actual ordinary trace order. The scan still needs to read this matrix, and the motion and global size conditions remain open.

## Remove the similarity input from the ordinary mixed scan

[The parameters](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStoredSimilarity.lean) store the matrix alongside the field tables. Each row reads the same matrix, level and degree. [The motions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) now use this matrix directly. [The ranked table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeRows.lean) separates the common similarity from the remaining row conditions. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) supplies the common proof from the selected prime. It still requires the motion isometries, column and lift data, counts, moment estimates and cost bounds. Neither ordinary determinant bound follows yet.

## The root of f₀ in the tower packet from separability in the residue field

[tower_root_separable](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerSeparable.lean) is the root lift `tower_root` with its hypothesis replaced. `tower_root` assumes two elements u₀, b₀ of the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀) with 1 − f₀′(Y)·u₀ = f₀(Y)·b₀. `tower_separable` constructs them from a sequence of numbers s with f₀′(y)·s(y) = 1 in the residue field k = (ℤ/p)[y]/(f₀): u₀ = s(Y), and the element 1 − f₀′(Y)·s(Y) has zero image in k, so the kernel lift with I = 1 writes it as X·b₀. The hypothesis is one equation in the packet of the field k (degree a, modulus p):

    coeffMul p a r T (packedDeriv p a r T y (succ a) A) (packedEval p a r T y a s) = coeffUnit p a r T.

Conclusions of `tower_root_separable`, for q = p^k and U₀ = u·1 with uv ≡ 1: X^D = pU₀; a reduced W with f₀(W) = 0; an inverse of f₀′(W); W = Y + X·C. `tower_inclusion_separable`: evaluation at W is a coefficient homomorphism from E = (ℤ/q)[w]/(f₀) to 𝒜′. The other hypotheses are facts about numbers (2 ≤ p, 1 ≤ k, F = D·a ≥ 2, 2 ≤ a, 1 + E = D, `lt (succ F) N`, the monic coefficient sequence of f₀, uv ≡ 1).

This uses `coeff_map_packed_deriv` (new): a coefficient homomorphism commutes with `packedDeriv`.

## Exactness of the residue sequence of the tower packet

[tower_residue_power_zero, tower_residue_shift, tower_residue_section](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerResidueExact.lean): the residue map ρ of `tower_residue_hom` kills every multiple of X^I, is unchanged by adding one, and sends b(Y) to the reduced vector of b for every sequence of numbers b of length G = I·a. With `tower_kernel_lift` this is the exact sequence 0 → (X^I) → 𝒜′ → k[X]/(X^I) → 0: ρ is onto and its kernel is exactly (X^I). These statements do not take `rem (pred q) p ≐ pred p`; `tower_residue_parameter` derives it from p ∣ q.

Both modules were elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `coeff_map_packed_deriv`, `coeff_add_reduced_any`, `tower_separable`, `tower_root_separable`, `tower_inclusion_separable`, `tower_residue_parameter`, `tower_residue_power_zero`, `tower_residue_shift`, `tower_residue_section`.

## The embedding of E into the tower packet with hypotheses on numbers only

[tower_inclusion_certificate](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SeparableCertificate.lean) and `tower_root_certificate` are `tower_inclusion_separable` and `tower_root_separable` with the inverse of f₀′ in the residue field replaced by a certificate: two sequences of numbers s, t with

    f₀′ · s ≡ f₀ · t + 1   modulo p,

coefficient by coefficient below degree 2a. In the statement the products are `scalarPolyMul a a (derivativeSequence a A) s` and `scalarPolyMul (succ a) (pred a) A t`, and the constant 1 is `eqb k zero` at index k. `separable_of_certificate` turns the certificate into f₀′(y)·s(y) = 1 in k = (ℤ/p)[y]/(f₀): `packed_deriv_as_eval` reads the derivative as a sequence, `packed_eval_scalarPolyMul` evaluates the two products, `packed_eval_certificate` evaluates the congruence (through `packed_eval_entries`, since evaluation modulo p sees entries modulo p), and f₀(y) = 0 in k.

So for q = p^k and U₀ = u·1, the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pu) has an exact root W of f₀ with W ≡ Y modulo X, and evaluation at W embeds E = (ℤ/q)[w]/(f₀), under these hypotheses and no others: 2 ≤ p, 1 ≤ k, F = D·a ≥ 2, 2 ≤ a, 1 + E = D, `lt (succ F) N`, `lt a N`, the coefficient sequence A of f₀ with A_a = 1 and A_i ≡ 0 modulo q for a < i < N, uv ≡ 1 modulo q, and the certificate. For a given polynomial the certificate is a finite computation (the extended Euclidean algorithm modulo p); the library does not compute it.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `derivative_sequence_at`, `packed_deriv_as_eval`, `packed_eval_certificate`, `separable_of_certificate`, `tower_root_certificate`, `tower_inclusion_certificate`.

## Keep the denominator of the minor at full cell rank

The reference [minorNorm](../../../../grh/Lean/grh/src/New/Spanning/RemainingTerms/BorderedDeterminant.lean) divides the absolute norm of the product determinant by N^h at full cell rank, where h is the field degree. Integrality of the products alone does not imply integrality of the unscaled last rows. In [graph_product_sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGraphSizes.lean) take k = 1 to keep the entire product determinant and multiply the term by N^h. The earlier exact division case takes k = N^h. The [section formula](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceClearedVolume.lean) only requires integrality of the product. The [index inequality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceClearedIndex.lean) carries N^h on the column index and preserves the pairing factor. The orbit calculation still needs to use these formulas.

## Use the full product determinant in the weighted scan

[Weighted sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedSizes.lean) and the weighted lift use the integral upper rows and the integral scaled lower rows. The column index and the term both carry N^h. This removes an extra divisibility requirement on the minor. The diagonal scan still needs the matching convention. The ordinary orbit theorem still requires row and counting hypotheses.

## Use one normalization on both ordinary masks

[The diagonal calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagonalCharts.lean) now uses the same weighted lifts as the mixed one. The index certificates on the original rows pass through the two changes of basis using [diagonal_of_lifts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDiagramDiagonal.lean). A term selected by both masks can use the full determinant and the same cleared term and column index. The [orbit estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) still assumes the diagonal chart data and the actual row and counting estimates.

## Units of the tower packet

[tower_unit_lift](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerUnitLift.lean): an element c of the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pu), q = p^k, is a unit as soon as its image in the residue field k = (ℤ/p)[y]/(f₀) is one. Given w with ρ(c)·ρ(w) = 1 in k (ρ the residue map with I = 1), `tower_unit_defect` writes 1 − c·w = X·b by the kernel lift, and the inverse of c is w·(1 + n + ⋯ + n^(Dk−1)) with n = X·b, a finite sum because X^(Dk) = (pu)^k = 0 (`coeff_parameter_nilpotent`). `tower_separable` is the case c = f₀′(Y). This is the unit lifting that an unramified unit outside the prime field needs (the element b_π of the ramified quadratic case): its inverse in 𝒜′ follows from an inverse of its residue.

The general step is [unit_lift](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/UnitLift.lean), for any monic packet: if c·w = 1 − n and n^t = 0, then c·(w·`geometric` n t) = 1. `unit_lift_scaled` is the case n = p·h with q ∣ p^k, an element that is a unit modulo p.

The four lemmas on sums with no normalization hypothesis (`coeff_add_one_scaled`, `coeff_zero_add_any`, `coeff_add_reduced_any`, `coeff_add_inverse_any`) are now in [SumNormalization](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SumNormalization.lean); they were in the tower modules.

Both new modules were elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `unit_lift`, `defect_of_difference`, `scaled_nilpotent`, `unit_lift_scaled`, `tower_unit_defect`, `tower_unit_lift`, and `propext`, `Quot.sound` for `unit_reduced`.

## Compute the diagonal chart from the selected similarity

[The diagonal lattice calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeDiagonal.lean) derives the weighted checks for a common plane chart with two transported matrices. [The ordinary orbit estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now inserts the computed similarity in both lists. Each pair still needs the transport and both matrices with the required motion and index properties. The charts and metrics are computed from those data, and neither mask assumes its own trace similarity.

## Units modulo p, and the embedding of E as a lift of the residue field

[packet_unit_lift](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/PacketUnitLift.lean), for any monic packet (q, F, R, S) with p ∣ q and q ∣ p^k: if the reductions of c and w modulo p (`projectBody`, the coefficient homomorphism `full_hom` to the packet (p, F, R′, t)) satisfy ρ(c)·ρ(w) = 1, then c is a unit with inverse w·(1 + n + ⋯ + n^(k−1)), n = p·h, where h is the coordinatewise quotient by p of 1 − c·w. The step that produces h is `vector_multiple_of_residue_zero`: a reduced vector that vanishes modulo p is p times `quotientVector p F` of it. This is the unramified direction of unit lifting (nilpotent p); `tower_unit_lift` is the ramified one (nilpotent X). Applied to E = (ℤ/q)[w]/(f₀) it inverts an unramified unit from an inverse of its residue in k.

[tower_root_residue, tower_inclusion_residue](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerRootResidue.lean): the exact root W of f₀ in the tower packet (from `tower_root_separable`) has residue y in k = (ℤ/p)[y]/(f₀), because W = Y + X·C and the residue of X is zero (`tower_residue_shift`); hence the residue of e(W) is the reduced vector of e modulo p for every sequence e of length a. The composite E → 𝒜′ → k of `tower_inclusion_separable` with the residue map is the reduction of coefficients modulo p.

Both modules were elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `vector_multiple_of_residue_zero`, `packet_unit_lift`, `tower_root_residue`, `tower_inclusion_residue`.

## Derive both integrality tests from integral columns

The [last coordinate of the plane change](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceClearedPlane.lean) has numerator x + Ny independently of the similarity. [integral_products](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceIntegralCoordinates.lean) proves the two integrality conclusions used by the frame determinant for any integral column matrix. It remains to relate the inverse chart columns to the transported lattice.

## Identify the selected columns of the inverse chart

[plane_seed](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneSeed.lean) proves that the seed of the chart is the fixed inclusion of the dual and negative coordinates. [transported_products](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneTransport.lean) deduces the two projected integrality tests from the preimage of that one matrix under the transport and the integral inverse of the frame lift. This works even if the transport inverse has denominators on other columns. The row program still needs to apply it to both lifts.

## The inverse of a unit U₀ that is not a scalar

[tower_parameter_unit](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerParameterUnit.lean) removes the last hypothesis of the kernel lift that was a statement about the tower packet. The kernel lift and its forms for jets and words take an inverse V of the vector U₀ of the relation f₀(Y)^D = pU₀. For a scalar U₀ = u·1 this was `monic_scalar_unit_inverse`. For any U₀, with q = p^k: if w₀ is a vector whose residue in k = (ℤ/p)[y]/(f₀) is inverse to the residue of U₀, then

    U₀ · ((w₀·G) · (1 + n + ⋯ + n^(k−1))) = 1,

with G = 1 + m + ⋯ + m^(D−1), m = t(Y)·X, n = p·(h(Y)·G + t(Y)^D·U₀), and t, h the sequences of `residue_kernel` for 1 − U₀·w₀ and g = f₀.

The kernel lift cannot produce this, since it assumes V. The proof uses `residue_kernel`, which needs no V and gives 1 − U₀·w₀ = t(Y)·X + p·h(Y); then m^D = t(Y)^D·X^D = p·t(Y)^D·U₀ by the relation itself, and [unit_lift_two_step](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/UnitLiftTwoStep.lean) inverts: a unit modulo an ideal (m, p), with m^D in (p) and q ∣ p^k, is a unit. That lemma removes the defect in two geometric sums and uses no binomial expansion; it rests on `coeff_add_cancel_left` and `geometric_partial` of [SumCancellation](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SumCancellation.lean).

So for the unit U ∈ E^× of the trace calculation, which is in general not a scalar, the hypotheses of `tower_word_residual` reduce to an inverse of its residue in the residue field.

The three modules were elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `coeff_add_one_scaled_right`, `coeff_add_cancel_left`, `geometric_partial`, `unit_lift_two_step`, `tower_parameter_unit`.

## Use one preimage for both lifts on each ordinary pair

The [lattice data](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) use the integral preimage of the fixed columns once per pair. The [motion proof](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSimilarityTests.lean) derives nonsingularity from the trace order and the isometry. Both masks now obtain all four projected integrality statements from the shared preimage and the inverses already required by the common reduction. The transport still needs to realize that preimage. Neither the rank lower bound nor the estimates for the actual family follow from the projection result alone.

## Construct the common transport so its preimage is automatic

Use a positive block with a correction into the negative coordinate, acting by the identity on the remaining coordinates. [extension_preimage](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneExtension.lean) proves the required integrality from nonsingularity. The isometry of the motion gives nonsingularity of its factors. [Both scans](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now build this transport and require no preimage or projected integrality tests. The blocks still have to be supplied with the lift, action, and span properties.

## Compute the correction in the negative coordinate

In plane coordinates the last row is [R followed by the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneCorrection.lean). Adding (R − RA)x to y preserves Rx + y when x changes to Ax. [positive_linear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePositiveAction.lean) proves field linearity of the extended change and both scans now compute it from A. Linearity is checked on the positive block and individual lifts. The isometry condition and the actual construction of those inputs remain open.

## The rows of an element of the tower packet: the two-level array with Y-digits

[packet_adic_rows](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ScalarAdicExpansion.lean): for a monic packet (q, F, R, S) with F = a·D and a monic scalar polynomial g of degree a, every element c satisfies

    coeffScale q F one c = towerEval q F R S g(Y) D rows,   rows_j = d_j(Y),

that is c = Σ_{j<D} g(Y)^j · d_j(Y), where the digits d_j = `adicDigits q S₂ N g a c D j` are sequences of numbers of length a computed from c. For the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀) with g = f₀ this is the expansion of an element in the basis Y^i·X^j, i < a, j < D, X = f₀(Y): the two-level array at address i + a·j, with digits in Y. `towerEval` at the parameter is the reading used by `TowerProduct.tower_eval_mul`, `TowerResidue.tower_residue_mul` and `TowerKernel.tower_kernel`, whose hypothesis was a list of rows in a packet that contains X; `packet_adic_rows` supplies the rows of an arbitrary element.

The general statement is `scalar_adic_expansion`: c(X′) = Σ_{j<D} g(X′)^j · d_j(X′) at every element X′ of every monic packet of modulus q. The digits are those of `polyAdicPrefix` (the g-adic expansion of polynomial jets) over the dual numbers (ℤ/q)[ε]/(ε²), transported along evaluation at ε = 0, so they are sequences of numbers; the proof is an induction on the number of terms (`scalar_adic_step`, `scalar_adic_prefix`) with `poly_adic_complete` at the end.

Not proved here: uniqueness of the digits, and the description of the residue map and of multiplication by X on the rows (the carry X^D = pU₀). The digits are in Y, not in the root W of f₀; the basis W^i·X^j of the E-module structure is a different array.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `adic_rows_at`, `scalar_image_eval_monic`, `scalar_image_eval_trunc`, `scalar_adic_step`, `scalar_adic_prefix`, `scalar_adic_expansion`, `packet_adic_rows`. `PolyAdicExpansion` was compiled into my cache for the import.

## The residue map on the rows of an element

[tower_residue_rows, tower_residue_row_at](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerRows.lean): for c = Σ_{j<D} X^j·d_j(Y) in the tower packet (`packet_adic_rows`), the residue in (ℤ/p)[y]/(f₀(y)^I) is

    Σ_{j<I} f₀(y)^j · d_j(y),

`towerEval` at f₀(y) of the first I rows, each the digit d_j evaluated at y, that is read modulo p. In the two-level array at address i + a·j the residue map drops the rows j ≥ I and reduces the digits modulo p. The rows beyond I drop because f₀(y)^I = 0 (`tower_eval_nilpotent`), and the map passes through the tower evaluation by `coeff_map_tower_eval`, a statement for every coefficient homomorphism that the row modules did not have. This joins the residue map on elements (`tower_residue_hom`) to the residue on rows (`TowerResidue.towerResidue`, which is `jetMap` of the first I rows).

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for `coeff_map_tower_eval`, `tower_eval_nilpotent`, `tower_residue_rows`, `tower_residue_row_at`.

## Compute the frame reductions from the source basis matrices

[FrameInputs.reductions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceLifts.lean) derives the two isometries from integral basis lifts into the pullback metric. One equality of residue codes supplies the common reduction and the exact matrix quotients. The [ordinary orbit estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) takes the two source matrices and no longer needs an independent representative or increments. It still requires actual basis lifts in one residue class, the projection and span equations, cost and counting estimates.

## Recover both integral inverses from the positive block

For nonsingular W, if (AX)ᵀ W (AX) = W and |det A| = 1 then |det X| = 1. [basis_of_transport](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportBasis.lean) obtains an integral inverse for integral X by the adjugate formula. The extension of A preserves its determinant. [The two scans](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) now use one volume condition on the positive block. They still need integral matrices for the two form equations in the same residue class and the volume proof for the chosen block.

## Test rank and nonvanishing on the original matrices

The extended positive action fixes the inclusion columns. [source_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceColumns.lean) computes both isotropic blocks using the inverse of the original matrix alone. Clearing the negative projection gives the two blocks I and N times I. [source_products](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceProducts.lean) then computes the product matrix without the similarity or the extended motion. [Both scans](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSimilarityTests.lean) test the span and determinant on these matrices. The proof still needs the span coordinates, nonvanishing and enough pairs satisfying the estimates.

## Read the two cut sizes from the original basis matrix

The determinant is in normal form. [determinant_code_eq](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCongruence.lean) upgrades rational matrix equality to equality of the determinant codes. This works for the full product and for the coupled matrix with its trace adjoint, before taking the integer square root. [lift_of_product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceSizes.lean) applies these identities to the lift equations. The two scans now compute the minor and the term from the same source product used for nonvanishing. They retain the common clearing factor and the action, span and projection requirements.

## Use the two isotropic blocks as the actual frame generators

The torsion lattice in the reference proof is generated by the original isotropic columns and their images. [LatticeInputs.frames](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) installs these columns directly for each source matrix. The forward transition uses the second pair and the reverse transition uses the first. Both have width twice the isotropic dimension and identity coordinates, so the [rank upper bound and span equation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSimilarityTests.lean) are automatic. This does not set the torsion index to one. It remains the index in the saturation of the actual pair. The joint projection equations for these generators and the global rank and cost estimates remain open.

## Compute the cut index from the level alone

[weighted_pair_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceRank.lean) derives full column rank from the nonzero product determinant. It uses the independence of the stacked target rows and the expression for the constraints as a metric transpose. [identity_column_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCoordinateIndex.lean) then uses a square integral projection with integral section to show that the coordinate index is one. Both [motion tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSimilarityTests.lean) now ask for the fixed cut index N^h. The torsion cost of the frame and the rank estimate across many translates are separate and remain in the problem.

## Supply both cut indices for every retained row

[fixed_indices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFixedIndices.lean) stores N^(2f) once with the input to the individual term programs and reads it back for both members of every pair. The [ordinary orbit estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) uses this common input for the mixed and diagonal scans as well as the individual norm checks. Neither scan asks for an index equation in the local geometry. The term and minor fields still need to agree with the numerical invariants calculated from the original source matrices.

## Compute the column images used by both frame transitions

For the standard block S the pair has columns S and X⁻¹S. The [source image calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceImages.lean) proves integrality from the integral inverse and shows that PX sends the second block to PS. The [joint equations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJoint.lean) use PS = 0 once for both frames. They require target expansions only on the first blocks. Initial inclusions are computed from integral coordinates in S, and their coordinates on the second block are zero. The first block tests, the common projection and the divided difference equations remain to be supplied.

## Construct the common projection with the required kernel

[projection_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceKernel.lean) computes the image of the full inclusion matrix under a projection with a zero final block. It is zero on the standard isotropic part and agrees with the supplied negative block on the last columns. [joint_of_maps](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJoint.lean) no longer takes the kernel condition as an input. The three remaining blocks must realize the two side maps and target equations.

## Compute the integral coordinates of both projected frames

[padded_image](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPaddedImage.lean) extends an integral section and its coordinate map by zero to the prescribed generator width. Both transitions now compute the expansion data from these maps. Each projection still needs the rank bound and equality to its prescribed target, and each transition needs the two corrected image equations.

## Solve for the correction and the image coordinates together

The [matrix decomposition](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixDecomposition.lean) gives a necessary and sufficient image test for M = BW + KT in iPRA. The selected columns yield an [inner inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInnerInverse.lean) without a rank hypothesis. For M = QA and T = FA this gives a single correction K making (Q − KF)A take values in the image of B. Applying this test to both blocks of the frame transition still requires a common choice of A and verification of the test.

## Eliminate the ten transition matrices from the ordinary orbit inputs

[FrameMaps.computed](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceCorrection.lean) solves both equations of one transition using a [shared correction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalJointCorrection.lean). The first block uses the inclusion, and the second is restricted to the common kernel of the difference and the selected forms. Any solution passes the new test by `fits_of_tests`. Both directions in the mixed and diagonal scans now compute the five matrices from the row. The quotient must still carry the kernel of the projected family into the opposite frame span, and the projected generators must still agree with their targets.

## Reconstruct linear and symmetric corrections from restricted identities

[adjust](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelAgreement.lean) recovers the difference of two maps as KQ when they agree on the kernel of Q. For symmetric forms the corresponding difference is QᵀL + LᵀQ by [extend](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGramKernelCorrection.lean). Both converse implications hold. The construction works for arbitrary constraint rank and does not require positive definiteness. The actual restricted identities on the two trace lifts still need to be established.

## Recover the eight lift corrections from restricted identities

[recover_lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLiftResidual.lean) reconstructs the test, image, metric and projection equations on a single lift from restrictions to two kernels. The converse holds by `restrict_lift`. [recover_motion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMotionResidual.lean) uses the already required symmetry of the two metrics. Both directions in both scans compute their multipliers. The integral test and projection representatives and the equalities on the constrained columns remain to be constructed.

## Construct the moving test rows before the kernel splitting

[transported_negative](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceNegativeTransport.lean) proves that the positive extension fixes the negative row, so the same level clears its denominators on both exchanged matrices. The [graph equation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceNegativeTests.lean) identifies these two integral rows with the selected forms modulo the original constraints. [restricted_test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTestRestriction.lean) gives the first two lift checks when the stored rows are these computed values. The remaining comparisons use the smaller common kernel.

## Install the computed test values in both ordinary tables

[graph_of_geometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGeometryGraph.lean) uses the nonzero product to obtain the inverse and kernel equations of the weighted section before the lift tests. [read_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStoredTests.lean) identifies both stored test matrices at every selected row. The [ordinary orbit calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now overwrites the two R fields in each diagram and derives integrality and the first kernel comparison. The projection representative W and the comparisons on the common kernel are still required.

## Compare the projection once on the original middle space

On the intersection of the constraints and the selected tests, [both negative coordinates vanish](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCommonNegative.lean). Thus the exchanged map agrees there with the original middle map. [restrict_projection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCommonProjection.lean) transports the metric and projection equations on the kernel of the original negative coordinate to either lift. Both scans use the left projection W on the two lifts. This sufficient condition asks for a shared integral representative and comparison on the full original kernel. Each lift still needs its own level image equality.

## Give an integral projection on the original negative kernel

The [plane calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelRows.lean) gives x/N = −y whenever the last row x/N + y vanishes. Thus one can retain the unchanged positive coordinates and −y. [retain_on_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelChart.lean) proves integrality and factors the whole original chart on any columns killed by the negative coordinate. The inclusion applies P to the last retained coordinate and appends zero. The metric and left inverse must still be matched to this inclusion.

## Construct the metric and left inverse for the retained rows

[include_metric](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelMetric.lean) gives the retained form with final scalar N. Positivity makes the positive block of the inclusion nonsingular. [retract_positive](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelInverse.lean) inverts that block over the field and ignores the final ambient coordinate. [compute_projection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelProjection.lean) now proves all three shared projection conditions from the chart, dimensions and trace similarity. This does not give the level images or the estimates on the resulting family.

## Use the computed projection in both ordinary scans

[withTests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStoredTests.lean) now stores the retained rows, form and block count. [LatticeInputs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJoint.lean) no longer supplies the retraction. [weighted_data](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) derives the shared projection and five conditions on the form, metric and retraction from the field data and similarity. Both scans in [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) use this construction. The integral embedding into the ambient lattice, the image and transition tests, and the family and cost bounds are still inputs.

## Embed the retained coordinates integrally

The [section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelSection.lean) sends (u,v) to (u,Nv,−v,0). [insert_chart](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelEmbedding.lean) proves integrality, recovery by the retained rows, vanishing of the negative coordinate and agreement with the positive inclusion at the dimensions of the original chart. Matching the projected images and the level conditions still requires a choice of frame data.

## Use the integral section in the two frame transitions

[Both transitions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJoint.lean) now compute the embedding from the positive rank and the level. [The common calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) supplies the rank and number of blocks. The caller supplies just three row blocks in LatticeInputs. The actual images, generator widths and compatibility of each transition with its frame span remain to be checked.

## Take the chart constraint as the frame projection

The [first hyperbolic coordinate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceConstraintProjection.lean) vanishes on the standard columns and is fixed under the common transport. [latticeFrames](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJoint.lean) uses this choice in both directions, and the stored diagram fixes the target width. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) no longer takes LatticeInputs. This specializes the sufficient condition. The selected family must still realize the prescribed images, transition tests and prices for this projection.

## Compute the positive and generator images for both motions

[computed_images](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameImages.lean) uses the same projected matrix on the integral embedding and the chosen frame generators. The [row program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStoredTests.lean) takes the width after the rank limit, so its generator matrix agrees with the one used in the transitions. [joint_of_maps](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJoint.lean) only needs the two rank bounds and two transition tests from the joint maps. This leaves the level image equations on the restricted kernels open.

## Identify the error after reinserting the retained coordinates

[recover_middle](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMiddleRecovery.lean) recovers every middle column satisfying x + Ny = 0. [cancel_dual](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceDualColumns.lean) identifies the contribution of the signed standard columns S. If both the first hyperbolic row and the negative coordinate kill X, [kernel_decomposition](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceKernelDecomposition.lean) gives E W X = X + S D X for section E, retained projection W and dual row D. This identifies which coordinates must enter the level comparison.

## Compute the integral coefficients of the projected frame

[read_generators and level_coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLevelCoordinates.lean) project the kernel decomposition by F. The matrix L is the integral map expressing F S in the chosen generators Y, composed with the final hyperbolic row. [common_coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMotionCoordinates.lean) proves G W K = Y L K when the test rows agree on the frame constraints and the generator rank fits. It removes the positive transport using the fixed constraint. The current levelImage test reads the first coordinates of K. Using L K in their place still requires a change in the presentation of the lift.

## Read a prescribed integral map in the first block of a larger presentation

[graph_zero and read_graph](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGraphKernel.lean) pass between Q v = 0 and the equations x = L v, Q v = 0 in two blocks. [pad_test and leading_block](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGraphAgreement.lean) transport the test and the level equation to this presentation, so the latter now reads Y x. This requires no invertibility of L. The larger presentation still has to be used in the integral cuts and their comparison.

## Derive the restricted equations on the graph lift

[pad_projection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphProjection.lean) preserves the integral projection, metric and retraction on the tested kernel. [graph_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphLift.lean) lifts integral columns V to (L V, V) with unchanged image. For a weighted motion with the computed rows, [graph_motion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphMotion.lean) obtains integrality of L and all restricted equations from the shared projection, the action and geometry, and the rank bound on the standard image. It needs no separate levelImage hypothesis for this presentation. The mixed and diagonal scans still use the earlier presentation. They must take the new cuts and project their lifts back to the original lattice.

## Return the graph lift to the original comparison space

[drop_graph](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphTail.lean) keeps the lower block of the tail lift. It is integral, lies in the original kernel and has the prescribed last columns as image. [frame_of_similarity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSimilarityTests.lean) separates the weighted frame, action graph, cleared index and product equality from the choice of presentation. The original weighted scan remains a consequence.

## Keep the same volume bound on both graph lifts

[graph_volume](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphVolume.lean) applies the original weighted estimate to the enlarged integral columns. Only the first width enters the rank bound. [graph_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphChecks.lean) and [graph_lifts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphDiagram.lean) recover the two sides from the frame, size and correction identities. [read_install_graphs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphRead.lean) reads both stored graph presentations at the selected row. This still requires the joint data and the mixed or diagonal comparison.

## Compare graph cuts with different generator counts

[graph_of_source](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphSource.lean) computes the lift corrections from the original determinant, action, term, minor, the projected rank bound and the common frame data. [ranked_of_graphs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphRank.lean) compares the two projected tails. [graph_comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphComparison.lean) supplies the difference identity in the original common space. Together they prove [graph_ranked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphMixed.lean) for one mixed entry under the graph data, order and off-diagonal hypotheses.

## Eliminate the separate level comparisons from both ordinary scans

[graph_data](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) uses the two rank bounds already in the joint equations to obtain both level comparisons. [The mixed table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeRows.lean) and [the diagonal table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeDiagonal.lean) now run the graph program. [EntryIndex.check_graph](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceGraphIndex.lean) pads either form of the index certificate, so the diagonal inputs remain checks on the original rows. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) uses these new tables. The actual motions, their source tests, projected ranks, transition conditions and global cost estimates remain to be established.

## Reduce the transition test to a common representative

[compatible_of_displacement](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTransitionImage.lean) removes the positive modulus in the rational image test. [joint_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalJointKernel.lean) writes the restricted columns W as S L + E O Z with F W = 0 and the stacked difference and tests killing Z. For source matrices X and Y, it suffices to find B with W − B and Y B − X W both in the span of S. The [displacement identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTransitionBridge.lean) then puts W − Y⁻¹ X W in the span of S and Y⁻¹ S. [fits_of_lifts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceTransitionRepresentative.lean) gives the required transition test under this hypothesis. Producing B for the actual motions is open.

## Keep the negative coordinate in the frame projection

[fixed_joint and joint_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceJointProjection.lean) show that adjoining the negative row to the constraint preserves both the positive transport identity and vanishing on the standard columns. [joint_coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceJointCoordinates.lean) proves the level comparison with this projection when there are at least as many generator slots as standard columns. The ordinary scans still use the constraint alone. The larger projection is an alternative for the transition argument, subject to the available width.

## Lift the common columns through a weighted frame

[section_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGraphColumns.lean) lifts Z by the normalized section of a graph and evaluates both projections on the lift. [read_section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionColumns.lean) supplies B in the constraint kernel with projected columns Z and reversed columns U Z using the weighted graph and volume. The comparison modulo the standard columns still needs the two negative coordinates and the restriction on the other motion.

## Read the first action on a lift through the second frame

[common_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCommonTests.lean) gives U Z = V Z and both scaled reader equations. [section_read](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionRead.lean) recovers the original coordinates from the two exchanged projections. [common_section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCommonSection.lean) constructs B through the second frame alone, with original coordinates Z before the motion and U Z afterwards. The remaining comparison must place both differences in the standard span.

## Recover the representative modulo the standard columns

[reads_representative](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceReadRepresentative.lean) computes the difference between an embedded original coordinate and any tested lift as standard columns times its dual coordinate. Applying add_representative gives the first displacement of the transition. Applying compare_representatives to the outputs still requires the original coordinates of the first moved column.

## Read the original coordinates of the first moved column

[reads_standard](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStandardRead.lean) transfers the original coordinates from the second lift to any column differing by a standard combination. [read_motion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceReadMotion.lean) then computes the original coordinates of its image from the first action when both the constraint and the negative row vanish there. This is automatic on the kernel of the joint projection after the motion. The comparison must still remove the common transport.

## Recover both displacements for the joint projection

[extension_standard and remove_transport](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceUntransport.lean) show that the common change fixes the signed standard columns and cancels from a standard displacement. [read_displacements](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceReadDisplacements.lean) obtains both required differences from the second frame read. It uses the kernel of the projection retaining the negative row. The ordinary scans still project only to the constraint.

## Solve the transition image test in either direction

[joint_transition](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceJointTransition.lean) applies the representative construction to the actual kernel in FrameMaps.fits. The two actions can be in either order in the difference row, so the same lemma serves both directions. It uses the source action, both weighted graphs and the target volume. The ordinary scans still have to adopt the joint projection and meet its generator bounds.

## Eliminate both transition tests from the ordinary scans

[frame_transitions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameTransitions.lean) uses the two sections in the opposite directions. [joint_of_ranks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeTransitions.lean) applies this to the stored pair. The [source tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean) now require two rank bounds in place of the earlier two ranks and two transition tests. The ranks are taken after retaining the negative coordinate as well as the constraint. [joint_coordinates_of_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceJointCoordinates.lean) uses those same bounds for the level comparisons. [Both ordinary scans](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) use this projection. The bounds with the extra row must be verified for the actual motion family.

## Compute both generator counts and compare directly to the cell ranks

[imageCount and read_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStoredTests.lean) set the two requested generator counts to the ranks of the projected standard columns and identify these values after row substitution. [ranks_of_cells](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJoint.lean) proves that if each image meets the cell allowance then neither truncation loses any generators. [cell_ranks_of_blocks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellWidths.lean) supplies both bounds when the hyperbolic pair count fits both cell ranks. The mixed and diagonal scans use the image bounds and no longer depend on a choice of requested width. It remains to construct motions satisfying the source tests and allowances together.

## Distinguish an intersection from its reduced presentation

The reference [orthogonal lift](../../../../grh/Lean/grh/src/New/Spanning/RemainingTerms/OrthogonalLifts.lean) uses common isotropic columns with arbitrary trailing coordinates. [rank_of_kernel_tail](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTailRank.lean) factors an image through its initial columns when the remaining coordinates are free in the kernel. [image_of_intersection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceIntersection.lean) applies this to the joint projection. In contrast, [disjoint_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFullColumnKernel.lean) and [source_disjoint](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceIntersection.lean) show that the full-rank source pair has trivial intersection. The existing [weighted_pair_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceRank.lean) obtains full rank from the nonsingular product and the frame geometry. Thus the intersection criterion belongs before reduction. A construction for lower cells needs to remove the common directions and account for the effect on indices and products.

## Compute the determinant contributed by a common block

[determinant_of_last](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalBorderedColumns.lean) uses a unit shear to factor the determinant from a prescribed last column block. Neither diagonal block needs to be invertible. [magnitude_of_isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderedIsometry.lean) gives the integral determinant magnitude as the initial magnitude times N^h when the last block acts by N times an isometry. For lower cells this will be applied after omitting the common isotropic columns and rows.

## Restrict both rows and columns before computing the determinant

[restrict_last and restrict_leading](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBorderRestriction.lean) extend any rectangular change of coordinates by the identity on the final block. [subframe_magnitude](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRestrictedMinor.lean) computes the absolute determinant on the first j and last h coordinates from the j-square leading minor of the original integral matrix. The shared final columns currently require zero coefficients on the omitted k coordinates.

## Remove the support condition on shared columns

[adjust_middle](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelColumns.lean) eliminates any middle coordinates using kernel columns with identity middle block and vanishing last block. [shared_reduction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedFrameProducts.lean) derives those kernel columns from a shared isotropic family. A second shared family with final block I on the moving side now gives the cleared equation with the negative scale on the reference side.

## Evaluate both minor conventions from shared frame columns

[shared_minor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedSubframe.lean) proves the subframe formula for a frame product with an isotropic intersection covering the omitted coordinates and shared final columns whose last coefficient preserves a nonsingular metric. [reduced_minors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSubframeNormalization.lean) proves nonvanishing and evaluates both productMinor and frameMinor for any representative of that subframe when the initial minor is nonzero. This is the lower-cell determinant calculation in [BorderedDeterminant](../../../../grh/Lean/grh/src/New/Spanning/RemainingTerms/BorderedDeterminant.lean) under the indicated frame hypotheses. Constructing a reduced motion with that product, matching the term and accounting for the two lattice indices remain open.

## Show that the retained term vanishes in a lower cell

[coupled_zero](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCoupledKernel.lean) constructs a split kernel of a coupled matrix from two compatible image equations. [shared_term](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedFrameTerm.lean) clears the omitted coordinates on each side independently and supplies these equations for the two retained frame products. It needs a positive final width, shared isotropic columns in both directions, and a shared final family. The isometry and integrality needed for the minor are unnecessary here. It remains to realize both products as the source product and its adjoint on a reduced motion, and to compare the indices.

## Apply the retained minor and zero term to the ordinary source tests

[source_of_lower_cell](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLowerCell.lean) proves the exact sourceTests used on either side of [latticeDataAt](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeMotions.lean). The input cut has zero term and minor N^h times the original leading magnitude. The action, shared columns, initial nonvanishing, isometry, integrality and the identification of the reduced product and its adjoint are hypotheses. The construction of the reduced motion and its index comparison are still needed.

## Split the retained index at an intermediate lattice

[coordinate_magnitude](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameBasisChange.lean) compares two split integral bases using mutually inverse transition matrices. [index_of_selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameIndexProduct.lean) factors the index of independent integral columns B = P Q in their saturation into the index of P in its saturation and the index of B in P. The columns of P may be redundant. This supplies the first separation needed for the retracted isotropic lists. The two row indices still need to be compared with the column selection factor.

## Read a column index with independent tests

[column_index_read](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalColumnIndexReader.lean) permits a rational map on the ambient space whose restriction to the generating columns is integral with an integral section. If the image rank is at most the number of tests, that bound is tight and the resulting determinant computes the exact column index. [directSum_section and directSum_magnitude](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalImageDirectSum.lean) combine two rectangular sections and multiply the two determinant magnitudes.

## Obtain both row indices from the two families together

[separated_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSeparatedIndex.lean) evaluates the index of a block selection if a rational map takes the full family to two diagonal blocks of the corresponding ranks. [separated_span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSeparatedRanks.lean) derives the ranks from left inverses on the two selected images and a rational spanning relation. In this situation the retained index equals the saturation index of the full family times both row indices. This combines the two image tests in [OrthogonalLifts](../../../../grh/Lean/grh/src/New/Spanning/RemainingTerms/OrthogonalLifts.lean). Application still requires the row maps, retained minors, span and the comparison of saturation before and after retraction.

## Factor the index of the projected isotropic lists

[read_lists](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameProductRows.lean) applies the opposite product maps to the signed columns of the two original frames. [read_minor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMinorReader.lean) constructs left inverses from the leading minors. [retained_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsotropicListIndex.lean) now gives full rank and the exact three factors for the retained lists after a projection that preserves both maps. The span after projection, the comparison of saturation indices and a choice of integral retraction are still required.

## Construct an integral projection that clears both lists

[project_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSaturationProjection.lean) forms the integral basis and integral reader of the saturation of a rational family, then subtracts that component. The projection kills the full family even with dependent generators. [recover_lists](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTailSelection.lean) reconstructs both lists from the initial columns if their two prescribed tails are in the kernel.

## Compute the projection from both sets of shared columns

[shared_zero](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedListProjection.lean) proves that the two frame products vanish on the prescribed isotropic tails. [shared_list_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedListIndex.lean) builds the projection from their saturated span. It derives the spanning relation, the full rank of the retained lists and their exact index in terms of the two original row indices and the saturation index after projection. The remaining comparison must relate the latter index to the original torsion index.

## Read the saturation index from a split presentation

[join_section and join_reader](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitExtension.lean) combine two rectangular splittings when one cross product vanishes. [presentation_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIndexPresentation.lean) computes the rank and index of K A J for an integral split injection K, an integral split surjection J and a nonsingular integral square matrix A. This allows a common summand to contribute an identity block to A.

## Preserve the saturation index under removal of a split summand

[joined_split and joined_recover](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitProjection.lean) combine the removed coordinates with those of the projected image. [removal_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRemovalIndex.lean) proves that for integral L, U, R, Q with R U = I and L Q = U, the projection L − U R L has the same saturation index as L and loses precisely the width of U in rank. For the paired lists we still need integral lifts of the saturated shared columns.

## Recover the original torsion factor for the retained lists

[project_span_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSaturatedSpan.lean) constructs integral lifts when the rational family is in the span of the first block and that block has an integral left inverse. [original_list_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedListTorsion.lean) applies this to both shared tails. The retained index now equals the original saturation index times the two leading row indices. The application to actual motions still needs the frame hypotheses and the identification of the retained data with the reduced motion.

## Compute the retained index in source coordinates

[standard_section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceStandardSection.lean) reads the final hyperbolic coordinate with the opposite sign. [inclusion_frame](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceInclusionFrame.lean) proves all three frame equations directly. [source_torsion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceTorsion.lean) applies these facts to the standard frame and its pullback. This gives the original sourcePair index factor for a nonsingular motion with integral inverse, given the dimensions, shared tails and nonzero leading minors. The identification of the retained lists with a reduced motion remains open.

## Determine the dimension removed from the two isotropic lists

[kernel_tail](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTailKernel.lean) recovers all kernel vectors from their final coordinates if the initial columns have a left inverse. [kernel_span_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalKernelSpanRank.lean) allows a list of additional generators. [shared_rank and shared_basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedListRank.lean) show that the two families of k shared columns together have rank k, and give an integral split basis of that width annihilated by both product maps. Only one leading minor needs to be nonsingular.

## Preserve the bordered and reduced Gram matrices

[remove_cross](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRemovalGram.lean) permits independent changes by isotropic columns in each argument. [remove_bordered and remove_reduced](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRemovalBorder.lean) show that for a symmetric ambient form both matrices used in the bordered determinant comparison are unchanged on removal of the common isotropic columns. The comparison still needs the extra pair of blocks accounting for the lost dimensions.

## Stabilize a matrix border by a dual pair

[det_wide_gram_matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalJacobi.lean) extends the scalar stabilization argument to the [arbitrary matrix border](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderForm.lean) needed for a trace form. The scalar statement follows by specialization. [stabilized_abs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalStabilizedBorder.lean) eliminates the sign of the permutation, so adjoining the dual pair has no cost in the absolute determinant.

## Allow rational dual columns in the stabilized pairing

[dual_reader and stabilized_perp](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalReaderDual.lean) use the inverse of the ambient metric on the transpose of the reader. [stabilized_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalStabilizedRows.lean) puts the reader first by a permutation. [stabilized_pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalStabilizedPairing.lean) then computes the absolute determinant against the common columns followed by any section. It equals the pairing of the common and retained columns with that section. No integrality of the inverse metric is required, which matters for trace forms.

## Compute the exact discriminant after retraction

[index_identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJacobiIndex.lean) clears one border factor. [ambient_product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderAmbient.lean) and [border_identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderBound.lean) keep the ambient determinant. [retracted_identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRetractedIdentity.lean) applies these results after adjoining the dual columns. With absolute ambient, border, original bordered and pairing determinants e, w, f and i, the smaller determinant D satisfies i² w |D| = f e. The integral completion and the evaluation of the smaller pairing remain inputs.

## Complete an integral section with the border in the middle

[rest_basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSplitCompletion.lean) selects a basis of the complementary kernel while keeping a prescribed section and reader. [complete_section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderCompletion.lean) inserts the pure border between the section and the kernel and constructs both the integral matrix and its inverse. The application must choose the section so that the kernel obeys the two orthogonality conditions.

## Compute the complement in the retracted Jacobi identity

[joint_completion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJointComplement.lean) combines the integral retraction with the pairing rows. [completed_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRetractedJacobi.lean) constructs the integral complement and proves both orthogonality relations and the determinant identity. It uses the section determinant of the common and retained columns. The trace application still needs its positive value, the original bordered determinant and the concrete orthogonality data.

## Derive nonvanishing from the original bordered determinant

[border_reader](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderReader.lean) recovers the first columns by inverting the bordered matrix. [integral_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRetractedSection.lean) applies this after removing the common columns. For an integral ambient metric and integral retained columns, it computes the section index and proves its positivity from the original determinant assumptions. The application still needs a quantitative lower bound on this index, including the lattice and trace factors.

## Separate the retained lattice index in the section determinant

[adjoin_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRemovalIndex.lean) preserves the saturation index on adjoining an integral summand split off by a reader that kills the retained columns. [joined_section_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSectionIndex.lean) uses this to factor the section determinant and recover full column rank of the retained block. It leaves a positive pairing factor, for which the trace application needs a discriminant bound.

## Compute the discriminant factor for redundant field generators

[span_power](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSaturationPower.lean) allows two families of different widths that span the same rational subspace. [saturation_span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSaturationSpan.lean) transports those equations to the saturated basis. [trace_section_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSpanIndex.lean) computes the field dimension and factors the section determinant into the lattice index, the discriminant power and a positive coefficient pairing. It requires the two spanning matrices and nonvanishing of the section determinant.

## Cancel the trace powers in the retracted determinant formula

[jacobi_exponents and jacobi_scale](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJacobiScale.lean) use the width of the section and its field dimension to cancel the extra discriminant powers. [trace_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceJacobi.lean) computes the complementary columns and an exact identity with the squared retained index and positive coefficient factor. The only remaining discriminant power on the right is that of the complementary dimension. Application to the paired lists requires the two span equations, original bordered determinant, orthogonality and the ambient field and order data.

## Relate the two orders of projection and selection

[removal_span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRemovalSpan.lean) gives both changes of generators between a full list and the common columns joined to a retracted selection. It takes a lift of the common columns and a recovery matrix after projection. [projected_selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalProjectedSelection.lean) transfers the full rank and saturation index at the prescribed dimension. The two-list application must construct the lift and recovery matrices.

## Recover all three lattice indices in the determinant of the reduced form

[list_span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedListSpan.lean) computes both spanning matrices using the common tails and a left inverse for the first list. [list_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceListJacobi.lean) computes the complementary columns and the exact determinant with the original torsion index and both initial row indices. The trace application still has to supply the ambient form, the three orthogonality equations and the original bordered determinant evaluation.

## Obtain all three orthogonality tests from the two frame row maps

[list_orthogonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedListRows.lean) applies the opposite product rows to the common basis. Symmetry gives orthogonality to both full frames, hence to their selected columns, last pair and the common basis itself. [list_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceListJacobi.lean) now computes the last pair from the frames and takes the two row relations. Identifying these rows and evaluating the original bordered determinant for the source metric remain open.

## Specialize the reduced determinant to the source isometry

[frame_row_transport](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameRowTransport.lean) transports the pairing equation to the second frame by isometry. [source_pair_field](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceField.lean) reads the field structure before any removal of columns. [source_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJacobi.lean) supplies the integral reader, both frames and the dimension of the complementary lattice. Its inputs still include the first row equation, original bordered determinant, shared tails and leading minors, and the source isometry and order data.

## Compute the first pairing equation on the trace lattice

[chart_pair_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalChartPairRows.lean) reads the constraint and weighted negative rows by pairing with a frame whose dual and negative coordinates give the identity. [source_frame_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameRows.lean) derives the first row equation of the source determinant calculation for the trace lattice, including the change from the field width to the sum of retained and shared widths. It assumes a symmetric trace matrix, a similarity of the prescribed positive scale and the dimension equations. The original bordered determinant, shared tails, leading minors, and motion and order data still have to be supplied.

## Select the two halves of the bordered list

[directSum_pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalDirectPairing.lean) splits a bilinear pairing of two rectangular direct sums. [signed_halves](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSignedHalves.lean) selects each list together with its own final block, reversing the sign only on the list. The two selections have identity inner products and zero mixed inner product. The form on their images and the determinant of the mixed pairing still need to be calculated.

## Reduce the bordered determinant to one mixed minor

[signed_border](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalHalfBorder.lean) reads the added border on the first half and proves its mixed contribution vanishes. [paired_border_square](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairedBorderSquare.lean) obtains the full determinant magnitude from one self-pairing cancelled by the border and one mixed determinant magnitude. [list_halves](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalListHalves.lean) identifies the selected columns with the restrictions used by the subframe minor. Both pairing calculations for those restrictions remain to be supplied.

## Cancel the border on the retained first frame

[retained_pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalProductPairing.lean) expresses the mixed pairing as the negative of the restriction of the weighted product. [retained_self](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRetainedSelf.lean) uses the frame equations to cancel the entire self-pairing with the final block. It allows an arbitrary weight on the first coordinates. To compute the mixed determinant we still need to restrict the trace weight and evaluate its determinant.

## Move the weight to the retained coordinates

[restrict_weight](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalWeightRestriction.lean) commutes the initial and final row selection past a weight respecting the three summands. [retained_trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRetainedWeight.lean) uses the field width and the retained width to compute the omitted block count. The mixed pairing becomes the negative of the retained trace weight times the original subframe. This leaves the absolute determinant of that product and the subframe normalization.

## Compute the original bordered determinant of the trace lists

[repeated_border and retained_volume](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRetainedVolume.lean) compute the determinant magnitudes of the border and the mixed pairing. If the absolute subframe determinant is m N^h, [list_border](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceListBorder.lean) gives the full magnitude (N^h Δ)² m² Δ^(t+t), where Δ is the absolute trace determinant and t is the retained field width. In the case of shared final columns, shared_border obtains m from the leading minor assuming integrality and preservation of a nonsingular form on the last coordinates. Application to the source still requires the trace lattice and its motion.

## Derive integrality and the final isometry for the shared minor

[source_product_integral](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceIntegral.lean) evaluates the cleared rows on the pulled inclusions at the sum of the retained and common widths. [frame_last_isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedLastIsometry.lean) compares the Gram matrices on a shared set of final columns. Their last coordinates preserve the scaled trace form. This removes a separate isometry test on those coordinates. The equation exhibiting the shared columns and the ambient isometry remain hypotheses.

## Evaluate the reduced determinant on the trace lattice with shared final columns

[lattice_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeJacobi.lean) computes the integral complementary columns, their orthogonality and the determinant δ of the corrected form on them. Write I for the torsion index times both initial row indices, M for the magnitude of the leading determinant and Δ for the trace discriminant. The theorem gives a positive z with (Iz)² |δ| = M² Δ^(g+1). [index_limit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJacobiLimit.lean) gives I ≥ 1, δ nonzero and I² |δ| ≤ M² Δ^(g+1), with denominators cleared in iPRA. The source row and both border determinant evaluations are now derived. The field and order data, similarity, integral inverse isometry, tail and final column relations and two leading minor tests remain inputs. Identifying the complement with the required lift in the ordinary estimates and handling other cells remain open.

## Test the complementary columns against both complete lists

[retracted_perp](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRetractedPairing.lean) transports vanishing pairings through the explicit change of generators from the common and retained columns. [lattice_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeJacobi.lean) now returns orthogonality against both original signed lists, even when the common columns have positive rank. The next step is to read the two constraints and the correction in the split coordinates.

## Read both constraints and the correction on the complement

[frame_evaluation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameEvaluation.lean) evaluates the two parts of a frame pairing with their respective signs. [frame_correction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameCorrection.lean) derives membership in the joint kernel and identifies the correction with the two stacked negative coordinates. It assumes the pairing rows of both frames, perpendicularity to the complete lists, and invertibility of the border.

## Recognize the reduced form on the lift

[split_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSplitKernel.lean) removes the two hyperbolic terms on the constraint kernel. [exchange_lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalReducedExchange.lean) applies this to the correction from both frames. For every perpendicular column family V it derives both the joint constraint equation and the equality of the reduced matrix with the Gram matrix of the positive coordinates of the first frame stacked above the negative coordinates of the second. This uses the split and pairing rows, with a symmetric invertible border. The trace specialization and the conversion back to the original constraints are still needed.

## Pass from the weighted trace coordinates to the original joint kernel

[plane_lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneLift.lean) takes the signed-list orthogonality produced by the trace Jacobi calculation and derives the kernel equation in the original coordinates. It computes the reduced form as the Gram matrix on the exchanged columns for the same V. [The width change](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceWidth.lean) allows the input lists to have width j+k while the output uses the natural field width s h. The source isometry, similarity and invertibility data are inputs.

## Bound the discriminant of the actual exchanged projection

[lattice_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeJacobi.lean) now also proves [planeBound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLiftLimit.lean) on the same complementary columns V. They are integral and annihilated by the two original constraints. The square exchanged image X has a computed left inverse and nonzero Gram determinant D with I² |D| ≤ M² Δ^(g+1). [gram_limit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalJacobiTransfer.lean) transports the cleared identity across rational equality even if the stored denominators differ. The bound assumes shared final columns and the two leading minor tests. The induced action, remaining configurations and ordinary scan estimates still have to be supplied.

## Compute the action on the bounded lift

[plane_map](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneAction.lean) derives the graph equation, the isometry and field linearity on the exchanged image from a bounded lift and a field-linear similarity and motion. It does not need independence of the constraint rows. [plane_action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneProgram.lean) gives the action required by the trace program, and plane_agreement compares any other solution on the same graph by rational matrix equality. The ordinary scan still needs to use this choice of lift and action together with the cell sizes and indices. Equality of codes does not follow from rational matrix equality.

## Use the bounded complementary section in the graph volume test

[graph_bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceBoundGraph.lean) installs any bounded integral lift on the graph of a generator matrix. [plane_volume](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneVolumeBound.lean) uses the complementary columns and exchanged image at the natural trace dimension. It proves the column equations, inverse, rank and discriminant bounds, and positivity of the cleared index. It takes the computed index and minor with the same clearing factor N^h, the square scale, integrality of the generator matrix and the bound on its row count. The graph test and projection equations and the sizes of the action still need to be matched to this section.

## Compute the test norm for a shared final summand

[shared_action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedAction.lean) reads the same column in both frames and applies the graph equation. The action preserves the tested summand. Its inverse therefore supplies [an explicit kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairDependence.lean) for the paired tests. [shared_sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedSizes.lean) uses this singularity and the two diagonal identities to obtain the size equations with zero term and arbitrary minor. It still needs regularity, motion, the inverse trace bound and nonsingularity of the metric. The next step is to instantiate these with the action of the bounded plane section.

## Use the shared summand at the split width of the trace plane

[plane_sizes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneSizes.lean) specializes the zero norm identity to the bounded plane action by transporting the shared column and reading the graph on the two frames. [plane_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneChecks.lean) combines the resulting sizes with the volume bound and recovers all corrections from the restricted equations. It takes the positive leading minor, the stored index and scale identities, a generator matrix of admissible width, a symmetric joint form and the restricted equations. Those equations must still be produced for this graph.

## Derive the restricted equations on a complementary section

[action_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneTests.lean) reads the integral rows of any action solving the graph equation. [plane_motion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneMotion.lean) uses them to derive the level comparison on the kernel. [plane_of_source](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneSource.lean) constructs the common projection and recovers the lift checks and action for a shared final summand. This needs the complementary section bound, the projected generator rank estimate, the source motion data, and the numerical identities including a zero stored term and positive cleared minor. The individual lift still needs to be paired with the opposite lift, including transitions and index accounting, in the ordinary scans.

## Bound the plane generator count from the reverse tail

[plane_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneRank.lean) applies the motion to the reverse shared tail. Its image belongs to the standard space, and the joint projection kills that space and removes the positive transport. This bounds the rank of the original projected columns by the leading width. [plane_of_source](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneSource.lean) now uses the computed image rank as its generator count, replacing both rank comparisons by the reverse tail and the leading width identity. The paired transition, clearing and index identities remain to be established in the scans.

## Allow rational positive transport in the Jacobi calculation

[pulled_integral](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePulledIntegral.lean) proves that the inclusion columns pulled through a positive transport and a basis change are integral given an integral inverse for the original basis change and nonsingularity. [source_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceJacobi.lean) and [lattice_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeJacobi.lean) now require only these columns. This avoids an extra integrality assumption on the inverse of the transported motion. Both leading minors and the shared-column equations are still required.

## Recover the original frame index at a split width

[index_congr_matEq](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameIndexCongruence.lean) compares the rank and saturation index of two equal integral column lists by the split presentation of one of them. It requires no full rank hypothesis. [source_index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceIndex.lean) applies this to the original and transported lists after changing the width. [lift_index_of_product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceBoundIndex.lean) removes a factor from the discriminant comparison by positivity of the product. These results allow the Jacobi estimate to be used at the original frame index with the fixed clearing factor.

## Check a shared cell with the original index and the fixed clearing power

[cell_section](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellSection.lean) constructs the integral section by Jacobi reduction and uses the original source index, dropping the two positive factors from the split presentations. [cell_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellChecks.lean) now produces the action, the section bound and the lift checks at the fixed row index N^h. This still uses the shared tails and final columns, nonzero leading minors, motion and field data and the prescribed stored entries. The opposite transitions and the mixed comparison must accept this complementary section.

## Use either section in either frame transition

[hasSection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceActionSection.lean) asks for an action equation and a matrix in the joint kernel with invertible projection. Both the weighted frame and complementary plane constructions provide this data. [frame_transitions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFrameTransitions.lean) now uses two such sections independently, with the same reduction, projection, and field hypotheses as before. The existing weighted scan specializes the new result. The mixed pairing identity and the choice of section in the scans still need to be generalized.

## Compare mixed actions without a full product hypothesis

[graph_difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceWeightedDifference.lean) accepts the two graph equations, the trace chart identity, an isometry and the transition equation. The original weighted difference is a specialization. [section_comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionComparison.lean) uses independently chosen sections to recover the correction matrices and the field linearity tests of the mixed comparison on the original lattice. This still requires the source similarity, linearity and motion data, and the two lifts need to be installed in the scan.

## Read two section programs and recover a ranked mixed entry

[section_ranked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionMixed.lean) accepts the two verified graph lifts with independent section and generator data. It derives the pairing corrections and returns the mixed rank estimate on the normalized row. [read_section_program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionProgram.lean) computes both section programs at the address used by the row. The joint lift checks, section witnesses, motion data and the implication for equal actions must still be supplied for each retained mixed pair.

## Preserve the joint equations when installing different sections

[section_equations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionJoint.lean) proves that the joint equations do not depend on the two section matrices. [maps_of_sections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeTransitions.lean) constructs the two transitions from any sections witnessing the actions. Together they give section_joint for separately chosen lifts, with the stored image tests, cell rank bounds, source reductions and trace similarity. The individual lift checks and the equal-action implication remain to be supplied in the mixed scan.

## Rank a mixed entry from two individual lift checks

[ranked_of_section_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionRank.lean) derives both joint transitions and both lifts before applying the mixed comparison. It takes the two action and lift checks at the original indices. It still requires the section witnesses, cell rank allowances, motion data and the implication from equal actions to a zero term. These inputs must be produced at every retained mixed address.

## Recover the generator count from the reverse tail

[plane_of_source](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePlaneSource.lean) now takes the stored truncated count. The reverse tail bounds the projected rank by the leading width, which is the cell allowance. [cell_count](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellCount.lean) removes both truncations. [cell_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellChecks.lean) returns this rank bound along with the section and lift checks, so a mixed transition can use it directly. The shared tails and final columns are still required.

## Supply the same lift facts from both section constructions

[sectionReady](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSectionReady.lean) collects the section witness, projected rank bound, action and individual lift checks. The weighted graph supplies them via weighted_ready. The complementary branch [cell_checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellChecks.lean) transfers its volume bound to the selected matrix before computing the action. Both branches accept an iPRA equality between the section program and the calculated matrix. The scan must still establish the appropriate branch hypotheses at each address.

## Compute the two actions before ranking a mixed row

[read_selected](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSelectedActions.lean) reads both section programs at the selected address and calculates both actions. [ranked_of_ready](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSelectedRank.lean) combines the two individual section results at their original source indices. It recovers both cell bounds, both actions and both correction systems from these results. It still needs the source geometry, the individual constructions and the equal-action implication.

## Read the original product or the shared leading minors

[CellSource.full_ready](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFullCell.lean) derives the section facts from a full product, a rank allowance, the selected matrix and the stored term and minor. [CellSource.shared_ready](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSharedCell.lean) derives them from two shared tails and a shared final block. The cut rank fixes the split and the leading minors suffice in the latter case. Both the common frame hypotheses and the appropriate product or shared column data still need to be established for each retained row.

## Allow each retained mixed row to select two cell types in iPRA

[ranked_of_choices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellChoices.lean) derives both source records from the original metric changes and the stored order, scale and index facts. Equal actions require a separate implication only when both cells use full products. [ranked_selected](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSelectedCells.lean) eliminates both disjunctions in iPRA. The scan must supply the original source geometry and the disjunctions for each pair.

## Install the selected mixed scan in the ordinary orbit estimate

[SelectedSections.ranked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSelectedRows.lean) derives the rank estimate at every retained mixed address. [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) accepts this scan via MixedSections.selected. The default weighted mode and the diagonal scan retain their original inputs. The selected mode still requires the two section programs, source geometry and proofs of the cell conditions on the mask. The global count, moment and transport hypotheses remain.

## Compute both shared tails and the final block from image membership

[solve](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTailSystem.lean) solves A [U; I] = B X by applying an inner inverse to the trailing columns. [shared_of_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSharedTailSystems.lean) derives the three image tests from arbitrary witnesses. The reverse construction computes all seven coefficient matrices. The tests still need proofs from the particular source frames.

## Remove fourteen coefficient programs from the mixed scan

[sharedCell](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSharedCell.lean) now asks for three image memberships. The rational tail solver computes the two prefixes, their opposite coefficients and all three final blocks. [SelectedSections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSelectedRows.lean) now stores only the two section programs. Rechecked the ordinary orbit estimate with this interface. The section programs still need to agree with the formulas in the appropriate branch.

## Select a section using the cut rank

[byRank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRankSection.lean) uses the shared tail at equality as well as at smaller ranks. The [substitution rules](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellSubstitution.lean) allow both branches to run on a row address. The selection rule alone does not prove the corresponding minor and image conditions.

## Derive both section identities for a mixed pair

[select_cell](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRankCell.lean) takes only the rank test and the data of the appropriate product. [select_cells](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRankCells.lean) supplies both sections of the mixed row. The exclusion of equal actions with nonzero terms is a separate joint hypothesis. The product and source conditions remain to be proved on the actual frames.

## Compute both sections in the ordinary orbit estimate

[orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) accepts `sections := .byRank`. [select_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRankRows.lean) uses the two ranks at each retained pair to compute both sections and their actions. No section or tail coefficient programs are inputs in this mode. The mixed source geometry, product cases, equal-action exclusion, diagonal rows and global estimates still require proofs for the actual family.

## Recover the opposite tail relation from a kernel condition

[graph_on_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelGraph.lean) recovers all kernel vectors from their final coordinates given a left inverse on the first columns. For k independent columns with k final coordinates the final block is invertible. [reverse_of_kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalReverseTail.lean) applies this to A [U; I] = B C when A has a left inverse and C lies in such a kernel. The result is solvability with B and A exchanged.

## Remove the opposite tail test from the ordinary mixed cells

[reverse_shared](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedTailReversal.lean) uses the product rows to kill the shared columns and the leading minor to recover them from the last coordinates. [share_of_inclusions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSharedTails.lean) supplies the dual for the standard frame. The mixed scan now requires one tail test and one final block test per shared cell. Both nonvanishing tests are still present.

## Pass nonvanishing between weighted products in opposite orders

[leading_pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLeadingPairing.lean) restricts the product to the first block, assuming only that the weight splits. [weighted_swap](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalWeightedSwap.lean) proves nonvanishing of the opposite product using symmetry of the ambient form and nonsingularity of the common weight. Neither theorem requires an integral metric.

## Remove the second nonvanishing test from the mixed orbit estimate

[opposite_minor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOppositeMinor.lean) restricts the weighted pairing twice at a cut through complete trace blocks. [lattice_jacobi](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceLatticeJacobi.lean) transports the row formula to the other frame and supplies its nonzero determinant. [sharedProducts](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSharedCell.lean) now needs only the leading minor that also determines the stored size, together with the two image tests and the term and size equalities.

## Read the leading determinant on the original source

[source_minor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceMinor.lean) gives equality of the determinant codes between the transported product at the split width and the original product at the full width. [shared_congr](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMinorCongruence.lean) carries the two image tests under the same rational equality of columns.

## Use the same source product at all ranks

The [shared case](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSharedCell.lean) and the [full case](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFullCell.lean) now use the same source product. The shared case reads the two image tests on the original columns. The [row conditions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRankRows.lean) need no separate chart parameter. The proof still uses the similarity to construct the actions and compare their lifts.

## Derive the two shared images from flag equations

[of_flag](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTailFlag.lean) normalizes an upper unitriangular matrix of leading coefficients. [shared_of_flags](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceFlags.lean) applies this to the standard tail and uses an invertible final coefficient on the other side. Both equalities concern the direct action. This is the matrix step of the flag argument in the reference proof. The occurrence of shared vectors on the actual terms remains open.

## Prove the last coefficient is invertible

[forward_last_isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalForwardLastIsometry.lean) uses the inverse change of metric to handle a forward image with a prescribed identity block. [flag_last_nonzero](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagLast.lean) moves an equation on the original action through the positive transport, which fixes the entire standard frame. The opposite final block preserves the scaled trace metric and is therefore invertible.

## Use forward flag tests in the ordinary mixed scan

[tests_of_flags](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceFlags.lean) proves both image conditions from the forward flag equations with unit leading coefficients. [shared_ready](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSharedCell.lean) recovers the required last block isometry and the reverse image conditions. These are now the hypotheses of the selected and rank-based scans. The actual occurrence of common columns, the leading minor, the stored values and the remaining orbit estimates are still required.

## Vanishing for the full trace adjoint

[shared_adjoint_term](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSharedAdjointTerm.lean) constructs a kernel of the coupled product using only the last shared columns. [signed_action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSignedAdjoint.lean) changes the sign on the other coordinates when passing from the signed weight to the repeated trace form. The coupling reads only the last coordinates.

## Use a single determinant term across the mixed scan

[source_term_zero](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceVanishing.lean) reads the shared final block at the cut width and transports the coupled determinant back to the original matrix. [The rank test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRankCell.lean) now uses a single term formula. The branches still require the leading minor and its nonvanishing, with flag tests at lower ranks. [The comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCellChoices.lean) uses the derived vanishing when either side has a shared final block. The actual family and joint count estimates remain open.

## Combine successive column tests in iPRA

[image_iff_annihilator](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalImageAnnihilator.lean) tests the image by the complementary projection of an inner inverse. [extend_kills and of_test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTailAnnihilator.lean) let a fixed left annihilator follow a flag through different representations of shared columns. In particular the next block may use the earlier ones as free coordinates.

## Derive both mixed image tests from individual flag positions

[tail_of_steps](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagBlocks.lean) uses bounded induction on the number of blocks and one left annihilator. Each new block may use the opposite prefix up through that position. [tests_of_steps](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagSteps.lean) takes the final block separately and converts the block count to the rational width used by the shared cell. Occurrences at the actual positions and the nonzero minor still require proofs.

## Move common columns to the next flag position

[occurrence_columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagOccurrence.lean) solves for the free coordinates of a common column with prescribed coefficients on both sides. [advance_occurrence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagAgreement.lean) propagates these same coefficients if two computed maps agree on the kernel of the joint prefix. It does not assume or establish character agreement on the actual family.

## Obtain a shared rank from the first block

[steps_of_first](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagClimb.lean) solves for the opposite leading coefficient at the initial position. The same pair occurs at every subsequent position by bounded induction. [rank_of_first](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagRank.lean) supplies the mixed rank test from that first occurrence, the comparisons, the term and the nonzero minor with its value. Constructing the initial occurrence and proving the comparisons for the actual actions remain open.

## Compare leading coefficients at every flag position

[occurrence_gram](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagGram.lean) carries an arbitrary common family to the final block, applies the positive transport there and compares the two leading Gram matrices. [Positivity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEqualGramKernel.lean) rules out a zero on just one side. This step uses the kernel comparisons. It neither supplies them nor proves the existence of a first nonzero pair.

## Normalize the first common family

[row_right_inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldRowInverse.lean) proves that the inner inverse of a nonzero field row is a right inverse, even for a rectangular row. [CellSource.rank_of_common](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCommonRank.lean) uses the flag comparisons and positivity to rule out a zero on the first side only. The common family, its last occupied position, the comparisons and the nonzero leading minor must still be supplied at the actual cut.

## Recover common columns at the first dependent prefix

[zero_of_independent](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPrefixKernel.lean) tests independence of two prefixes by the kernel of their signed concatenation. [prefix_collision](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPrefixCollision.lean) extracts a common pair from a nonzero family of kernel columns after adjoining a block. If both last rows vanished, the relation would already lie on the shorter independent prefix.

## Supply field coefficients at the change in prefix independence

[projection_nontrivial](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldKernelProjection.lean) transfers nontriviality from the rational kernel to the field projection. [field_collision](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldPrefixCollision.lean) splits that projection at the first dependent prefix and reads a whole field row without choosing a nonzero column.

## Detect shared cells by consecutive kernel tests

[CellSource.first_of_collision](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCollisionRank.lean) applies the field projection to the standard columns and their images under the original action. [prefixRank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPrefixSearch.lean) computes the number of independent blocks before the first dependence. The selected prefix is independent even when the search runs to its limit.

## Compute the cut and reverse the common flag equations

[cutRank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCutSearch.lean) includes the last block in the search. At full rank the two complete lists are jointly independent. At a smaller rank, the flag comparisons give the first common block. [CellSource.reverse_of_first](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagReverse.lean) uses equality of Gram matrices to invert the opposite coefficient and propagate the reverse equations. This avoids assuming the leading minor is nonzero when deriving those equations. The proof of nonvanishing is still open.

## Exclude common columns supported below the cut on just one side

[shorten_all](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagSupport.lean) removes all later blocks of a common family when vanishing of the right leading coefficient implies vanishing of the left. [CellSource.disjoint_at_cut](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagSupport.lean) derives this implication from the trace comparison. A standard prefix below the computed cut can meet the whole moving frame only with zero standard coefficients. To conclude minor nonvanishing we still need to turn a kernel family into such a relation.

## Use the computed cut on the inverse frame

[transport_prefix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPrefixTransport.lean) restricts the image equation to the shorter list. [CellSource.pull_disjoint and CellSource.pull_full_disjoint](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCutPull.lean) exclude relations for the inverse frame used in the product. In the smaller case, pull_tail also gives a single span equation through the final block.

## Recover frame coefficients by positivity

[front_of_exchange](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalChartKernelSpan.lean) uses equality of the exchanged Gram matrices on the common constraint kernel. [orthogonal_expansion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameOrthogonalKernel.lean) proves that a combination of the second frame orthogonal to the first belongs to the first frame. Its coefficients are given by the dual and negative rows.

## Prove nonvanishing of the full product at the upper cut

[CellSource.full_determinant](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFullDeterminant.lean) needs only the source geometry, equality with the computed rank and the strict upper branch. [The orthogonal expansion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceProductSpan.lean) applied to the kernel projection yields a common family. Full independence kills its coefficients, giving a left inverse. The shared branch still needs the corresponding leading minor argument.

## Extend the orthogonality test for shared frames

[minor_perp](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceMinorOrthogonality.lean) restricts both sides of a weighted pairing. [tail_perp](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTailOrthogonality.lean) extends initial vanishing across a common tail. Applying this to the two trace frames remains.

## Prove nonvanishing of the leading product minor at a shared cut

[CellSource.shared_determinant](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSharedDeterminant.lean) derives nonvanishing from the source geometry, field linearity, the computed rank in the shared range and the flag comparisons. A kernel column would belong to both frames with one support strictly below the cut. [The two pairings](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePrefixPairing.lean) use [extension by zeros](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderPrefixKernel.lean) to identify this column. The actual comparisons, stored sizes and integration into the mixed scan remain.

## Recover both mixed cell checks from the computed ranks and sizes

[rank_of_search](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSearchCell.lean) uses the rank search, the stored term and size, and the flag comparisons in the shared case. [ranked_search](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSearchCells.lean) supplies both cell checks for a mixed row. It requires the original geometry, order and lift data and the equal-action exclusion. The comparisons and stored values still have to be proved for the actual motions.

## Use the cut search in the ordinary orbit estimate

[orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) accepts `sections := .bySearch`. [search_ranked](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSearchRows.lean) checks both stored ranks, sizes and terms at every retained address. The source geometry, shared-case flag comparisons and equal-action exclusion, the diagonal calculation and the estimates still need to be supplied for the actual family.

## Realize the dual tests on successive flag blocks

[matEq_of_trace_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTraceTests.lean) recovers a rectangular matrix from its scalar traces against matrix units. [common_shear and shear_trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagShear.lean) turn each test on the joint kernel into the trace on an adjacent block of a common square-zero transformation. This calculation uses rational matrices. Character agreement for the actual family remains to be proved.

## Recover the flag comparison from rational characters

[agreement_of_character](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagCharacter.lean) requires equality modulo integers of adjacent traces on common rational shears. [One computed multiplier](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/Representations/RationalCharacterTest.lean) separates the two rational arguments. [Trace duality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagTraceAgreement.lean) gives the matrix comparison. The restriction to field-linear transformations and the proof of character agreement on retained terms remain.

## Separate two field-linear maps without rational matrix units

[equal_of_field_trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldTraceTest.lean) pairs the difference with the retraction from field elimination. The resulting trace equals its rational rank. [left_projection_field](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldAnnihilator.lean) provides a field-linear annihilator that fixes rational annihilators on the right. These two facts allow restriction of the flag test to the coefficient field.

## Replace the two rational projections in the flag test

[agreement_of_block_projections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagProjectionChange.lean) recovers the rational kernel comparison using the two block elimination projections. [next_field and shear_field](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldFlagBlocks.lean) keep the adjacent columns and both shear matrices over the field. The trace test still has to be applied to these matrices.

## Use one field-linear shear at each flag position

[probe_shear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagFieldCharacter.lean) verifies the computed shear over the coefficient field. Its weight is the [retraction of the difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagFieldTest.lean), and the final scale separates the rational arguments modulo integers. `agreement_of_field_probe` derives the kernel comparison from one denominator equality. This does not yet prove the equality for retained terms or construct the corresponding unitary transformations.

## Use scalar characters in the ordinary mixed scan

[CellSource.comparisons_of_characters](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCharacterTests.lean) derives every shared flag comparison from the [list of field tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldFlagComparisons.lean) on the original motion. The `bySearch` branch of [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now takes these scalar tests. Constructing the corresponding isometries and proving the character values for actual retained terms remain open.

## Construct isometries from mutually adjoint square-zero maps

[isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCayley.lean) uses the equal Gram matrices of the two Cayley factors. For M² = N² = NM = 0, [lift_inverse and transform_apply](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCayleySquareZero.lean) give a polynomial inverse and compute the action on every column killed by N. Application to the common field shear still requires the adjoint and isotropy calculations.

## Extend a square-zero shear without doubling its action

[adjoint_isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCayleyAdjoint.lean) supplies the opposite map from a nonsingular symmetric form. [shear_isometry and shear_apply](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCayleyShear.lean) apply this construction to M/2. When M² = 0 and its image is isotropic the isometry acts by X ↦ X + MX on columns perpendicular to that image. The common flag application still needs the two factorizations and field linearity.

## Act through either factorization of a shear

[The factor calculations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCayleyFactor.lean) use M = AU with UA = 0 and AᵀGA = 0. For another factorization M = BV the same transformation acts by X ↦ X + B(VX) whenever BᵀGX = 0. [shear_linear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCayleyBlocks.lean) proves linearity over the coefficient algebra for a trace form. Applying these results to the flags still requires perpendicularity of their initial columns.

## Realize both actions by one isometry

[common_action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCayleyAction.lean) takes a common shear and two column lists whose initial columns are perpendicular to the whole list. The output is a single isometry fixing those initial columns and acting by the two prescribed formulas on the respective perpendicular spaces. [Prefix restriction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPerpendicularColumns.lean) supplies isotropy at every shorter width. Character agreement on contributing terms is still needed.

## Obtain the scalar tests from character agreement on isometries

[motion_of_shear](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagIsometry.lean) realizes each field shear by one field-linear isometry for two flags with perpendicular initial columns. [probes_of_motions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagMotionCharacters.lean) deduces all the field probes used by the mixed search, assuming agreement of the two rational characters for common isometries. In the ordinary application the two perpendicularity conditions and character agreement still need to be supplied.

## Obtain perpendicularity for both flag lists

[lattice_flag](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagPerpendicular.lean) uses the product rows of the standard frame and the similarity at the chosen level. If DX is an isometry and D fixes the standard columns F, [perpendicular_pair](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPerpendicularTransport.lean) gives both required orthogonality statements for XF and F in the metric pulled back along D. This avoids assuming that X itself preserves the original metric.

## Apply the common isometry criterion to the original trace cell

[probes_of_pullback](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagPullback.lean) recovers the correction's field linearity from X and DX and proves that the pulled-back Hermitian form is nonsingular. [CellSource.rank_of_motions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagMotion.lean) supplies the mixed rank cell from the computed rank, term and minor and agreement on isometries in the shared case. Both perpendicularity tests follow from existing source data. The agreement still has to be proved for contributing terms.

## Normalize a failing character test to a sign change

[The rational dichotomy](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/Representations/RationalCharacterDichotomy.lean) scales any nonzero difference to a chosen target. [root_cases](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagSign.lean) applies this at one half to the two adjacent traces. A matrix equal to its own negative vanishes. The action on the contributing amplitudes remains to be proved.

## Use half turns for nonzero contributions in the mixed rank calculation

[probes_of_signs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagSignTwist.lean) takes a nonzero rational matrix and the implication that a joint motion with trace difference one half sends that contribution to its negative while preserving its value. [CellSource.characters_of_signs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceFlagMotion.lean) supplies the scalar tests under these hypotheses. The implication for the actual amplitude matrices remains open.

## Derive the sign condition from permutations of individual summands

[sum_zero_of_reversal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSignPermutation.lean) cancels any finite rational matrix sum with a sign-reversing permutation. [twists_of_reversals](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagReversal.lean) permits a separate permutation witness for each common motion with half-integral trace difference. The required formula for the actual contributions and the construction of these permutations remain open.

## Read the two nonzero matrices from the pair filter

[nonzero_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairContributions.lean) reads both matrices at the original output and term indices. The positive pairing required by the filter rules out either matrix being zero. [CellSource.search_of_signs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSignCell.lean) uses this nonvanishing and the sign law to supply the character condition of a shared cell. The sign law still needs proof for the matrices at those indices.

## Use the sign law in the ordinary orbit estimate

The `bySigns` option of [orbit_from_local_costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitMoments.lean) now accepts [sign cancellation on each side](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSignRows.lean) in the shared range. The filter supplies nonvanishing for the same two matrices as the moment estimates. The computed cuts and order checks are unchanged. The sign law on actual summands and the remaining geometry and cost estimates are open.

## Compute both phase laws on a finite weighted sample

[shift_isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicIsometry.lean) proves that a signed cyclic shift preserves the trace metric. [common_phase and opposite_phase](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicCorrelation.lean) give exact rational correlation identities after the same rectangular isometry of samples. Adding half a period to the first phase negates the matrix. The sample representation and its transformation under the flag motions still have to be supplied for the orbit calculation.

## Prove the sign law for a sum of weighted correlations

[reverses_products](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseProducts.lean) reads the two matrices and the metric at each index. A permutation that transports these columns with a relative half-period makes the sum vanish. [twists_of_samples](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagPhaseSamples.lean) gives the sign law used by the mixed rank test. Only the whole sum needs to represent the contribution. The required representation and the transformations of its columns remain open for the ordinary orbit.

## Search for the first failed field character test

[The bounded search](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFlagProbeSearch.lean) returns the length exactly when all tests hold. Otherwise it returns a failed position with every preceding test verified. [probes_of_first_sign](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagFirstFailure.lean) needs the sign action only at this computed position and only when the position is below the length. The sampled columns can therefore be chosen for one position. Their existence still has to be proved.

## The tower packet at a prime power with its source lift

[tower_source_packet](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerSourcePacket.lean) states, for q = p^k with 2 ≤ p and 1 ≤ k and a sequence f₀ that is monic of degree a as a statement on numbers, the six conditions in the order of the completion's `network_lift`: 1 ≤ F, the relation of (ℤ/q)[Y]/(f₀(Y)^D − pU₀) is below q^F, X^D = pU₀ for X = f₀(Y), U₀V = 1, the word residual is low, and W·exp(B + X^I·Ew) = W·exp(P). The divisibility p ∣ q and the residue of q − 1 are derived from 1 ≤ k. `tower_parameter_power_monic` is the part without the inverse and the words.

The statement adds no mathematics to `tower_source_lift`; it removes the derived hypotheses, so that a wrapper for a routed network only substitutes k = 2d and the coupling exponent. That wrapper is not in the library: its imports in the completion are not yet compiled in the cache used here.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both theorems.

## Apply the bounded search on both sides of each mixed pair

[The selected sign test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagSelectedSign.lean) now supplies the character argument through the pullback. [selected_of_correlations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSignCell.lean) uses the two uncorrected flags for the search and the corrected metric for the motion. Both the formula for the amplitude and the transformation of the sampled columns are needed only if the search actually fails. These inputs remain open.

## Preserve an output when the removed terms cancel as a group

[sum_code_of_matEq](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixSumCanonical.lean) proves equality of matrix sum codes from equality of the sums as rational matrices. [output_cancellation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGroupedCancellation.lean) applies this to the terms with one fixed label at one output. This allows the discarded terms to cancel together, as in the reference proof of amplitudeSum_eq_zero_of_not_charsAgree. The grouped vanishing still requires a proof for the actual contributions.

## Screen trace terms before forming pairs

[The matrix screen](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixScreen.lean) keeps existing indices and labels. [surviving](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreen.lean) gives the character tests and the original amplitude code for each nonzero screened term. The header follows the shared index in the input. The [output equality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreen.lean) requires only cancellation of the discarded sum at that output and label. It does not establish this cancellation for the ordinary family.

## Compute the three cut entries from one motion

[read_character](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenRead.lean) supplies the character tests on either side of a retained pair using the two original term indices. [evaluated](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenCut.lean) calculates the rank, coupled term and minor size before pairing. The term payload now includes the level, multiplication table and conjugation. These values must agree with the common order of the scan.

## Generate the two mixed cut certificates at every retained row

[read_entries](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenValues.lean) identifies the individual payload with the row's shared order and level. [search_cells](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenCells.lean) combines these computations with the two character tests. [search_rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenRows.lean) supplies the search predicate for the mixed scan from geometry and the equal-action comparison, using nonzero contributions derived from the scan. It still requires those two conditions, the other estimates, and a realization of the screened amplitudes.

## Label terms by a weight and an exact key

[product_code](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixProductCode.lean) shows that an induced action, a matrix product, has a canonical code. [The label program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairKeyLabels.lean) reserves zero for weight zero and uses positive labels at most the length of the term list otherwise. On the mixed mask, equal keys force a zero weight. On the diagonal mask, both weights are nonzero and the keys coincide. The keys still need to be computed on the same actions as the geometry.

## The source lift of the tower packet from a residue inverse

[tower_source_packet_residue](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerSourcePacket.lean) has the conclusion of `tower_source_packet` and takes, in place of an inverse of U₀ in the tower packet, an element w₀ whose residue in 𝔽_p[y]/(f₀) is inverse to the residue of U₀. The inverse is the term `towerParameterInverse`, by `tower_parameter_unit`. The residue field must have degree at least two, and E₁ with 1 + E₁ = D is a parameter.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

## Use the induced action as the key of each screened term

[The action program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenAction.lean) uses a positive block for each output and the rank and motion of each individual term. [action_at_rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenMotion.lean) identifies that calculation with the section used for the trace comparison. [The label program](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenKey.lean) reads the similarity and order tables before pairing. [The scan](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPairKeyScan.lean) proves the mixed and diagonal implications directly at retained rows. It remains to connect both sides of the scan to the section calculation using the shared values.

## Drop the equal-action premise for mixed rows

[read_action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenReadAction.lean) and [pair_actions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenPair.lean) identify both term keys with the actual actions of the rank sections. [At a retained mixed pair](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenLabelCell.lean), equality of the actions forces one cut term to vanish. [labelled_search](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenLabelRows.lean) therefore supplies the search rows from source geometry alone, with no additional comparison or character hypothesis. This applies to the screened family. Proving that the removed contributions sum to zero, supplying the source motions and proving the diagonal and size estimates remain separate obligations.

## Diagonal cells share the action and have two positive terms

[The diagonal mask](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenDiagonal.lean) makes both terms positive and their selected actions equal as codes. [Both searches](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenSameCell.lean) also pass by the same character filter as in the mixed scan. [labelled_diagonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenSameRows.lean) supplies all those facts at each retained row and uses the two positive terms in the original comparison. The remaining hypotheses are the lattice data and the two index checks. The graph and section constructions still have to be related in this case.

## Check a single motion before forming pairs

[The individual checks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenSource.lean) use a common positive block and residue for each output. They require field linearity, integrality and preservation of the form after transport. [Only nonzero original amplitudes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenTerms.lean) need these checks. [Reading them at the two indices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenReadSource.lean) gives [source geometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenRetained.lean) at every retained pair for either mask. This reduction still requires a construction of those individual motions.

## Positivity recovers the full diagonal product

[The mixed search](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenMixedTerms.lean) now uses just the term list. On the diagonal, a [positive term](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePositiveSearch.lean) excludes a shared section because its coupled term would vanish. Both full products therefore give the original weighted trace actions and the two image bounds. [diagonal_data](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenDiagonalData.lean) derives the lattice data under the row's order, similarity, size and source hypotheses if the diagram uses the first action. This still leaves installing that action throughout the scan and proving the two index inequalities.

## Supply the diagonal lattice checks for the whole scan

[The first action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenInstall.lean) is read directly from the key program. [Graph extension](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenGraphRead.lean) preserves the lattice tests since the input cuts and common parameters agree. [stored_diagonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenStoredDiagonal.lean) supplies the tests at any retained pair, using the order, square discriminant, similarity and positivity once for the query. [diagonal_of_terms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenIndexRows.lean) leaves only the two original index checks at each retained row. The individual source motions and these index bounds still need proof.

## Use the single-motion checks in the ordinary orbit proof

[orbit_from_terms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryScreenedOrbit.lean) specializes the ordinary query to the computed scan programs. It uses one test on the original unpaired list and two index checks on the diagonal mask. The common order, square discriminant, similarity, positivity and label bound are proved internally. The theorem still needs the individual motion tests, index bounds, prices and counts, the reference and frame calculations, transports and the other orbit tests. Its output is the screened sum. Identifying that sum with the original one requires cancellation of the removed terms by output and label.

## Compute the index on the original negative projection

[FrameModel.source_tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSourceTests.lean) identifies the scaled test rows with the vertical stack of B X and B for the integral negative projection B and original motion X. Neither the correction nor the similarity appears in the latter matrix. [projection_indices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceProjectionIndex.lean) transfers both a direct factor and a congruence of rows from these matrices to the two original test values. This identity does not itself prove the index bounds.

## Use the original projection in the ordinary index tests

[indices_of_projected](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenProjectionRows.lean) uses the source list and the query positivity to move both index checks to the integral negative projection on the original motions. [orbit_from_terms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryScreenedOrbit.lean) now takes these simpler tests directly. Their factorization or row congruence still has to be proved.

## Reuse a congruence on the whole matrix residue class

[Changing the upper rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRowDisplacement.lean) by multiples of q only changes the quotient. [Padding the change](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRowPadding.lean) gives the correct split into three blocks of upper rows and one block of lower rows. [The residue quotient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceRowResidue.lean) makes the displacement explicit for any integral projection. [at_motion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceProjectionResidue.lean) specializes this to the negative projection for two integral motions with identical codes modulo q p. It still takes a row congruence on one representative.

## Eliminate pairwise index hypotheses using one output congruence

[The output representative](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenRepresentative.lean) is any integral matrix in the prescribed residue class. Require a single congruence on its projected rows [when the diagonal mask is enabled](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenRepresentatives.lean). [The certificate programs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenCertificates.lean) compute both witnesses at each retained pair. [The index choice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenIndexSource.lean) in [orbit_from_terms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryScreenedOrbit.lean) accepts these representatives or direct witnesses. With representatives, the local geometric inputs are on single terms and outputs. The actual congruence, geometry, numerical and frame estimates, and the identification with unscreened sums remain open.

## Allow cancellation across action labels for the total

[Partitioning a matrix sum by labels](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalScreenTotal.lean) preserves its exact code. [The trace total](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenTotal.lean) therefore equals the raw sum if the discarded amplitudes sum to zero at that output. A sign-reversing permutation of the discarded amplitudes suffices even when it changes labels. Constructing this cancellation remains open. This identifies only the total. A comparison of individual pieces would still require cancellation per label.

## Redistribute the discarded amplitudes before cancellation

[Finite redistribution](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixRedistribution.lean) allows two arrays of matrices with the same column totals and different numbers of rows. If the original contributions are the first row sums, it suffices to [exclude nonzero rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixVanish.lean) in the second array. The identity uses finite summation in iPRA. It still needs a choice of the two arrays and a proof of their column balances.

## Recover the full output from sign changes on adapted rows

[The first failed probe](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenSign.lean) suffices to kill a contribution satisfying the sign law. [One discarded index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenDiscarded.lean) gives the failure and the geometry from the same term checks as the orbit bound. [Each adapted row](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenAdapted.lean) may use its own index, with padding allowed. [The original output total](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenRedistribution.lean) follows by changing the distribution of the discarded terms while preserving each column total. The original amplitudes need not vanish separately. The representation by rows, column balances and adapted sign laws still need to be established for the actual family.

## Inert primes as residue classes

[noRoot_of_nonresidue](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/RootlessNonresidue.lean): for a prime q ≡ 3 (mod 4) and an odd prime p ≠ q, both terms, if p is a nonsquare modulo q then X² + q has no root modulo p. The case p ≡ 1 (mod 4) was `noRoot_reciprocal`. The new case p ≡ 3 (mod 4) uses `noRoot_of_square`: there X² + c is rootless when c is a nonzero square, because a root x and a square root w of c give p ∣ x² + w², and the two-squares obstruction forces p ∣ w. Reciprocity for two primes in the class 3 exchanges the two signs. `prime_dvd_prime_eq` (a prime dividing a prime equals it) is stated in the general library; a copy local to one completion module existed.

For a numeral q the hypothesis is a residue class: `noRoot_of_class` (class of p modulo q), `noRoot_progression_three` (class modulo 4q with p ≡ 3 mod 4 returned), `noRoot_three_mod_twelve` (p ≡ 11 mod 12), `noRoot_seven_mod_twenty_eight` (p ≡ 3, 19, 27 mod 28), and `noRoot_one_mod_four` for X² + 1.

[cubic_inert_class, septic_inert_class, lemniscatic_inert_class](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertResidueClasses.lean) restate the inert hypotheses of the curves of discriminant −3, −7 and −4 with these congruences in place of the hypothesis that X² + δ is rootless; the conclusions are unchanged. The prime remains a term. For the discriminant of the determinant proof the same reduction gives the inert primes as the nonsquares modulo that prime, but the curve and its map are not constructed.

Both modules elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for all seventeen theorems.

## Reduce matrix balance to scalar sums of weights

[Distribute each sample](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixWeights.lean) among rows by rational weights. [Equality of the scalar sums](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixWeightBalance.lean) at each sample implies equality of the corresponding matrix totals. [The trace argument](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenWeights.lean) now accepts these scalar identities. If each discarded term is itself a sample, weights summing to one and the adapted sign laws suffice, with no separate expansion of the original rows. The weights and sign actions remain to be constructed.

## Use sign laws at the original indices without selecting representatives

[Groups of matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGroupVanish.lean) vanish if each nonzero term forces its own group to vanish. [The trace specialization](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenGroupSigns.lean) requires a sign law for the group sum at that term's first failed probe. Any bounded partition suffices for the total. Using the actual action labels gives equality on individual pieces as well. No representatives or extra geometry are needed. The sign law for the chosen groups remains an input.

## The split primes of the same quadratic field

[neg_sign_reciprocal](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/QuadraticSplitting.lean) is (−q/p) = (p/q) in the library's sign bits: for a prime q ≡ 3 (mod 4) and an odd prime p ≠ q, both terms, `signBit p ((p−1)q) = signBit q p`. The proof takes the sign of p − 1 from the first supplementary law and the sign of q from reciprocity in its two class forms, and multiplies them with `sign_mul_zz`, `sign_mul_zo`, `sign_mul_oz`, `sign_mul_oo`, which restate `ResidueCharacter.rb_mul` for the sign bit.

`root_of_residue`: if p is a square modulo q, some x < p has p ∣ x² + q. The witness is the bounded search for a square root of (p−1)q. `nonresidue_of_noRoot` is the converse of `noRoot_of_nonresidue`. So for such q the primes p at which X² + q has a root are exactly the squares modulo q, as a statement about a prime given by a term. The statement gives a root modulo p only; the lift to a prime power and its use in the ordinary case are not part of it.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the seven theorems.

## Use the unscreened cutoff estimate in the ordinary query

[Equal approximations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFamilyAgreement.lean) have equal defect Gram codes, so [the cutoff inequality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitCutoffAgreement.lean) transfers with its exact denominator. [The grouped sign laws at every output](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenCutoff.lean) allow [orbit_from_terms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryScreenedOrbit.lean) to accept the original list's cutoff estimate. [The choice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenCutoffSource.lean) affects only this estimate. The screened estimate is still accepted directly. The two scans and the open diagonal use the screened pieces in both cases. Constructing the motion data, sign actions and actual cutoff bound remains open.

## A square root of −δ in the packets at a split prime

[split_speed](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/SplitSpeed.lean): for a prime p not dividing 2δ and a number x with p ∣ x² + δ, every coefficient packet modulo p^k (k ≥ 1, any degree and relation) contains α = `splitSpeed p k F R S δ x` with α·α = −δ, 1·α = α and α = x·1 + p·C. It is `padic_square_root` started at the scalar x; the inverses of 2 and x modulo p are the computed ones. This is the counterpart of `translated_speed`, which adjoins the root where X² + δ has none.

`split_speed_of_residue` takes the root from `root_of_residue`: for a prime q ≡ 3 (mod 4) and an odd prime p ≠ q that is a square modulo q, every packet modulo p^k contains a square root of −q. Both primes are terms. The statement supplies the speed only; no curve action at a split prime is derived from it.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both theorems.

## Restrict the index permutation to one group

[Extend a permutation of a fiber](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalFiberPermutation.lean) by the identity outside the fiber. [A change of sign within the group](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGroupReversal.lean) suffices for its sum. [At the first failed probe](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagFiberAction.lean) the index programs receive the matrices of the common motion. [The resulting tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenGroupActions.lean) imply the partition hypothesis of the ordinary cutoff proof. The actual programs must still preserve the group, invert each other there and change the signs of the discarded contributions.

## The splitting law at a numeral discriminant

[noRoot_numeral_nonresidue, root_numeral_residue, neg_sign_numeral](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/NumeralSplitting.lean) are the splitting law of X² + q for a numeral prime q with q % 4 = 3: the primality of `num q` and its two parities follow from the numeral (`numeral_class_three`), so the only hypotheses are on the prime p, which is a term: p is an odd prime, p ≠ q, and the sign of p modulo q. `nat_prime_9239` proves that 9239 is prime, and `noRoot_9239`, `root_9239` are the instances: X² + 9239 has no root modulo p when p is a nonsquare modulo 9239, and has an explicit root when p is a square.

These are statements about the quadratic field only. The curve with this discriminant is not constructed.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the seven theorems.

## Change the phases only on the support of an adapted row

[A weight of rational value zero](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightReversal.lean) allows arbitrary sample matrices. [Testing that value](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightSupport.lean) instead of the raw code identifies the support. [Extend the inverse maps by the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedPermutation.lean) to change variables in the row sum. [The weighted phase calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseWeightedMoves.lean) now needs metric transport, inverse changes of sample and a relative half turn of the two columns only at nonzero weights. These conditions still need a realization for the trace family.

## The extension, speed and generator at the nonsquare primes of a numeral discriminant

[inert_seeds_nonresidue](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InertSeedsNonresidue.lean) is `translated_inert_seeds` with δ a numeral prime t ≡ 3 (mod 4) and the hypothesis that X² + δ is rootless replaced by: p is an odd prime, p ≠ t, and p is a nonsquare modulo t. The ten conclusions are unchanged: the two maps of the coefficient extension, the speed α with α² = −δ fixed by the unit, the generator with its inverse norm residue and its residue test of order p² − 1, and the conditions on its coordinates. `inert_seeds_9239` is the instance t = 9239. The prime p is a term.

This covers three of the inert inputs (extension, speed, generator) for that discriminant. The action of the speed on a curve and the theta data are not touched.

Elaborated alone against cached imports at the first attempt, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both theorems; no declaration of either name elsewhere in the tree (`name_gate.py`).

## Use the weights to discard rows

[Apply a row test to each scalar weight](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOmittedWeights.lean). If the original rows agree entrywise with weighted sums, [the discarded part](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOmittedRows.lean) agrees with the sums using the filtered weights. Neither the samples nor the index bounds change. This removes the need for a separate representation of the discarded rows in the scalar balance argument. The representation of the original rows and the balance still need proofs.

## Use a different motion for an adapted row

[The position argument](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenSign.lean) uses linearity and the metric identity. Integrality, residue and volume need only be checked where other parts of the proof require them. At the first failed flag position, [an action on nonzero weights](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFlagWeightedAction.lean) forces [the adapted correlation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenPhaseAction.lean) to vanish. The adapted motion may differ from every motion of the original list. This result needs the isometry and sample action on each nonzero row that fails the test.

## Apply the raw cutoff after changing the weights of the samples

[At each output](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenPhaseTotal.lean), write the original rows as weighted phase correlations. Balance the discarded weights sample by sample against those of a second list. Its failed motions act on the support of the adapted weights. [This transfers the cutoff bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenPhaseCutoff.lean) to the screened pieces. The [ordinary orbit theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryScreenedOrbit.lean) accepts this option through [CutoffSource.phases](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenCutoffSource.lean). It still needs the sample representation, scalar balance, isometries, phase actions and actual bound.

## Compute balanced weights by assigning each contribution to a row

[Grouping rational weights by a finite map](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalFiberSum.lean) preserves their sum as a code. [The assignment can vary with the sample](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRoutedWeights.lean). Supply the original length, a bound for the labels, and a proof that every input sent to a row excluded by the second mask has weight zero. The resulting scalar balance requires no separate sum comparison. This construction does not ensure that the new weights admit the desired phase actions.

## Compute a representative for every weight

[Include the screen bit in the key](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightRepresentatives.lean). Each input goes to a bounded representative of its key with the same bit. Thus a discarded contribution cannot be lost by the second screen. The key may depend on the sample. [The resulting phase programs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenPhasePrograms.lean) compute the original rows and collect the adapted weights on the same motion list. With these programs the phase checks of the cutoff argument reduce to the four length readings and the actions. A key yielding those actions, the sample data and the cutoff estimate still have to be supplied.

## Check only the forward change of sample

Extend the maps by the identity outside a fiber. [The finite pigeonhole argument](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalFiberInverse.lean) proves that the forward map reaches every index of that fiber when it stays inside and has a left inverse. Thus [the group test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGroupReversal.lean) needs only the forward law. For [phase samples](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseWeightedMoves.lean), a weight of nonzero rational value must be preserved in the forward direction, with an in-range image and a left inverse. No second weight comparison is required. The forward comparison and phase equations remain to be realized.

## Entries of jets do not depend on the truncation length

[jet_power_length, taylor_at_length, eval_jet_length](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationLength.lean): for two lengths N, M above j, the jets `jetPower … N A m` and `jetPower … M A m` agree through j, and likewise the Taylor sums and the evaluations `evalJet … d N Z E`, `evalJet … d M Z E`. The existing prefix lemmas compare two arguments at one length; these compare two lengths at one argument. `eval_jet_restrict` joins the two: E(Z) at length N and E(Z') at length M have the same entries of index at most j when Z and Z' agree through j.

The statements need the `Coefficients` interface only, with no hypothesis on the packet. Independence of the degree bound d is in the next entry. The restriction of a curve action to a shorter length, which would extend `ramified_quadratic_action` below 2p² + 2p, is not written: it also needs a reduction of the precision.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the four theorems; no clash of names in the tree (`name_gate.py`).

## Construct both maps for cyclic changes of sample

[Translate by any computed displacement](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalCyclicPrograms.lean) modulo the length. The reverse program uses the complement of the reduced displacement. An index in range implies that the length is positive. [The phase action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseCyclicMoves.lean) therefore needs only the forward weight and phase equations at the nonzero weights. The application still needs a displacement satisfying them.

## Track one class across samples

[The first matching row](../../../Derivations/Lean/IPRADerivations/Foundations/FiniteKeyFiber.lean) depends only on the set of matching indices. If the class of one destination is preserved, [adding the screen bit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightTransfer.lean) still preserves which terms reach that destination. [Its collected weights agree as codes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightClassSum.lean) provided the discarded weights in that class agree as rationals. Labels can change, as can every other class. The application needs this comparison at the translates of the nonzero samples.

## Read the phase conditions at the original contributing rows

[Bounded search after embedding](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/RationalIdentities/RationalNonzeroSummand.lean) finds a rationally nonzero summand. Hence a nonzero collected weight [identifies a discarded input](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightWitness.lean) with nonzero weight at the same sample. [The cyclic phase action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseClassMoves.lean) follows by checking the destination class, its discarded weights, and phase transport at such inputs. The class and phase checks still need proofs for the actual data.

## Terms of high degree do not change the low entries of an evaluation

[taylor_at_more, eval_jet_more](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/EvaluationExtraTerms.lean): if Z has no constant term, the Taylor sums with m + 1 and with m + 1 + t terms agree through j ≤ m, and E(Z) computed with degree bounds d and d + t agrees through j ≤ d. The term of degree k vanishes below index k by `jet_vanish_power`, and adding a zero vector does not change an entry because every entry of a sum with at least one term is a reduced vector (`coeff_add_reduced_any`). The only hypothesis on the packet is 1 ≤ q.

`eval_jet_shorter` combines this with the previous entry: E(Z) at length N and degree bound d + t, and E(Z') at length M and degree bound d, agree through j whenever j < N, j < M, j ≤ d and Z, Z' agree through j. This is the restriction of an identity between evaluations to a shorter length. Its use for a curve action still needs the same statement for the translated coordinate and the reduction of the precision.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the four theorems; no clash of names in the tree (`name_gate.py`).

## Allow arbitrary common phase exponents

[Reduce shifts modulo the full period](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicPeriod.lean) and compose them by addition. [All shifts preserve the phase metric](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicRotations.lean). In particular [the phase comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseProducts.lean) now needs a positive half-period without a bound on the exponent. [Tensoring a base matrix with a signed basis column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNegacyclicColumns.lean) reduces its transport equation to the base matrix equation and an exponent congruence. The actual base transport and increments remain to be supplied.

## Compute the increments of linear phases

[Multiplication by a frequency](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/CyclicFrequency.lean) respects a cyclic change of sample if a full turn contributes zero. [For two phased matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseFrequencies.lean), it now suffices that their increments differ by half a period and that the base matrices transform under a common isometry. This still needs a suitable displacement preserving the scalar weights and the base equations.

## Separate unequal frequencies by a computed shift

[Stop one step before a residue first vanishes under doubling](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/DyadicDisplacement.lean). For a nonzero residue modulo twice the half-period that step gives the half-period, provided a power of two covers the modulus. [Apply this to the difference of two frequencies](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/DyadicFrequency.lean) to compute the shift with the required relative sign on a dyadic grid. Choosing the grid and proving the invariances for the actual samples remain open.

## Construct the phase action on a dyadic grid

[Separate the two frequencies](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseDyadic.lean) and [compute the motion programs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseDyadicPrograms.lean) from the common output parameters. For distinct frequencies modulo the sample count, the metric and two base matrices need just the unphased transport equations. The argument applies to this grid choice. It does not construct the underlying matrices or establish weight preservation.

## Cancel a collected row on the dyadic grid

[The collected matrix sum vanishes](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseDyadicClasses.lean) when each original contributor passes the class and weight comparison, the frequency inequality, and the three base matrix tests. In particular an empty row needs no frequency inequality. The tests concern the chosen sample data and must still be verified for the ordinary query.

## Transfer discarded rows between samples

[Reindex a sum by rational value](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalReindexValues.lean) even when denominators change. [Sum the weights across all rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightAggregate.lean) before applying a sample shift. [A left inverse on discarded indices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOmittedPermutation.lean) suffices to preserve this total if the shifted weights agree after moving the row. This allows nonzero discarded row sums to cancel one another.

## Cancel the whole discarded sum by one shift of the samples

[The matrix sum](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseDyadicExchange.lean) now vanishes under a row transfer and a phase shift where the total discarded weight is nonzero. [Compute all raw rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseRows.lean) and [choose the dyadic grid for each output separately](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPhaseDyadicTable.lean). There is no common sample count to supply across outputs. The exchanges and unphased matrices are still inputs.

## Use a different grid at every trace output

[Prove the direct orbit cutoff test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceScreenDyadic.lean) for a computed dyadic table from its raw estimate and the simultaneous exchanges. The table determines both the screened pieces and the original sum in this test. The other estimates of the ordinary orbit proof still concern those screened pieces. The raw estimate and the exchange tests remain to be proved for the intended data.

## Pay for all residue matrices at the ordinary query

[Bound the number of matrix codes](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeBudget.lean) and [apply the bound to the actual level primes](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCutoffBudget.lean). Under the supply guard and the existing request bound, b^40 times (qp)^(d²f) is at most b^(k³f). This uses a single copy of the cubic power, even when singular matrices are included. One still needs a count or encoding of the outputs and the estimate for each output.

## Restriction of a curve action to a shorter length

[curve_action_shorter](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveActionRestriction.lean): `projectedCurveAction p k D I J R S U T (d + t) a P b f` implies `projectedCurveAction p k D I J R S U T d a P b f`, for a prime p, 2 ≤ p^k, 1 ≤ D, R below q^D and 1 ≤ d. The modulus p^k and the series f are unchanged. The three parts: the translated coordinate at the length d is the prefix of the one at the length d + t (`translated_coordinate_through`, from row i of the curve history, which does not depend on the length); the identity Y(Pt) = f(Y) restricts by `eval_jet_shorter`, since Y has no constant term (`realization_shorter`); the vanishing and the leading entry of the reduced series are entries of index at most the shorter length.

With `ramified_quadratic_action`, which needs a length of at least 2p² + 2p below the precision k, this gives the ramified action at every shorter length for the same k. The criteria take the precision 2d for the length d, so the lengths d with d ≤ p² + p are still not covered: they need a reduction of the precision as well.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the four theorems; no clash of names in the tree (`name_gate.py`).

## Reduce the orbit cutoff to pointwise rational errors

[Sum bounds on selected indices](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/UniformCutoff.lean) and [clear the matrix norms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFamilyCutoff.lean) after the estimates. [The compression error](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitPointwise.lean) needs a bound only at unlisted outputs. [At the ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPointwiseCutoff.lean) any filtered list of matrix codes fits the count. It remains to realize the intended group and bound the squared error of one output times b^(k³f) by the identity amount.

## Compute the dual action at each place

[Rows solving the coordinate equations](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixDualBasis.lean) invert the transpose over packed residue vectors. [Search for these rows](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixDualSearch.lean) at each output and place. Injectivity of the original matrices then gives the adjoint test of the orbit argument. This works with the slot payload used for the first level prime.

## Compute dual transports from the original action

[Pair the two proposed dual vectors with a preimage of each coordinate](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixDualTransport.lean). [Derive both the dual transport and the adjoint identity](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixDualAction.lean) when the original matrices are injective, the relative indices lie in range and the original transport holds. The primal matrices and their multiplication law remain to be constructed.

## Remove the injectivity tests for a regular action

When the origin is the identity and the action uses the same table, [each matrix has a right inverse in the list](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRegularAction.lean). The inverse in turn has a right inverse. This gives a left inverse and proves injectivity at every slot. The original multiplication law, the identity and the range of relative indices now suffice for both transports and the adjoint test.

## Compute products within the single-matrix budget

[Pack the rows in radix q^d](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeAction.lean). Testing on basis vectors recovers every digit, so equal actions imply equal bounded codes. [Use the transpose pairing to compute matrix multiplication](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeProduct.lean) within the same bound and prove associativity. These formulas work over composite moduli as well.

## Compute the relative product at a single place

[Look up the pair of products at the identity pair](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeInverse.lean) to avoid storing a second matrix. [The accepted codes are closed under multiplication and inverse](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeRelative.lean), and multiplying by A undoes the relative product A⁻¹B in both orders. The vector transport now holds at a single matrix slot. The simultaneous list and its indexing are still needed.

## Translate the complete tuple at one modulus

[The origin stores an identity matrix in every slot](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeTuple.lean). [Pack the forward or inverse product at every place](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeTranslation.lean) and recover each product by reading the corresponding digit. Either translation undoes the other on valid tuples. It remains to pair the two moduli and enumerate their simultaneous codes.

## Use the same relative index for the two moduli

[The quotient and remainder store both matrix tuples below (qp)^(d²f)](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodePair.lean), the exact capacity in the ordinary query. [Translation on those simultaneous codes is invertible](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeSimultaneous.lean) and the same relative code gives the two transport identities on vectors at every slot. This result is on valid codes. The filtered list still needs to pass these laws to its ranks.

## Test all the slots and put the identity first

[Move the transposition used in the neighbor basis calculation to Combinatorics](../../../Derivations/Lean/IPRADerivations/Combinatorics/IndexSwap.lean) and allow any upper bound. [Check the inverse identities at all slots by a bounded product](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeTest.lean). [Exchange the identity with zero before filtering](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeFilter.lean). The test accepts precisely the indices whose exchanged codes are valid.

## The exponential weights at two precisions

[scalar_residue_precision, weight_precision](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/PrimeDivisibility/ExponentialWeightPrecision.lean): for j ≤ k, the residue modulo p^k of a rational that is integral at p reduces modulo p^j to its residue modulo p^j, and so the weights `weight p k d m` and `weight p j d m` (the residues of p^d/(p^m m!)) are congruent modulo p^j when 2m ≤ d. Both residues agree with the rational to precision j (`scalar_residue`, `sDivisible_mono`).

This is the first ingredient of a change of precision for the cleared curve coordinate, whose entry of index i is the weight p^i/i! times a row of the curve history. The transport of the history along a reduction of the modulus is in the next entry.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both theorems; no clash of names in the tree (`name_gate.py`).

## Translate the ranks of the retained simultaneous tuples

[The joint identity has rank zero and the list is nonempty](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeEnumeration.lean). Selection and ranking undo one another on the retained indices and valid codes. [Transport both multiplication directions through this correspondence](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeRanks.lean) to get bounded permutations on the list itself. The slot action must still read these codes and choose the two starting frames.

## Allow distinct initial frames for the two actions

[Verify the orbit permutation and relative range checks](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodePermutation.lean). [Read either factor of the simultaneous tuple as a table of rows](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeRows.lean). The identity fixes the [dual coordinates too](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixDualNeutral.lean). [Apply a fixed starting matrix before the action](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixSeedTransport.lean) to change the initial frame while preserving the transport equations. Using the first coordinate on both sides would give a nonzero pairing at the identity.

## Transport both coordinate tables and start with a zero pairing

[The retained ranks act at both moduli](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeTransport.lean). [Extend the payload](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRowPayload.lean) for the frame width and the norm. [Use a dual frame with the first rows zero](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixSplitFrame.lean) so the first pairing vanishes at the identity. [Propagate that vanishing to each listed inverse preserving the first line](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixFirstLine.lean) by transporting the pairing. This gives a sufficient criterion on the list, independent of its size or injectivity.

## Construct the two action tables with their dual frames

[The inverse of the identity preserves every vector](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixOriginLine.lean). [Build the dual table and its transport from the regular action](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixFrameLaws.lean) and then [supply the frame laws at the two moduli](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodeFrames.lean) from the filtered enumeration. This includes the initial frame correction. The action on the rational ambient space is a separate input.

## Filter a proposed exceptional list by a test of the original matrices

[Compute the putative scalar as digit zero of the inverse image](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixLineFilter.lean) and [replace failures with the identity rank](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixLineListing.lean). [Any scalar witness suffices to preserve membership](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixLineWitness.lean). The test is equivalent to the preservation of the first line at every place. The estimates on unlisted entries must still be proved for this filtered list.

## Discharge the exceptional first-pairing test

[For any list and length, the guarded list gives the required zero first pairings](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitMatrixList.lean) on the actual simultaneous matrix enumeration. [Separate the open diagonal inequality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitPairBounds.lean) so it and the cutoff can be supplied independently. Guarding a list does not prove either estimate.

## The cleared coordinate and a curve action at a lower precision

[curve_map_prefix_modulus, jet_map_curve_y_modulus](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveMapModulus.lean) are `curve_map_prefix` and `jet_map_curve_y` for a coefficient homomorphism whose target packet has another modulus Q. The proofs are those of `CurveMapStep` and `CurveMap`, whose auxiliary lemmas already take two moduli; one hypothesis is new, (q − 1) mod Q = Q − 1, because the curve equation contains the scalar q − 1. It holds when Q divides q.

[translated_coordinate_precision](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurvePrecision.lean): for a coefficient homomorphism f from a packet modulo p^k to a packet modulo p^j, j ≤ k, the image under f of the translated coordinate of the curve a at precision k is the translated coordinate of the curve f(a) at precision j. Entry i is the weight p^i/i! times row i of the history; the history is transported by the lemma above and the weights at the two precisions are congruent modulo p^j (`weight_precision`). `realization_precision`: an action Y(Pt) = g(Y) at precision k gives Y(f(P)t) = f(g)(Y) at precision j, by `jet_map_rescale` and `jet_map_eval`.

With `curve_action_shorter` this changes the length and the precision of a realized action. Not done: the same for the whole of `projectedCurveAction` (its second half reads the series reduced modulo p), and the identification of the reduced packet and multiplier with those of the ramified criterion at the lower precision.

Both modules elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the eight theorems; no clash of names in the tree (`name_gate.py`).

## Install the simultaneous residue group in the ordinary query

[Use the filtered group at the two actual primes and all places](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMatrixOrbit.lean). The order, relative index, four coordinate tables, transports, adjoint identity and first-pairing tests are derived. The list checks the proposed exceptional ranks before the mixed scan and cutoff. Geometry, counts, the open diagonal, cutoff, trace terms, indices, prices and moment certificates remain inputs. A rational representation acting on the ambient space is still required for the bound.

## Compose the permutations on retained indices

[Matrix associativity holds on the simultaneous tuples](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleAssociativity.lean) by reading one place at a time. [Pass this identity to the retained ranks](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankAssociativity.lean). The inverse translation by a product gh reads a function first at the inverse translate by g, then by h.

## Compute the rational matrices of index permutations

[Build a matrix by selecting rows of the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationMatrix.lean). [Composition follows from the two index maps](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationComposition.lean). [The transpose represents the inverse permutation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationIsometry.lean), giving an isometry for the identity metric. These calculations apply to an ambient function space before restricting to invariant subspaces.

## Repeat a permutation on an arbitrary number of copies

[Separate the copy number from the index inside a block](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalBlockPermutation.lean) by division with remainder. [Use the resulting permutation as a rational matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularPermutation.lean). The product rule and preservation of squared length follow from the index laws for one copy.

## Realize the ambient action for the simultaneous matrices

[Prove the left action and isometry formulas](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularMatrixGroup.lean) for the actual list of simultaneous invertible residue matrices. The two modulus bounds suffice. The number of copies, dimensions and number of places can all vary. This gives the action on the full space of functions. Restriction to any proposed smaller space requires a proof of invariance.

## Restrict operators to the image of a commuting projector

[Right multiplication by a permutation reads the inverse column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationCommutation.lean). Consequently a matrix commutes with a permutation precisely when its entries are invariant under simultaneous reindexing. [For a projector factored as BL, the coordinate matrix of U is LUB](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInvariantSubspace.lean). Show that it intertwines with the inclusion B, respects products and preserves the pullback of the ambient metric whenever U is an isometry. Orthogonality of the projector is unnecessary.

## A curve action at a lower precision and a shorter length

[curve_action_precision, curve_action_shorter_precision](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveActionPrecision.lean): let φ be the reduction of a packet modulo p^k to a packet modulo p^j, 1 ≤ j ≤ k, given by `projectBody` with data (p^j, D) and assumed to be a coefficient homomorphism. Then `projectedCurveAction p k D I J R S U T (d + t) a P b g` implies `projectedCurveAction p j D I J r s U T d φ(a) φ(P) b φ(g)`, for J ≤ D and 1 ≤ d. The identity Y(Pt) = g(Y) passes by `realization_precision`; the conditions on the series reduced modulo p pass because reducing modulo p^j first does not change a reduction modulo p ([shrink_scalar_modulus, project_jet_modulus_at](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/ProjectModulus.lean)); the length is shortened by `curve_action_shorter`.

So an action established at one long length and high precision gives the action at every shorter length and lower precision, in terms of the reduced packet, curve, multiplier and series. For the ramified criterion the reduced packet and multiplier are identified in the next entry.

Both modules elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the four theorems; no clash of names in the tree (`name_gate.py`).

## Compute coordinates on the image of an idempotent

[Select original columns of the idempotent E and compute the retraction L](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalIdempotentBasis.lean). With B the resulting basis, BL = E and LB = I. The selected rank equals the trace. [Apply restriction to every member of a commuting action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInvariantAction.lean). Its index permutations are unchanged.

## Reduce simultaneous translation to a relative index

[Translating both arguments leaves their relative group element unchanged](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankDifference.lean). This holds for either direction of translation. [On repeated copies, use the two block numbers and the relative index as a key](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalBlockDifference.lean). Translating within each block leaves this key unchanged.

## Share the Gaussian compression and induced action lemmas

Move [rectangular compression](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadRectangularCompression.lean), [the product identities](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadInducedIdentity.lean) and [the induced isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadInducedProjection.lean) into linear algebra. These Gaussian calculations use the coisometry assumption. The rational construction uses an arbitrary basis and pulls the metric back instead.

## Build rectangular kernels on the paired group

[Simultaneous reindexing of a rectangular matrix gives both the forward and transpose identities](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationIntertwining.lean). [Construct the matrix entry by entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularKernel.lean) from any function of the row copy, the column copy and the relative group element. All such matrices satisfy the identities, even with distinct numbers of copies. Square kernels commute with the group action.

## Construct a representation from a list of generators

[An operator and its transpose preserving a column span commute with the orthogonal projector onto it](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCommutingRange.lean). [Compute the metric and the restricted action on a selected basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSelectedAction.lean). [Apply both facts to the rectangular relative kernel of the paired matrix group](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularSpan.lean). The entries can be arbitrary and redundant. The two modulus bounds suffice for all four metric and action tests. This still leaves the identification of the required space and estimates for the specific input columns.

## The ramified action at every length

[ramified_quadratic_action_at](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RamifiedPrecision.lean) has the hypothesis of `ramified_quadratic_action`, the action of √−p over the quadratic packet with a series g₀, at one length e + t ≥ 2p² + 2p and precision k > e + t. It concludes b ≢ 0 modulo p and `scalarCurveAction p m D I R S e a P b f` for some series f, at the length e ≥ 1 and any precision m with 1 ≤ m ≤ k, where R, P, a are the weighted relation with unit −1/b², the multiplier (−b)X^I and the scalar curve parameter formed at precision m. So the restriction 2p² + 2p ≤ d of `ramified_quadratic_action` is no longer a restriction on the length at which the action is used, only on the length at which the action over the quadratic packet must be given.

The proof reduces the action by `curve_action_shorter_precision` and identifies the reduced objects: `inverse_precision` (the computed inverse of b modulo p^k reduces to the one modulo p^m), `ramified_unit_precision`, `weighted_root_precision` (the weighted relation reduces to the weighted relation with any congruent unit), and the images of scalars and of powers of the generator under the reduction.

The series f at precision m is the reduction of the one at precision k; the theorem gives its existence, which is what the criteria take. The action over the quadratic packet itself is still a hypothesis.

Elaborated alone against cached imports at the first attempt, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the five theorems; no clash of names in the tree (`name_gate.py`).

## Transfer the bounds on the generators to a basis

[The identity rank translates to each rank of the group](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankOrigin.lean). [An intertwining isometry preserves the length of the corresponding column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationLength.lean). [It therefore suffices to bound the identity column of each block of a relative kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularLength.lean). The same squared length bound holds on every column of the basis used for the restricted action. This step does not bound the original generators.

## Transport a local condition on a column

[Row selection preserves integrality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationEntries.lean) and the matrices of a permutation and its inverse form a unimodular pair at every prime. [A local map intertwining translation with an integral operator transports the original test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutationIntegral.lean). [Check the resulting matrix one column at a time and select the basis over the rationals](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalIntegralBasis.lean).

## Use one basis for the metric and every local map

[Transfer the local image tests from the identity columns to the full selected basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularIntegral.lean) whenever translations act integrally on the output. [For a local map given by a second relative kernel the action is automatic](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularReadout.lean). The theorem `short_integral` derives a uniform squared length bound and integrality of the local image on exactly the same basis. Only the input kernel determines the basis. The tests on its original generators remain hypotheses.

## Transfer Gaussian size bounds to the general library

[Bound the Gram diagonal of a column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisShortSquared.lean) and [pass from a Gaussian bound to a rational inequality](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/OrderBounds/SpreadBasisShortScalar.lean) in the analysis library. Both proofs use only the entries of the matrix or the individual scalar.

## Read the integer represented by a Gaussian code

[Extract the two normalized parts](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/Embeddings/GaussianIntegerReading.lean) and [bound their sum by the magnitude bound](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/OrderBounds/GaussianIntegerParts.lean). These arithmetic operations now depend only on Gaussian and integer arithmetic and elementary projection bounds.

## Attain all local denominator costs with one matrix

[The first block of an integral basis of the graph](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGraphIndex.lean) clears the rational map over the integers. Every local clearing factors through that same first block by an integral map at the prime. Comparing determinants in both directions gives the exact valuation `clearCost` for each prime. This eliminates a choice of a different basis for each prime in this step.

## Rational columns from Gaussian integer tables

[Read a rational integer matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGaussianIntegerTable.lean) and [compare the two transpose kernels](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGaussianIntegerSpan.lean). Recoding each Gaussian entry leaves row dot products unchanged. This proves that full row rank survives the conversion without requiring canonical input codes. For a rational map with b rows, [an entry bound H on its image gives squared length at most b H² in its induced metric](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEmbeddedLength.lean).

## Share the Gaussian pivot selection argument

[Appending a spanning family preserves full row rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisSpan.lean). The [basis selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisChoice.lean), [projection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisProjection.lean) and [lift](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisLift.lean) work with arbitrary input matrices. Move these results to linear algebra while retaining the specific coefficient comparison in the application.

## Copy a spanning table over a finite group

[The relative kernel supported at the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularDelta.lean) is the Kronecker product with the identity. [Its column lengths agree with the original lengths in the copied metric](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalIdentityTensorBounds.lean), and an integral product remains integral at each prime. [Compute a rational right inverse from full row rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFullRows.lean) and preserve both row and column rank under this construction.

## Entries of table powers and table evaluations do not depend on the length

[table_power_agree, table_taylor_agree, eval_table_agree](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableLength.lean) are the counterparts, for divided-power tables, of `jet_power_length` and `eval_jet_restrict`: if Z and Z' agree through j and j < N, j < M, then Z^m at length N and Z'^m at length M agree through j, and so do the Taylor sums and the evaluations A(Z), A(Z'). The product of tables is the binomial convolution, whose entry formula has no length in it (`table_mul_at`), and `binomial_convolution_congr` reads the factors through the index only.

Intended use: restricting an identity of the table ring that contains evaluations, such as the theta test of a curve, to a shorter table with `TableRing.restrict`. That restriction is not written.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the three theorems; no clash of names in the tree (`name_gate.py`).

## Compare the two products entry by entry

[Apply a rational map after integer reading](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGaussianIntegerProduct.lean). Every entry of the result embeds as the original Gaussian product since multiplication ignores canonical recoding. Also [read signed pairs into a matrix of denominator one](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSignedTable.lean) and [recover rank from a Gaussian left inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianLeftRank.lean). The filling application uses both general facts.

## Select short columns once, or use a rectangular list

[Select an independent square subfamily](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSpanningBasis.lean) by the original column indices. The same indices preserve every metric bound and every integral image. The selected matrix is nonsingular. Alternatively, [allow all the columns as inputs to the cyclic pool](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicSpanning.lean). A computed right inverse preserves the comparison factor, and integral input columns preserve a local clearing budget under right multiplication.

## A short square basis in the reference filling metric

[Read the marked polynomial coefficients as a rational integer table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisRationalColumns.lean). The marking search gives a computed right inverse. [Applying the selected filling](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisRationalBounds.lean) gives integral entries bounded in magnitude by H = q raised to the total height. [For an occupied cell select a square basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisRationalSquare.lean) retaining the original columns. The induced metric is positive definite, the filled basis has integer entries, and each squared length is at most b H² for b filling rows. This proves the bound for one unweighted filling. Integrality in the class-dependent lattices, the lift and its common local expansion remain separate obligations.

## Measure the same rectangular pool after cyclic differences

[Transfer column lengths between an induced metric and the actual image](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicColumnBound.lean), then apply the cyclic length estimate to each input column. [Measure the translates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicImageCaps.lean) at a price of four per difference in squared length. When the action preserves the measurement form, one test before translation suffices.

## The theta test of a curve restricts to a shorter table

[curve_theta_restrict](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveThetaRestriction.lean): from `curveThetaTest c a b z k m P e` at the table length `c.N`, the test `curveThetaTest (atLength c i) a b z k m P (restrict c i hi e)` at every length i ≤ c.N, same modulus. The ring map `TableRing.restrict` is applied to the identity; each table of the test computed at the long length has the same entries below i as the one computed at the short length (the x column by `curve_history_through`, its rescaling entrywise, the three evaluations of P and its derivatives by `eval_table_agree`), so `of_table_prefix` identifies their classes.

This is the theta counterpart of `curve_action_shorter`. Not done: the change of modulus for the theta test (the action has it in `curve_action_precision`), and the combination of the two into a restriction of the whole certificate of the inert criterion.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate.py`).

## Reflect an integral section and its local tests

[The table of Gaussian signed scalars](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSignedTable.lean) agrees entrywise with the embedding of its rational reading. [An identity in the signed certificate therefore gives an integral rational right inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGaussianIntegerSection.lean). [An integral family admitting an integral right inverse preserves the exact local cost](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSplitClearing.lean). For a well-formed map, integrality on the family is equivalent to integrality on the full lattice.

## The marked coefficients generate the entire integer lattice

[Read the signed section from the successful marking search](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisIntegralSection.lean). Multiplication by the rectangular generator table preserves the exact local cost of any rational map. For a well-formed map the local integrality tests are equivalent. This concerns the whole list. An independent square sublist need not generate the same lattice over the integers. For class-dependent changes of coordinates, [transport both estimates via a commuting square](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEmbeddedProduct.lean). [Orthogonal projection cannot increase the resulting length](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrthogonalCap.lean).

## Move the local test to the action on the filling rows

[Apply a class change of coordinates to the actual marked columns](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisClassAction.lean). If the change has a right inverse, the columns still span. For a coordinate action A and a filling action E satisfying F A = E F, the length estimate uses only the entries of E and the filled polynomial bound. An integral composite L E suffices for the local test on the selected basis. This permits cancellation of denominators. The exact cost on the rectangular list reduces to the cost of the coordinate map composed with A. Constructing the required class actions and proving their bounds are still necessary.

## Share the signed table reader and its interpretation

[Encode a finite table of signed integers and recover its entries in the standard model](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/StandardModel/StandardGaussianSignedTable.lean). [The relation between scalar and signed pair readings](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSignedTable.lean) now lives beside the object-language table. The certificate construction stays in the filling application.

## Feed a short spanning list to cyclic orbit selection

[Bound the cyclic differences in the unprojected metric, then project and translate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectedCyclicCaps.lean). Under a scaled isometric measurement the resulting price is the initial squared bound times four per difference and the measurement scale. [The orbit theorem now accepts any locally integral spanning list](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean). The clearing budget is required on the original pool before inserting the list. This route still requires the moment and orbit hypotheses, the unprojected metric calculation and a bound on the clearing cost of the map.

## Compute the class action from a substitution on generators

[Restrict an injective endomorphism to a full column space](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInvariantCoordinates.lean). Forward invariance suffices for the computed restriction to be invertible. [Verify the invariance on any spanning list](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInvariantGenerators.lean). If W has an integral section R and the substitution on the list is M, the coordinate action is W M R. [Its clearing cost is at most that of M](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalInvariantCost.lean).

## Derive the action on the marked rows

[Compute the change on the coordinates of the actual marked table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSubstitution.lean). If the ambient action sends the polynomial image X to X M, its coordinate cost is bounded by that of M. For an injective ambient map the same substitution yields the required coordinate inverse. With entry bounds and an integral composite with the local test, this gives a short square basis. The underlying substitution identity and the bounds on the class-specific ambient matrices still have to be proved.

## A coefficient homomorphism induces a ring homomorphism of table rings; transport of the theta test

Three general modules in `Algebra/DividedPowers`.

- [TableCoefficientMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableCoefficientMap.lean): for a `coeffHom f` from the packet of `c` to the packet of `b` and `b.N ≤ c.N`, applying `f` to every entry is a ring homomorphism `coefficientMap : Carrier c →+* Carrier b`. The modulus, the packet and the length may all change; `restrict` is the case of the identity map. Value rules: `coefficientMap_table`, `coefficientMap_table_long` (the map applied at any length ≥ b.N), `coefficientMap_constant`, `coefficientMap_slope` (the slope of A goes to the slope of `jetMap f (succ c.N) x A`). Before this the table ring had only the restriction to a shorter table and the map through the initial row.
- [TableEvaluationMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableEvaluationMap.lean): `jet_map_table_power`, `jet_map_table_taylor`, `jet_map_eval_table` (the map commutes with powers, Taylor sums and evaluations of tables, the coefficient list being mapped too), and `jet_map_poly_derivative` (it commutes with the derivative of a coefficient list between any two moduli; uses `coeff_map_scale_of_hom`, hence `UnitalCoefficients`).
- [CurveThetaTestMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveThetaTestMap.lean): `curve_theta_map`. From `curveThetaTest c a β z k m P e` and a `coeffHom f` from the packet of `c` to that of `b` with `rem (pred c.q) b.q ≐ pred b.q`, the test `curveThetaTest (atLength b c.N) (f a) (f β) (f z) k m (jetMap f (m+3) x P) (coefficientMap … e)`. The x column maps by `jet_map_curve_pair_modulus`, its rescaling by `jet_map_rescale`, the exponent constant by `coeff_map_scale_of_hom`, the three evaluations by `jet_map_eval_table` and `jet_map_poly_derivative`.

With `curve_theta_restrict` this lowers both the precision and the length of a theta test, which is what `curve_action_shorter_precision` does for an action. Not done: the instance for the reduction `projectBody` between prime powers, and the combination of the two into a restriction of the whole certificate of the inert criterion.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for all eleven declarations; no clash of names in the tree (`name_gate.py`, 11 names).

## Separate the algebra of selected minors from the arithmetic application

The [product of minors formula](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/TerminalFillingProductAction.lean) and [diagram rows](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/TerminalFillingDiagramRows.lean) now live in the linear algebra library. Each column can have its own dimension and height. The nine modules use no GRH imports. The arithmetic applications keep the same statements.

## Compose a family of matrices before taking the selected minors

[Use arbitrary left and right selections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRecords.lean) and [identify their product of minors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingMinors.lean) with the input of the compact expansion. [Read that expansion as a dot product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/TerminalFillingCompactDot.lean) when the matrix entries are known. [Increasing lists give a Kronecker delta](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/TerminalFillingIdentityDelta.lean) for a single identity minor. The [monomial calculation](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Evaluation/GaussianKroneckerMonomial.lean) now separates carry-free evaluation from its degree bound.

## Recover the identity on all increasing fillings

[Search for a differing digit](../../../Derivations/Lean/IPRADerivations/Foundations/RadixMismatch.lean) twice to locate a differing row of two distinct retained fillings. [Their product of identity minors vanishes, while identical fillings contribute one](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/TerminalFillingDecodedDelta.lean). [Both factors of the compact expansion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFactors.lean) use the original ordinal even when the diagram records different matrices and selections.

## Multiply evaluated polynomials using their two total degrees

[Evaluate the packed coefficients at an arbitrary Gaussian vector](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Evaluation/GaussianKroneckerEvaluation.lean). [The convolution theorem](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Evaluation/GaussianKroneckerConvolution.lean) takes separate homogeneity proofs for the two polynomials and a single bound on their combined degree. The filling proof supplies the two heights directly, so it no longer reasons about pairs of supported exponents.

## Multiply the action matrices and transport a right inverse

[The product of two matrices of minors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingMatrix.lean) sums over the increasing fillings even with arbitrary valid outer selections. In the square case, [a right inverse in each column gives a right inverse on the entire action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingInverse.lean). The proof uses identity entries up to canonical recoding. It does not require equality of the underlying matrix codes.

## Change of coefficients and of length for the theta test in one step

[CurveThetaPrecision](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveThetaPrecision.lean).

- `restrict_coefficient_map`: `restrict (atLength b c.N) i hi (coefficientMap c (atLength b c.N) f x hom _ e) = coefficientMap c (atLength b i) f x hom hi e`.
- `curve_theta_map_shorter`: from `curveThetaTest c a β z k m P e`, a `coeffHom f` from the packet of `c` to that of `b`, `dvd b.q c.q` and `i ≤ c.N`, the test `curveThetaTest (atLength b i) (f a) (f β) (f z) k m (jetMap f (m+3) x P) (coefficientMap c (atLength b i) f x hom hi e)`. The relation `(q − 1) mod Q = Q − 1` comes from `pred_rem_of_dvd`.

This is the theta counterpart of `curve_action_shorter_precision`: for moduli p^k and p^j with j ≤ k it lowers the precision and the length of a theta test together. The coefficient homomorphism is still a hypothesis, as it is for the action. Not done: the restriction of the whole certificate of the inert criterion, which needs the statement on the completion side.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both theorems; no clash of names in the tree (`name_gate.py`).

## Share labelled matrix evaluation

The [entry lookup and product of determinants](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianLabelEvaluation.lean) take an arbitrary assignment of values to variable labels. The application to the particular slot encoding uses this common definition, so a general substitution theorem can apply to the existing polynomial evaluations.

## Transfer real action matrices and specialize arbitrary labels

[Products of minors preserve real inputs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingReal.lean). [Projection to rational tables](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGaussianProjection.lean) recovers their entries after embedding and transports a left inverse to a full-column-rank proof. [Evaluation commutes with selecting minors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSpecialization.lean) for an arbitrary assignment to the shared labels.

## Lift full rank from the individual matrices

[Compute a left inverse in each original dimension](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingAction.lean) and use the composition law to prove full column rank for the projected rational action. [Bound each Gaussian entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBounds.lean) by $(MJ)^H$ for dimension bound $M$, entry bound $J$ and total height $H$. This includes empty diagrams, and a column taller than its dimension leaves no retained ordinal to check.

## Reduce the class basis estimate to tests on the original fibres

[The rational entry bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingBounds.lean) uses only the original entries. [For an occupied cell](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisFillingAction.lean), the ambient dimensions are at most $q$ and the exponent is the cell height. The class basis theorem now computes the action, full rank and size bound from the small matrices. Substitution on the coefficient table and local integrality of the acted test rows remain hypotheses.

## Evaluate all retained rows at once

[One column of samples](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSamples.lean) represents the evaluations of the increasing fillings. [A common assignment implementing the local row combinations](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingUpdate.lean) gives the same result as multiplying the column by the action. [The original coefficient table times a column of monomials](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisIncreasingValue.lean) gives those samples, including the padded high degrees.

## Test local integrality before taking the minors

[Composition of rational actions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingProduct.lean) agrees with the action of the fibre products. [The rational product of selected determinants](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingIntegral.lean) is integral at a prime when its entries are. Thus [the test after an integral rectangular readout](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingTests.lean) only requires integrality of the small products. The separate factors may have denominators.

## Construct a shared assignment for the colour matrices

[A label decodes its colour and its position in that colour's list of rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisFibreLabel.lean). [Applying the colour matrix at that address](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisFibreAssignment.lean) implements every local row operation with one common assignment. [Specializing the input to successive powers](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisPowerValue.lean) evaluates the common coefficient table directly.

## A ramified theta certificate at a lower precision and a shorter length

[RamifiedThetaDataMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/RamifiedThetaDataMap.lean). The structure `RamifiedThetaData c a p ρ α m P e A` (normalization of P, α² = −p, the factor ρ of α, the correction e = −4ρA, the theta test, the factor ρ of P′ at the x column) is the certificate that `ramified_curve_read_of_theta` and `ramified_prime_tests` take.

- `ramified_theta_data_restrict`: the certificate at `atLength c i` for i ≤ c.N, same packet.
- `ramified_theta_data_map`: for a `coeffHom f` from the packet of c to that of b with `dvd b.q c.q`, the certificate `RamifiedThetaData (atLength b c.N) (f a) p (f ρ) (f α) m (jetMap f (m+3) x P) (f e) (f A)`.
- `ramified_theta_data_map_shorter`: both at once, at `atLength b i`.
- `curve_theta_constant_congr`: the theta test depends on the constant of its history only up to derivable equality (used for f(0) = 0).

`CurveThetaRestriction` now also states `curve_x_through` and `of_table_curve_eval_long` on their own (they were private steps of `curve_theta_restrict`).

So a certificate proved once, at a high precision and a long table, serves every lower precision and shorter length, as `ramified_quadratic_action_at` does for the action. The coefficient homomorphism is a hypothesis; the certificate itself is still not produced for a curve other than the examples.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the four new theorems and the two exported ones; no clash of names in the tree (`name_gate.py`). Six uncached imports (`CurveThetaLog`, `TablePrimeLog`, `CurvePrimeTheta`, `RamifiedThetaData`, `MarkedIdentity`, `MarkedBalance`) were compiled alone first, all OK.

## Recover a rational substitution by testing the image on a grid

[Matrix equality follows from equality on the power columns of the integer grid](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixGrid.lean). Given a section of the original matrix, [separate Gaussian witnesses at the grid points give a single rational substitution](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGridSubstitution.lean). [The rational image of the marked generators](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisImageValue.lean) gives the required evaluations on powers and on arbitrary label assignments.

## Obtain a common rational basis from a matrix per colour

[The simultaneous assignment and the grid theorem construct the coefficient map](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisColourSubstitution.lean). [The basis depends only on the source cell and the chosen colour matrices](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisColourColumns.lean). Full rank and bounded entries in the fibres give full rank and bounded column lengths. At each prime it suffices to check the products of the original matrices with the local tests. This result concerns rational matrices. A uniformly short choice for the arithmetic application over a CM field still needs proof.

## Reduction of the modulus for theta tests and ramified certificates, without a homomorphism hypothesis

[ThetaModulusReduction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ThetaModulusReduction.lean). For a monic packet (q, F, R, S) and Q dividing q, `full_hom` proves that the reduction of coordinates modulo Q is a coefficient homomorphism onto (Q, F, R mod Q, T). Hence:

- `reducedContext c Q T i hQ`: the table context of the reduced packet at the length i (its relation is `residueRelation c.q Q c.F c.R`, bounded by `residue_relation_lt`).
- `reductionMap c Q T i hQ dv hi : Carrier c →+* Carrier (reducedContext c Q T i hQ)`.
- `curve_theta_reduce`: from `curveThetaTest c a β z k m P e`, `dvd Q c.q` and `i ≤ c.N`, the theta test over the reduced context for the projected a, β, z and `projectJet Q c.F (m+3) P`, with the constant `reductionMap … e`.
- `ramified_theta_data_reduce`: the same for `RamifiedThetaData`.

The hypotheses are 2 ≤ Q, Q | q and i ≤ N only. For q = p^k and Q = p^j, j ≤ k, this lowers the precision of a theta certificate; with `ramified_quadratic_action_at` on the action side, both inputs of the ramified criterion that are indexed by precision and length now follow from one high precision and one long length. The certificate itself is still an input.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the four declarations; no clash of names in the tree (`name_gate.py`).

## Scale the rational action and its local tests

[Nonzero scalar multiples preserve column independence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalActionScale.lean) and the entry bounds scale by an explicit factor. [The same scalar on both sides preserves a substitution](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalScaleTests.lean). At each prime the two scalars on a test and a basis may cancel denominators. Only their product and the original matrix product need to be integral.

## Pass from square matrices to rational scalars

[The rational determinant estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalDeterminantAction.lean) use full column rank, a uniform entry bound and integrality of a matrix product at a prime. [Finite products](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteProducts/Estimates/RationalProductBounds.lean) preserve nonvanishing, raise a uniform bound to the number of factors, and permit cancellation within each pair before multiplying over the index.

## Precision reduction of a curve action over a monic packet, without a homomorphism hypothesis

[curve_action_reduce](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/CurveActionReduction.lean): for p prime, 1 ≤ j ≤ k, D ≥ 1, R < (p^k)^D, J ≤ D and d ≥ 1, from `projectedCurveAction p k D I J R S U T (d+t) a P b g` the action `projectedCurveAction p j D I J (residueRelation (p^k) (p^j) D R) s U T d` of the projected a, P and g. It is `curve_action_shorter_precision` with the homomorphism supplied by `full_hom` and the bound on the relation by `residue_relation_lt`. The action side and the theta side (`curve_theta_reduce`, `ramified_theta_data_reduce`) now have the same form.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate.py`). Not yet cited in the blueprint sections.

## Twist the common basis by a determinant for each index

[The scalar product of determinants](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalDeterminantFamily.lean) is nonzero and bounded by `((m J)^m)^N` for N independent square matrices of size m with entries bounded by J. [Scaling the substitution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisScaledAction.lean) now gives [a single twisted rational basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisDeterminantTwist.lean) with a prime-independent length bound. At a prime, only the original fibre products and the N products of paired small matrices have to be integral. A construction of the input matrices with these properties is still needed.

## Use the common counts and dyadic estimates for the size calculations

[The bound on the count of a filtered list](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredEnumerationCode.lean) applies directly to the retained fillings and to the enumeration of neighbour classes. [The dyadic exponent bound](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/RootFinding/Adequacy/GaussianRootScheduleOrder.lean) now handles powers in any context, including the lift, support and filling estimates.

## Separate the general rank argument from the application

[The compression argument](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisCompression.lean) applies to any rectangular table and a fixed linear map. Its transpose and double-adjoint rank lemmas now live beside the general projection and basis selection results.

## Share the digit calculations with other finite encodings

[Mixed-radix tuples](../../../Derivations/Lean/IPRADerivations/Foundations/TerminalLiftTuple.lean) and [fixed-radix words](../../../Derivations/Lean/IPRADerivations/Foundations/TerminalSourceHeightWords.lean) now depend only on general arithmetic. The tuple count follows from the product bound and the word round trip follows from digit uniqueness.

## Recover the exponent 6M for the rational twisted basis

[Repack filtered words](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredWordCount.lean) in their actual digit ranges. [The number of retained fillings](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/FillingCountBound.lean) is then at most `q^a` for q rows and a boxes. [Grouping the row factors in pairs](../../../Derivations/Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/ProductPowerBound.lean) reduces the column cap to `U^(6M)` when `q² ≤ U`, `m ≤ U`, the common entry bound is at most U, `1 ≤ U`, and `mN + a ≤ M`. [The bound holds for the twisted basis itself](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisTwistedBound.lean) with the original local product tests. The estimate is conditional on the small rational matrices.

## Let a full-rank local test control the translated columns

[The clearing estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTestedBudget.lean) permits columns V with denominators at a prime. If FV is integral and F has independent columns, it suffices to bound the cost of the map composed with a computed left inverse of F. [The twisted test has the required rank](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisTwistedRank.lean) for independent local inputs. [The cyclic selection argument](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) accepts the resulting budget on the actual pool.

## Use one square test for each class

[The square basis of the local row lattice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSquareTest.lean) has full column rank for a full-rank rectangular test and preserves the integrality test in both directions. [Direct sums of square blocks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockBases.lean) retain full column rank and [the corresponding local tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockTests.lean) use only the paired products at each index.

## The curve equation, the velocity equations and a rational map certificate under a change of coefficients

[TableCertificateReduction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableCertificateReduction.lean). The library already transports `onCurve`, `motion` and `RationalMapData` along any ring homomorphism of table rings with known values on classes and slopes (`on_curve_map`, `motion_map`, `rational_map_data_map`); until now the only such homomorphisms were shifts of the context. `coefficientMap` is one, with σ = `jetMap f (succ c.N) x`:

- `coefficient_map_value`: the class of Y goes to the class of σ Y;
- `on_curve_coefficient_map`, `motion_coefficient_map`;
- `rational_map_data_coefficient_map`: `RationalMapData c a u v X V A B C μ` gives `RationalMapData b (σ a) … (σ C) (coefficientMap … μ)` for b.N ≤ c.N;
- `rational_map_data_reduce`: over a monic packet, for Q | q and i ≤ N, the certificate over `reducedContext c Q T i hQ` for the projected tables and `reductionMap … μ`, with no homomorphism among the hypotheses.

`RationalMapData` is the certificate of the rational map on the inert side, as `RamifiedThetaData` is on the ramified side; both now pass to every lower precision and shorter length.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the five theorems; no clash of names in the tree (`name_gate.py`). Not yet cited in the blueprint sections.

## Preserve the common column bound when summing over classes

[The quadratic column bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockCaps.lean) holds for a block sum with the same cap on every block, without a factor for the number of classes. [The rank and integrality conditions can be checked in the same blocks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTestedBlocks.lean). [The resulting basis provides the three inputs to selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTestedPool.lean) once the measurement metric agrees and the map in test coordinates meets its local budget.

## Select from the common twisted basis for all classes of one cell

[The input formulas](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisTwistedInputs.lean) compare the degree with M and test original fibre matrices and determinant families in each class. [The assembled rational basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisTwistedBlocks.lean) has the same bound as one summand. Its metric and its columns are fixed before a prime or a local test is chosen.

[`SpreadRamifiedOrbit.tested_twisted`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) derives rank, length and local clearing estimates for a single greedy selection from these lists. The hypotheses still include the existence of the small matrices, agreement with the measured metric, the orbit and projection estimates, and a bound on the cost of the map in the square local test coordinates. The result concerns rational inputs. A construction over the source CM field or a descent to these inputs remains open.

## Reduce the local budget to one map

[Conjugating each cyclic generator into integral matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicGauge.lean) suffices for the product of differences. [A translation that acts integrally after measurement](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTranslatedBudget.lean) cannot increase clearing cost. Together these [reduce the budget for the entire translated pool](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicBudget.lean) to a single cost on the measured projected map in test coordinates.

## Specialize to the source constant and a single local cost

[Sum the height weights by colour](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/FiberMassBound.lean) to obtain at most `f*a` boxes with f colours of at most a boxes each. [The explicit constant and degree](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSourceDegree.lean) are `6*h*(f*k)^2` and `k*f + f*a` when the rank is k and the number of rows is at most `f*k`. This matches the size calculation in the reference short-column argument.

[`SpreadRamifiedOrbit.tested_source`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) uses this constant to bound the selected columns after the cyclic differences. With integral generators in local coordinates and integral actions after measurement, the cost hypothesis is a single bound before applying the differences or translations. The small input matrices, metric comparison, both local action laws, that single cost bound, and the orbit and projection hypotheses remain to be supplied.

## Compare the local tests of two different classes

[An integral change of test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRowTransport.lean) gives an integral matrix between the two square row bases. This remains true on an invariant family of columns. [For a scaled action on fillings](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingTransport.lean) the change is computed by inverting only the source fibre matrices. The local tests are the products in these original dimensions and the ratio of the scalar weights.

## Read the transition between two classes on the selected columns

[The marked coordinate map](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisClassTransport.lean) comes from the colour substitution. Its expression in the local row bases of two classes is integral if the changes on the small fibres and the scalar ratio are integral. [The scalar ratio for a list of determinants](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalDeterminantTransport.lean) can itself be checked on the matrix products in each original dimension.

## Check changes of coordinates one block at a time

[The block selectors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockProjection.lean) commute with the corresponding summands of a block diagonal basis. [The same holds for inverses](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionChange.lean). Thus [testing each block in the coordinates of two summands](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockTransport.lean) suffices to test the entire matrix. [A common change of basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGaugeTranslations.lean) also supplies the integral action on the target of a translation.

## Obtain the two local action laws from class transition tables

[Each block](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisTransitionBlocks.lean) can be zero or the action of colour and determinant matrices. In the second case test the transported matrices in the original dimensions. [A full table of these data](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisTransitionTable.lean) implies integrality in the direct sum of the class test coordinates. [A family of tables](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisTransitionFamily.lean) supplies both the cyclic gauge law and the translation law for a target measured in these coordinates. Only full rank of the local inputs is required here.

## Preserve the metric under orthogonal fibre actions

[Transposing the input matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingTranspose.lean) transposes the operator on fillings. Thus [orthogonal fibre inputs](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingIsometry.lean) preserve the quadratic form on fillings. [The determinant part](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalOrthogonalWeights.lean) has square one. [Permuting blocks by isometries](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockIsometry.lean) preserves their direct sum metric.

## Use one supported transition per class

[The indicated block permutation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisClassIsometry.lean) preserves the sum of the class metrics if its fibre and determinant matrices are orthogonal. [Only the block carrying the source class to its destination](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSupportedTransitions.lean) needs local tests at each prime. Thus the number of local transition tests per generator is linear in the number of classes.

## Construct the class generators from tagged transitions

[Each class generator](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisClassGenerator.lean) is a primitive recursive matrix. Its supported block is the transfer from the small matrices, and every other block vanishes. [The generator list](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisClassActions.lean) satisfies the class permutation hypotheses from the distinct destination tags and orthogonality of the small matrices. The prime only enters when [checking the supported transitions](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisPermutationFamily.lean).

## Transport a local measurement and its metric

[Integral maps in both directions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTranslatedReadout.lean) transport a list of translated measurements from a square test to a rectangular one. For the length estimate [a rational injection admits a metric with prescribed pullback](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMeasuredMetric.lean). The extension is symmetric for a symmetric input. Positive pivots are obtained in the square case.

## Polynomial rows under a change of coefficients

[PolynomialRowsMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/PolynomialRowsMap.lean). `PolynomialRows c A d P` is the bridge from a polynomial over a commutative ring to a coded coefficient list.

- `polynomial_rows_coefficient_map`: for a `coeffHom f` from the packet of c to that of b and b.N ≤ c.N, `PolynomialRows b (jetMap f (succ (num d)) x A) d (P.map (coefficientMap …))`.
- `polynomial_rows_reduce`: over a monic packet, for Q | q and i ≤ N, `PolynomialRows (reducedContext c Q T i hQ) (projectJet Q c.F (succ (num d)) A) d (P.map (reductionMap …))`.

With the reductions of `curveThetaTest`, `RamifiedThetaData`, `RationalMapData`, `onCurve` and `motion`, every table-ring statement used by the local criteria now passes to a lower precision and a shorter length. This does not remove the numeral bound of the realization theorems (`PrincipalTableLift`), which comes from the nilpotency of p.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both theorems; no clash of names in the tree (`name_gate.py`). Not cited in the blueprint sections.

## Recover the target measurement from class coordinates

[A target measurement](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisMeasurement.lean) has its own cell, class set and two rectangular change matrices. The local rank and supported transition tests give integral translations on these coordinates. [Recovering the square test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFullProduct.lean) from the measurement proves independence of its columns.

## Test cyclic action conditions on smaller data

[Commutation on the full space](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTaggedCommutation.lean) follows from equality of the destination tags and the small matrices after two steps in either order. [The orbit trace inequality](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicTraceBound.lean) follows when all positive powers before the period have nonpositive trace.

## Select with the computed class generators

[The theorem `tested_actions`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) uses the tagged moves on both sides. [The target class test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisMeasurement.lean) gives integral translations, a left inverse and isometries in its class metric. The source test controls lengths and local gauges of the same generators. The measured metric is computed from the left inverse. Rank, length and clearing cost refer to one selection. The projection, orbit and cyclic conditions and the single projected cost remain hypotheses.

## Read powers by following the block columns

[Paths of tagged columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTaggedPower.lean) compute both the final block row and the product in that row. Returning paths with identity products give an identity power. When none returns the trace is zero, regardless of the products. [Local commutation tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTaggedFamily.lean) cover every pair of distinct generators once.

## Prove the cyclic laws with separate labels for each generator

[Iteration](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTaggedIteration.lean) reads each destination and the product along its path. [A cyclic label](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTaggedLabels.lean) advancing by one modulo the period forces every return time to be divisible by that period. Thus all the intermediate powers have trace zero. [The cyclic laws](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTaggedCycles.lean) now follow from commuting squares, the final returns with identity products, and one labelling per generator. No mixed orbit length is needed.

## Remove the three global cyclic hypotheses from selection

[The computed transfer lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisClassActions.lean) use the same data and indexing as the class generators. [`tested_actions`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) now takes a local square for each pair, a return with identity product for each full period, and an advancing label per generator. It derives commutation, periodicity and the orbit trace bound. The class data, projection and orbit estimates and the initial local clearing bound still need to be instantiated.

## Simplify the source action for aligned representatives

[Identity block maps](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPurePermutation.lean) reduce the commutation and return tests to statements about the tags alone. A common positive period implies the tags are distinct. [Permuting copies of the same block](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPureBlocks.lean) preserves the direct sum metric and the local gauge, even if the individual bases have denominators.

## The polynomial theta test for arbitrary tables under a change of coefficients

[ThetaPolynomialTestMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ThetaPolynomialTestMap.lean). `curve_theta_map` transports the theta test of a curve history; the identity behind it, `thetaPolynomialTest c a x X r k β m P e`, is stated for arbitrary tables.

- `of_table_eval_long`: the class of `evalTable … d (succ M) Z A` at a context b with b.N ≤ M does not depend on M.
- `coefficientMap_eval`: `coefficientMap (ofTable c (evalTable … d (succ c.N) Z A)) = ofTable b (evalTable … d (succ b.N) (σ Z) (jetMap f (succ d) x A))`, σ = `jetMap f (succ c.N) x`.
- `theta_motion_coefficient_map`: the two differential equations `thetaMotion`.
- `theta_polynomial_test_coefficient_map`: the test for the mapped tables and `jetMap f (m+3) x P`, with the constant `coefficientMap … e`, for b.N ≤ c.N. No relation between the two moduli is needed, because no curve history is recomputed (`curve_theta_map` needs `(q−1) mod Q = Q−1` for the history only).
- `theta_polynomial_test_reduce`: over a monic packet, for Q | q and i ≤ N, with no homomorphism among the hypotheses.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the five theorems; no clash of names in the tree (`name_gate.py`). Not cited in the blueprint sections.

## Share the short data across a box of residue coordinates

[Addition in a single digit](../../../Derivations/Lean/IPRADerivations/Foundations/RadixRotation.lean) commutes with addition in a different digit. [Repeating a finite table](../../../Derivations/Lean/IPRADerivations/Foundations/RepeatedTables.lean) allows all copies of a class to use the same input. [The short bounds and integrality tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisRepeated.lean) then require only one verification per base class.

## Construct the class permutations and their labels

[Keep the base class fixed](../../../Derivations/Lean/IPRADerivations/Foundations/RadixBlocks.lean) and add one to a single digit of the packed residue word. [The resulting tables](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationTable.lean) give commuting permutations with a common period and a cyclic coordinate for each axis. The formula for any iterate shows that one full turn returns to the same index.

## Compute the entire family of cyclic matrices

[The rotation family](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationFamily.lean) computes one matrix per digit. From the dimension formula alone it has the required commutation, period and orbit trace bound. [The metric and local tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationBases.lean) need only agree within each box, so each base class can use its own basis.

## Clear the projection after the cyclic differences

[Factoring through a target frame](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectedClearing.lean) separates the local cost of projection from that of the map being projected. [The scalar transfer](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalScaledClearing.lean) uses an equality on the image of the cyclic differences. If the scaled projection is integral, only the ramified input contributes to the cost.

## Derive the source action from scalar coordinates

[The scalar generators](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisRotations.lean) operate on a box of residues for each enlarged-level representative. The common dimension and metric equations give commutation, periodicity, the trace bound and invariance. The original short data at each base representative imply the local gauge laws for all the rotations. Identification of the arithmetic representatives with these coordinates remains a separate step.

## Pay for a source restriction and an integral weighted projection

[An integral combination of translated actions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedTranslates.lean) preserves the target lattice. To impose a source restriction with basis U after an integral map W, [clear the columns of the product of the inverse of U with W](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRestrictionCarry.lean). The new determinant valuation is at most that of U, and the restricted image comes with explicit integral coordinates.

## Charge one source index after ramification

[The restricted test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRamifiedClearing.lean) is applied to the cleared cyclic differences. They satisfy the orbit equations and have integral coordinates in the chosen sublattice. [The translated budget](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRamifiedBudget.lean) uses a scaled projection given by integral weights and a scalar identity only after the cyclic differences. It charges the determinant valuation of the source restriction to each selected translate.

## Select short columns from the scalar rotations and a source index

[`tested_residues`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) computes the cyclic generators, the common pool and the local tests from one list of short data at the enlarged level. The target [uses the same translations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisMeasurement.lean) for the weighted projection and the measured columns. One priced restriction and a mapping property on its ramified part suffice for the local estimate. The arithmetic model, short input construction, projection and orbit estimates, restriction and lift conditions still need proofs for the intended data.

## Construct the ordinary and augmented source restrictions

[The identity restriction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTrivialRestriction.lean) has zero price and tests the lift on the integral joint kernel. For the augmented matrix, [a rectangular selector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMinorColumns.lean) extracts [the square restriction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMinorRestriction.lean) of valuation equal to the modular kernel length. [The mapping property](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRamifiedClearing.lean) descends from the entire generated module to its selected columns.

## Compute the preimage restriction for a level operator

[Clearing a power followed by a change of lattice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPowerClearing.lean) costs at most the common single-step bound times one more than the exponent. [The column clearing matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPreimageRestriction.lean) generates exactly the integral preimage. Thus the lift test on this preimage gives the required test on a square source restriction.

## Match the per-prime restriction to the effective index program

[The local selector](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadRamifiedIndex.lean) uses the level preimage, the augmented minor or the identity according to the same tests as the effective index product. At the level, the degree and size inequalities convert the two single-step cost bounds into the level exponent. At a marked prime the input bound is on the modular kernel length. The remaining primes have zero allowance. The appropriate lift test is required in each branch.

## Rules for agreement of sequences through an index, and the entrywise operations at two lengths

Three small general modules. They state once what had been re-proved privately in each module that restricts a statement to a shorter length.

- [Foundations/SequencePrefixRules](../../../Derivations/Lean/IPRADerivations/Foundations/SequencePrefixRules.lean): for `sameThrough A B m`, `same_through_refl`, `same_through_of_eq`, `same_through_symm`, `same_through_trans`, `same_through_mono`; the strict-bound forms `same_below_of_through`, `same_below_succ_of_through`, `same_through_of_below_succ` (the hypothesis shape of `of_table_prefix` and of the entrywise comparison lemmas); `same_through_sequence` (one sequence at two lengths) and `same_through_sequence_congr`.
- [Algebra/FiniteSeries/JetPrefixRules](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/JetPrefixRules.lean): `jet_const_agree`, `jet_zero_agree`, `jet_add_agree`, `jet_scale_agree`, `jet_act_agree`, `jet_rescale_agree`, `jet_map_agree`: an entrywise operation computed at lengths N and M on arguments that agree through j < N, M agrees through j. `jet_entry_through` restates agreement for the reader `jetEntry`.
- [Algebra/DividedPowers/TableProductLength](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableProductLength.lean): `table_mul_agree`, the same for the product of divided-power tables.

`CurveThetaRestriction` and `ThetaPolynomialTestMap` now use the general rules in place of their private copies; their statements are unchanged, and the six modules above `CurveThetaRestriction` were recompiled (all OK).

Each new module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` shows no axiom beyond `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate.py`, 19 names).

## Use the source index allowance in selection

[The theorem `tested_index`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) supplies the square source restriction and its price from the tests at the prime in question. The level is the successor of the scalar period. The local clearing bound of the selected columns is the number of selected translates times the corresponding exponent in the effective index product.

## Cover the local costs with the effective index product

[The effective product for a translated family](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexProduct.lean) has valuation at least the allowed clearing cost at every prime. Beyond the end of the scan the allowance vanishes. Using the same source dimension in the product and in the translate count gives a bound by three losses per target dimension under the bit cost comparison, with no factor of two for changing dimensions.

## Read a single index from the integral graph

[The determinant of the graph clearing matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGraphDivisor.lean) gives a positive natural number with valuations equal to the optimal local costs. It divides every positive integer meeting those costs. [The Gram determinant of the cleared columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGraphClearing.lean) is the original determinant times the square of that natural number, even when the metric has denominators.

## Apply the terminal loss to the selected determinant

[The determinant divisor of the measured greedy basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGreedyDivisor.lean) divides the common multiplier raised to the step count. The block tests quantify over primes inside iPRA while keeping the selected columns fixed. [For the actual translate count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSelection.lean) this proves the power bounds at the index charge and at three losses per target dimension, assuming the uniform local tests and the comparison for the bit rate.

## Establish the block estimates under the prime binder

[The local matrix tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexLocalTests.lean) suffice for the uniform budgets of the greedy selection. The frames, weighted projection identity, and lift and restriction witnesses may depend on the prime. The source list, action, projection, and measurement being estimated are fixed throughout.

## Bound the factor changing the selected volume

[The integral columns for the selected residue pool](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexVolume.lean) have Gram determinant equal to that of the measured selection times the square of the positive graph divisor. At the comparison denominator the exponent for that square is bounded by twice the terminal index charge. The hypotheses include the selection result, the prime tests and the bit rate comparison.

## Price the same determinant in the original prime rows

[The prime valuations along the greedy sequence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGreedyDivisor.lean) give [the effective request of the terminal lattice](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRows.lean) for the powered graph divisor. Under the prime tests and the scalar conditions of `TerminalLatticeSample.charges`, every valuation fits in the assigned row. This local comparison needs no estimate of the bit cost of the full product.

## Bound the number of unit classes by the modulus

[The totient count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Totient/Totient.lean) is bounded by the length of its defining sum, including at modulus zero. [The sieve bound](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/Sieve/Weights/SieveWeightFacts.lean) now uses the same general result. This gives the factor needed to compare the number of places with the conductor.

## Share the elementary bounds for powers of two

[Dyadic bounds](../../../Derivations/Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/DyadicBounds.lean) now supply the window clocks and the precision bound on a twisted source. The two copies of the bound of an integer by its own power of two use a single theorem. The source cutoff also uses the general totient bound.

## Use the level chosen by the prime supply

[The level proof](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateSelected.lean) retains the lower bound by the weight base raised to the near rank. [The selected parameters](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCofinal.lean) give the ninth-power bound for the period and the full place count bound. The same cofinal source satisfies all five scalar charges for the full source dimension on both sides.

## Mutually inverse coefficient homomorphisms give an isomorphism of table rings

[TableRingEquiv](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableRingEquiv.lean).

- `coeffLeftInverse f g q F x y`: the law g(f v) = 1·v for every vector v of the packet (q, F).
- `of_table_reduced_entries`: a table whose entries are the reductions 1·Y_i of the entries of Y has the class of Y (`coeff_scalar_right`, `one_product`).
- `coefficientMap_left_inverse`: for coefficient homomorphisms f from the packet of c to that of b and g back, with b.N = c.N in the form of two inequalities, `coefficientMap g (coefficientMap f e) = e`.
- `tableRingEquiv : Carrier c ≃+* Carrier b` from both inverse laws, with `tableRingEquiv_apply`.

The two laws are the last two conjuncts of `FiniteSeries.monic_presentation_iso` (another session's theorem; I compared the statement, the instance is not written because that module is not compiled here). So a statement of the table ring over one monic presentation is equivalent to the transported statement over another.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate.py`). Not cited in the blueprint sections.

## Keep the number of translates unchanged

[The index fee at the scheduled chart](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFee.lean) is bounded by the charge for exactly the translates taken, with the same full source width in the selection and in the price. The translate count inequality pays this charge with three losses per target dimension.

## Integral traces and inverse determinants

[Integral image coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectedTrace.lean) turn the trace of an integer action on a commuting rational summand into the trace of an integer matrix. The projector itself may have denominators. [The graph index](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGraphRatio.lean) controls division by the determinant of the lattice change and its transpose at a chosen prime.

## Constant changes of basis in the polynomial table

[Pad the rational change](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Determinants/RationalEmbedding/RationalConstantMatrix.lean) to the prescribed entry width. [The raw determinant](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexConstantMatrix.lean) evaluates to the embedded scalar at every argument. For a scalar action, [division by that scalar](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexScalarUnit.lean) gives an explicit preimage of the requested prime power times the unit whenever the quotient is locally integral.

## Use one change of basis for every coefficient

[The same graph change clears rectangular images](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGraphMap.lean) when the weighted coefficient map is integral at the test prime. [The selected graph divisor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexValues.lean) meets the local budget at exponent one, as needed by the inverse tests before the final power.

## Read constant remainders in the polynomial library

[Monic remainder uniqueness](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/RootFinding/Reconstruction/MonicReduction/RationalConstantRemainder.lean) identifies a canonical candidate of the correct width from evaluation alone, using quotient zero. [Constructed sequences](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicConstantRows.lean) then give equality of codes for both the scalar rows and the computed remainder. The inverse column, cofactor identity and trace residue now share these proofs.

## Evaluate a constant change of columns

[The determinant action after monic reduction](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicScalarAction.lean) is scalar for every padding width. [Changing every coefficient slice](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGraphSlices.lean) by the same matrix preserves the degree bound. [Evaluation of the resulting table](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Determinants/RationalEmbedding/RationalGraphEvaluation.lean) is the matrix product in either orientation, including when the inner dimension is zero.

## Eliminate the two inverse certificates

[The two preimages](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGraphUnits.lean) are obtained by dividing by the determinants of the graph matrix and its transpose. The bound on the single graph divisor supplies the two local inverse tests. The weighted columns and the forward determinant identity remain hypotheses of `graph_tests`. [The mixed table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexStacks.lean) uses the graph matrix on the selected block and a scalar polynomial on the auxiliary block.

## Functoriality of the table ring, and the reduction map on representatives

- [TableMapFunctor](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableMapFunctor.lean): `coefficientMap_comp` (the map of `composeBody f g` is the composite of the maps of f and g, for lengths d.N ≤ b.N ≤ c.N) and `coefficientMap_identity` (the map of the identity body into a shorter table of the same packet is `restrict`).
- [ReductionSameTables](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ReductionSameTables.lean): `project_entry` (the projection is v ↦ 1·v in the target packet), `of_table_project`, `slope_project`, `constant_table_project` (a table, a slope, a constant and their projections have the same class over the packet projected to). For a monic packet and Q | q: `reductionMap_table` (the class of Y goes to the class of the same Y), `reductionMap_slope`, `reductionMap_constant`, `reductionMap_surjective`. Consequently `on_curve_reduce_same`, `motion_reduce_same`, `theta_motion_reduce_same` and `rational_map_data_reduce_same`: these statements hold over the reduced context for the same coded tables, with no projection. Statements that recompute a history or an evaluation in the packet (the theta test) are not covered by the same-table form.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the 14 declarations; no clash of names in the tree (`name_gate.py`). Not cited in the blueprint sections.

## Recover the forward identity on the mixed stacks

[Restrict the dot product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianScalarDotSupport.lean) to the selected prefix or a single auxiliary coordinate. This proves [both stack comparisons](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMixedChange.lean) for the mixed tables. [The forward identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMixedIdentity.lean) now follows from the volume and gamma factorizations. [The local conclusion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGraphLocal.lean) takes the original power basis at the prime.

## Separate weighted coefficient algebra from the determinant proof

[Weighted convolution](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedConvolution.lean) and [weighted companion steps](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalWeightedCompanion.lean) now live in the polynomial library. [Opposite weights](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedColumns.lean) on an auxiliary column and its scalar give integral coefficients after multiplication.

## Obtain the power-basis test from the original column maps

[Weighted integrality of a mixed stack](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMixedColumns.lean) uses a single graph matrix for all its selected columns. [The local theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMixedLocal.lean) applies to both stacks at once. The remaining column inputs are the integral modulus, the two weighted slice maps and integrality of the two families of auxiliary products. Volume, gamma and the single graph price are separate inputs.

## Use one local basis for the signed table

[The bounded ordinary test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexExceptions.lean) leaves only exceptional primes for the mixed proof. [The selected graph](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexPlaces.lean) supplies the divisor bound at those primes. [The signed comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleSignedFrame.lean) can now use any verified local basis, since the corrected norm, cutoff and fees do not depend on that choice.

## Use the same local certificate proof for monic norms

[The finite-height library](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicFiniteHeight.lean) now supplies the signed valuation bounds separately from the Archimedean comparison. It also derives nonvanishing of the rational norm from full rank. The signed determinant argument reuses both results.

## Use the measured selection all the way to the scalar inequality

[The counted comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleSignedFrame.lean) accepts a proved rank fraction and translate count. [The selected graph](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexScalar.lean) supplies both from the same greedy run as the finite-place tests. The conclusion is `scalarAtCutoff11`, conditional on the source and selection inputs, frame estimates, exceptional-prime data and the rate reading.

## Keep the translate count fixed in the harmonic estimates

[The volume estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateVolumeBalance.lean) take the actual number of translates in both the index charge and the residual allowance. [The chain comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateAccountChain.lean) and [the cofinal reading](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateAccountCofinal.lean) carry this same count through to the signed estimate. The original schedule is a specialization.

## Reduce the rate input to three geometric inequalities

[The selected chart](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGeometry.lean) uses the graph fee at the measured translate count and the full source width. [The cutoff comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexComparison.lean) now needs bounds for the covolume, the volume and the short columns with their gamma contribution. Source, selection, frame and finite-place hypotheses are still required.

## Read the common source and measurement from the prime tests

[The common basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexBasis.lean) spans the source and satisfies the column bound. The target measurement is injective. Each fact follows inside the prime binder and survives specialization at two. [The general budget lemma](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGreedyDivisor.lean) recovers the corresponding local estimate at any prime.

## Derive the selection from the orbit estimates and prime tests

[The orbit comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbit.lean) works with a normalized map for the projected moments and the original map for the source columns. The common prime tests provide the spanning, length and local cost estimates. The comparison proves the rank fraction and translate count for the pool used by those tests.

## Use the projected moments in the cutoff comparison

[The orbit version of the cutoff inequality](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbitComparison.lean) derives the degree bound and the greedy selection from the source shape, the two projected moments, the orbit tests and the prime tests. It uses the period of the chosen prime. The arithmetic source and orbit data, finite-place comparisons, frame estimates and three geometric inequalities remain to be constructed.

## Connect the orbit test to both ordinary RH queries

[One arithmetic test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexWitness.lean) computes the period, rank and measured columns from the proposed matrices, source and frame. [The ordinary queries](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbit.lean) supply the moduli, divisibility and discriminant estimates. `rh_of_supplied_orbits` takes two derivations of this test under their supply guards. `rh_of_orbit_models` instead permits the witnesses to depend on a generated model and dominating point. Both results are conditional. Constructing the witnesses and verifying the test remain open.

## Use one projected trace expansion at all primes

[The reciprocal scale](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRamifiedScale.lean) removes the projection factor from the lift before taking cyclic differences. [The trace calculation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTraceProjection.lean) proves both local tests at every prime given an integral action commuting with the idempotent and a normalized expansion. The action used for the weights can differ from the translations.

## Compute the coefficient maps in measured coordinates

[For a local basis F recovered by HR](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMeasuredSlices.lean), each coefficient matrix D acts on the measured columns through D F⁻¹ H. The weighted integrality test now concerns the full basis, independently of the selected columns. [Integrality of the normalized modulus](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexModulus.lean) already follows from the field input for every prime.

## Compute the auxiliary split and compare the two frames

[The coefficient construction](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalScalarSplit.lean) multiplies back to the original value at every argument. [The local test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexPaired.lean) then needs one determinant equation for the frames and the common original coordinate test. The integrality of the resulting columns must still be verified.

## Lowering the precision of a table ring is a quotient by a principal ideal

For a monic packet (q, F, R, S) and a divisor Q of q, with `reductionMap` the reduction of table rings:

- [ReductionKernel](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ReductionKernel.lean): `kernel_vector` (a vector that the unit modulo Q sends to zero is, after reduction modulo q, Q times its coordinatewise quotient; `exact_vector_quotient`, no inverse of Q), `reductionCofactor` with `reduction_cofactor_at`, `reduction_kernel` (if the class of Y is zero modulo Q at the length i, then at that length Y has the class of `jetScale q F i Q (reductionCofactor q Q F i Y)`), `scaled_vector_kernel` and `reduction_scale_zero` (Q times a table reduces to zero), `reduction_kernel_iff`.
- [ReductionQuotient](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ReductionQuotient.lean): `of_table_scale` (`ofTable c (jetScale … a X) = tableScalar c a * ofTable c X` for every term a; the library had it for numerals), `reduction_kernel_scalar`, `reduction_ker_eq_span` (at equal lengths the kernel is `Ideal.span {tableScalar c Q}`), and `reductionQuotientEquiv : Carrier c ⧸ Ideal.span {tableScalar c Q} ≃+* Carrier (reducedContext c Q T c.N hQ)`.

With `reductionMap_surjective` this is the whole structure of the reduction: for q = p^k and Q = p^j the table ring at precision j is the table ring at precision k modulo p^j.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the ten theorems and definitions reported; no clash of names in the tree (`name_gate.py`). The cofactor table was first named `kernelQuotient`, which exists with another meaning in `FiniteAlgebra/ResidueKernel`; renamed before the commit. Not cited in the blueprint sections.

## Remove the integer matrix assumption from projected traces

[Block selectors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPermutedBlocks.lean) realize each left translation on [the list of all action matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalActionColumns.lean) by an integer matrix. [Passing to the image of the projector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalActionTrace.lean) shows that the trace of each projected action has denominator one. The proof uses only the action law, commutation and idempotence.

## Reuse the orbit action at every prime

[The uniform local tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexProjection.lean) take a single expansion of the projector in translations weighted by their projected traces. The orbit hypotheses supply integrality for free. It remains to verify the expansion and to construct the basis, measurement and restricted lift at each prime.

## Share the polynomial matrix calculation

[Polynomial dot products](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPolynomialDot.lean) and [rectangular multiplication](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPolynomialMatrix.lean) now live in the polynomial library. [Evaluation](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalProductEvaluation.lean) commutes with rectangular multiplication and constant right changes. The crossed Gram and frame calculations use these shared definitions.

## Transport the selected columns through both polynomial frames

[Reversing the dot product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianScalarDotReverse.lean) handles transposed coordinates. [Finite interpolation](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Determinants/RationalEmbedding/RationalGraphResponse.lean) identifies the individual coefficient matrices. [Associativity at each argument](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalProductResponse.lean) transports the same selection through any polynomial frame, leaving the auxiliary columns unrestricted.

## Fix the source coordinates before the local change of frame

[The coordinate table](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalSelectionTable.lean) appends arbitrary auxiliary columns to a selected matrix and gives the required evaluations in either orientation. [The frame equations](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFixedPair.lean) now use the fixed normalized trace field, without a separate sampled field.

## Compute shorter representatives in the power basis

[Reduction and padding](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalScalarCompression.lean) preserve the class of a polynomial modulo the defining monic polynomial. [The table construction](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalCompressedTable.lean) applies this to each entry. The Euler constant, sample evaluation and local factor proofs now share the scalar row calculation.

## Pass the two frame responses through one measurement

[The rectangular frame maps](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameMaps.lean) use the same local measurement and the same selected columns for both polynomial products. Their integrality follows from two tests on the full basis. [The auxiliary split](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalSplitColumns.lean) uses weights on the two tails and on the gamma coefficients.

## Distribute the weights before polynomial multiplication

[Weighted polynomial products](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedDot.lean) preserve local coefficient bounds on a suffix of columns, in both ordinary and transposed orientation. The weights multiply, so a reciprocal pair gives an integral dot product. [The Gram test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalWeightedGram.lean) now uses the general dot product theorem. The input column estimates still require proof.

## Realize an arbitrary volume in one column

[Reduce the coefficient tables](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCompressed.lean) modulo the field equation. [Apply a diagonal change](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexAdjusted.lean) to the right table and reduce again. With at least one column this [discharges both comparisons](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCanonical.lean) without dividing by the volume. For this choice of tables the local column bounds remain open. Distributing the volume across a frame is also possible.

## Assemble the mixed column tests

[The single-column adjustment](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCanonicalPlaces.lean) reduces the readings to column tests at exceptional primes. [The frame construction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameProgram.lean) instead computes both coefficient maps from one measurement. Its hypotheses separate the original coordinates, local determinant comparison, estimates on the full frames and auxiliary weights.

## The same structure for the ring of ordinary truncated series

`OrdinaryRing.Jet c` is the ring of ordinary truncated series over the packet of c (Cauchy product), in which the exponential and logarithm series are computed. It has the same classes of tables as the divided-power ring, so the results of the last sections carry over.

- [OrdinaryReduction](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryReduction.lean): `jetReductionMap` (a monic packet, Q | q, same length), `jetReductionMap_ofJet`, `jetReductionMap_constant`, `jetReductionMap_surjective`, `jet_reduction_ker_eq_span` (kernel = `Ideal.span {scalar c Q}`), `jetReductionQuotientEquiv`.
- [OrdinaryRingEquiv](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryRingEquiv.lean): `jetMapHom_left_inverse`, `jetRingEquiv : Jet c ≃+* Jet (atLength b c.N)` from the two inverse laws of `monic_presentation_iso`.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the eight declarations; no clash of names in the tree (`name_gate.py`). Not cited in the blueprint sections.

## Recover the readings with the measurement already used for selection

[The frame test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFramePlaces.lean) reads the local measurement from the uniform prime tests. The fixed field input proves integrality of the modulus. It remains to give the common coordinates, rank bound and exceptional frame estimates. [Both orientations of a polynomial product](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalSelectionWeights.lean) respect a weighted bound on the auxiliary columns regardless of the selected prefix.

## Local tests before multiplying the coordinate tables

[The polynomial map estimate](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalFrameWeights.lean) combines a coefficient weight on the outer matrix with a weight on the coordinate map applied to the inverse basis. [The diagonal change](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalDiagonalColumns.lean) needs a bound on the distinguished polynomial only if its prefix meets the columns being tested. The weighted row conversion now belongs to the [companion library](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalWeightedCompanion.lean).

## Estimate the frame and coordinates separately

[Quotient weights](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalFrameQuotient.lean) allow any nonzero weight on the outer matrix. [The remaining tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameBounds.lean) bound the two frames, the two coordinate maps, the two auxiliary tables and the gamma coefficients before selection. Their proof computes the complementary gamma factor. The determinant comparison can be proved directly or by a polynomial quotient.

## Preserve local weights through compression

[Weighted Horner reduction](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedReduction.lean) for a monic integral modulus implies [ordinary reduction](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalIntegralReduction.lean) as a special case. [Compression](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedCompression.lean) preserves both kinds of estimates on every suffix at any output width. Preservation of the determinant still uses the separate width bound.

## Share polynomial matrix padding

[Padding by a constant one](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPolynomialPadding.lean) doubles the declared degree while preserving all evaluations, even for raw input codes. The theta and mixed column calculations now reuse the same constant and lookup lemmas.

## Units of table and series rings are detected modulo a nilpotent divisor

For a monic packet (q, F, R, S) and Q | q with q | Q^N for a numeral N (for example Q = p, q = p^k, k ≤ N):

- [ReductionUnits](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ReductionUnits.lean): `table_scalar_zero_of_dvd`, `table_scalar_pow`, `table_scalar_nilpotent`, `reductionQuotientEquiv_mk`, and `reduction_isUnit_iff` (a table is invertible exactly when its reduction modulo Q is; the kernel `Ideal.span {tableScalar c Q}` is nilpotent and `IsNilpotent.isUnit_quotient_mk_iff` applies through `reductionQuotientEquiv`).
- [OrdinaryReductionUnits](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryReductionUnits.lean): `scalar_val`, `scalar_mul`, `scalar_pow`, `scalar_zero_of_dvd`, `jet_reduction_isUnit_iff` for the ring of ordinary truncated series.
- [OrdinaryUnitCriterion](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryUnitCriterion.lean): `jet_unit_of_constant_inverse` (a series whose constant term has an inverse in the packet is a unit) and `jet_unit_of_residue_inverse` (an inverse of the constant term in the packet modulo Q suffices).

The numeral N is needed because nilpotency has a fixed exponent; for a precision given by a term with no numeral bound these criteria do not apply. Before this the library had invertibility of 1 + V for V(0) = 0 (`one_add_unit`) and of some scalars.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for the thirteen declarations; no clash of names in the tree (`name_gate2.py`). Not cited in the blueprint sections.

## Compute with congruent polynomial matrices

[Monic residue arithmetic](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalMonicResidueRing.lean) now includes [determinant actions](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalMonicResidueDeterminant.lean) and [rectangular products](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalMonicResidueTable.lean). [Padding and compression](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalMonicResiduePadding.lean) respect congruence, and [quotient identities](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalMonicResidueQuotient.lean) certify agreement on all entries. The general results use no trace input.

## Insert the prescribed volume before selection

[Frame adjustment](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameAdjustment.lean) realizes the determinant ratio on the original frames by changing one column and reducing the result modulo the monic equation. It needs positive degree, at least one column, and enough room for the field coefficients. The resulting columns still need local estimates. The terminal stack and quotient tests now use the shared residue library.

## Bound the computed change before selection

[The weighted adjustment](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameWeighted.lean) proves the frame comparison and all local column tests for every selection matrix of the prescribed size. The volume weight must clear both one and the volume coefficients. The remaining bounds concern the original frames, coordinates, gamma coefficients and auxiliary tables.

## Local bounds on the projected theta coefficients

[Each coordinate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaPacket.lean) is bounded with the product of the response, support and group weights. [The actual theta rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaRows.lean) pick up the weight of the [rational filling map](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalConstantTranspose.lean). The bounds hold on arbitrary column intervals, so the selected and auxiliary parts can be treated separately. Bounds on the input packets still have to be supplied.

## The auxiliary support adds no denominator

[Auxiliary packets](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaAuxiliary.lean) need local weights only on the original response and group column. Their support entries are constant zero or one, and [the decoder](../../../Derivations/Lean/IPRADerivations/Foundations/SequenceEntries.lean) repeats the only response row for every support index. Both statements hold for the stored coefficients before evaluation.

## Read the stored theta packets at the cutoff

[The algebraic table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleAlgebraic.lean) returns the primary packet exactly on the selected columns and the auxiliary packet on the remaining columns. [The primary packet](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSamplePacket.lean) reads the three normalized coefficient tables at their original addresses. These identities hold before the choice of a mesh or prime.

## Local weights from the original polynomial addresses

[Normalization and padding](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedNormalization.lean) preserve each local weight. [The two tables](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaWeights.lean) inherit the bounds at just the addresses used in the input. [Both kinds of packets](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaStored.lean) now take their estimates directly from the list. The primary packet allows three different multipliers and the auxiliary packet needs only two.

## An inverse modulo a divisor lifts at any precision

- [ResidueUnitLift](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ResidueUnitLift.lean): `residue_unit_lift`. For a monic packet (q, F, R, S), Q | q and a term k with q | Q^k: if a·b = 1 in the packet modulo Q, there is w with a·w = 1 in the packet modulo q. The defect 1 − a·b reduces to zero modulo Q (`full_hom`), so it is Q·h with the cofactor of `kernel_vector`, and `unit_lift_scaled` inverts a by the geometric sum.
- [OrdinaryUnitAnyPrecision](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryUnitAnyPrecision.lean): `jet_unit_of_residue_inverse_any`, the series criterion with a term exponent.

This corrects what the previous section says about `jet_unit_of_residue_inverse`: the numeral exponent is needed by the equivalences `reduction_isUnit_iff` and `jet_reduction_isUnit_iff`, which go through a nilpotent ideal, but not by the criterion from the constant term.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate2.py`).

## The volume has no cost on the auxiliary columns

[A diagonal product](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalDiagonalTail.lean) with unit entries after a prefix preserves the local weight there. Apply this between the two monic reductions of [the adjusted right table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCanonicalTail.lean). For a positive selected rank, the auxiliary tests now require the two original tails, the gamma coefficients and a scalar split. Estimates for the selected columns are still separate.

## Separate tests or one list bound for all theta packets

[The selected and auxiliary intervals](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaBands.lean) can use their own address bounds. [A single list test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaUniform.lean) also suffices for both intervals with no restrictions on the address tables. [The extra address](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaList.lean) allowed by the remainder convention reads the last polynomial, as does [any index beyond it](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedList.lean) for a nonempty list.

## Compression preserves the selected coefficient maps

[Linearity of the monic remainder](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalMonicResidueLinear.lean) gives [commutation with a constant matrix](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalCompressedChange.lean). [A response](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalCompressedResponse.lean) and [its weighted coefficient maps](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalCompressedSlices.lean) can therefore be tested before compression, with the same measurement and local multiplier afterwards. [A graph change](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedGraph.lean) can also use direct bounds when available.

## Selected columns and the four inputs of the fixed determinant

[Compression and diagonal changes](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalDiagonalPrefix.lean) act on any interval inside the table width. [The canonical pair](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCanonicalPrefix.lean) can reserve a weight for the volume on the right selected interval. [The fixed input](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaFixed.lean) inherits the selected and auxiliary weights from its packets and filling, and inherits the gamma and volume weights at the two designated addresses.

## The exceptional-prime test can read the changed columns themselves

[The mixed local argument](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMixedLocal.lean) needs the selected coefficients after the common right change. [At exceptional primes](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexExceptions.lean) either prove that bound directly or obtain it from the previous coefficient maps. Both the [canonical](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCanonicalPlaces.lean) and [frame](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFramePlaces.lean) constructions still supply the required tests.

## Compress after a graph change and combine two sources of bounds

[A prefix of a wider table](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalCompressedWeights.lean) can be compressed before or after a constant change, preserving the local estimate on the changed columns. [A sum](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalGraphSums.lean) can use a direct estimate for one term and the graph for the other. [The canonical comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCanonicalGraph.lean) accepts a bound on the changed left input before compression. A separate sufficient criterion uses only the two original intervals, the scalar split and the volume estimate.

## The exceptional-prime readings from theta inputs alone

[The direct test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaCosts.lean) combines the weights of the filling and address tables, uses their auxiliary products to compute the gamma split, and allows [an integral ratio](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightComparison.lean) between each selected product and its target. With positive selected rank, field input and dimensions, [the exceptional tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaPlaces.lean) give the readings for any measured matrix. This is sufficient when direct bounds hold. Graph gains can still be needed to meet the target.

## Reusable bounds on crossed Gram determinants

[Permutation prefix counts](../../../Derivations/Lean/IPRADerivations/Foundations/RuntimePermutationPrefix.lean) now live in Foundations. The [crossed Gram matrix](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedGram.lean), [two ranges of column weights](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedShort.lean) and [weighted determinant](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Determinants/RationalEmbedding/RationalWeightedDeterminant.lean) are in Analysis. The existing terminal computations import these theorems.

## Polynomial bases and mixed changes in Analysis

[Scalar extensions](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPolynomialBasis.lean), [mixed right changes](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalMixedColumns.lean) and [the resulting coefficient tests](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalWeightedMixedColumns.lean) are independent of the trace and prime schedules. The RH argument specializes them to its chosen graph and scalar factors.

## One column carries the volume before the graph change

[The coefficient difference](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPolynomialCorrection.lean) vanishes off the modified interval of [a diagonal product](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalDiagonalCorrection.lean). [Both selected estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCanonicalCorrection.lean) can use the original stacks after the graph change. Only the first right column needs a separate direct estimate before that change. The two monic compressions preserve this conclusion.

## Mixed products use just one evaluated row or column

[The polynomial identities](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalMixedEvaluation.lean) require agreement on one row for the right product and one column for the left product. [The determinant application](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMixedChange.lean) supplies these two agreements by evaluating the corresponding stacks.

## Exactness passes from coefficient packets to table and series rings

- [TableExactness](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableExactness.lean): for a `coeffHom f` with a section σ (`coeffLeftInverse σ f`: f(σ v) = 1·v) and a kernel cofactor κ for an element g (`coeffKernelLaw`: f v = 0 gives 1·v = g·κ(v)) with f g = 0: `coefficientMap_section`, `coefficientMap_surjective`, `coefficientMap_kernel`, `coefficientMap_ker_eq_span` (kernel = `Ideal.span {constantTable c g}`), `coefficientQuotientEquiv`.
- [OrdinaryExactness](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryExactness.lean): `jetMapHom_section`, `jetMapHom_surjective`, `jetMapHom_ker_eq_span`, `jetQuotientEquiv` for the rings of ordinary truncated series.

The reduction of the modulus is the instance g = Q·1 (proved directly in `ReductionKernel`). The residue map of a ramified tower packet has the two vector laws in `tower_residue_section` and `tower_kernel_lift`, with g = X^I; that instance is not written.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` shows no axiom beyond `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate2.py`). Not cited in the blueprint sections.

## Choose the estimate separately at each exceptional prime

[The selected address test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaBands.lean) can stop anywhere below the cutoff, in particular after [the first right column](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaFixed.lean). [The shared scalar and auxiliary tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaCosts.lean) then support either direct bounds on both blocks or graph bounds on the original pair with one direct correction. [The choice is inside the prime quantifier](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaPlaces.lean).

## Positive rank and the local readings of the selected orbit

[Factor the witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexWitness.lean) into tests using a common step count, rank and measured matrix. [The orbit data alone](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbitRank.lean) give both rank bounds under the supply hypotheses. [The theta criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbitTheta.lean) constructs the local mixed data and returns the original witness checks. The orbit, trace, coefficient and rate estimates for the two ordinary requests still have to be established.

## The kernel of the tower residue map for tables and for series

[TowerTableKernel](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerTableKernel.lean) and [TowerJetKernel](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerJetKernel.lean): for the tower packet (ℤ/q)[Y]/(f₀(Y)^D − pU₀) with X = f₀(Y) and its residue packet (ℤ/p)[y]/(f₀(y)^I), a class of divided-power tables (`tower_table_kernel`) or of ordinary truncated series (`tower_jet_kernel`) whose residue is zero is the constant X^I times the class of the cofactors `towerCofactorJet`. Hypotheses: those of `tower_kernel_jet`. Proof: `tower_kernel_jet` applied to the reduced representative and the zero series.

This is the kernel half of `TableExactness` for the tower, proved directly. Surjectivity from `tower_residue_section` is not written.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate2.py`). Not cited in the blueprint sections.

## The projection determines the trace normalization

[The two projection estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionWidth.lean) applied to the full source imply that 199 times the source width is at most 200 times the target trace dimension. The trace is therefore nonzero. [Its ratio with the trace of the weighted sum](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTraceNormalization.lean) determines the normalization in [the orbit matrix tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMatrixData.lean). The character expansion itself remains a representation-specific obligation.

## Change the coordinates within each class before filling

[Polynomial row identities](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPolynomialDotRows.lean) in either order allow [a common right change](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalChangedDot.lean) to pass through [a rational filling](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalChangedFilling.lean). [Class estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaChange.lean) with this change give [the measured bounds](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaMeasured.lean) on the two fixed blocks. Only the selected columns enter the products.

## Recover product projection, commutation and trace

[The weighted expansion](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionCommutation.lean) of the second complementary projection commutes with any matrix preserved by the action. [Multiplying the two orthogonal projections](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionProduct.lean) then gives another orthogonal projection whose trace is its rank. [In the orbit test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbitProjection.lean) it suffices to match the trace frame width with this rank and prove preservation of the two factors.

## A graph estimate on the support matrix alone

When the selected packets in each class share an action and a projection, [the two sums](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaProducts.lean) become row products. [Collecting the supports at their original addresses](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaAddresses.lean) commutes with decoding. [The change passes through both products](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaTransport.lean), so [the class tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaSupports.lean) use a graph estimate on only the support matrix. The shared action and projection still need their own local weights.

## Build the packet table and recover its support from the measurement

[Assemble the selected packet table](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaAssemble.lean) with a prescribed support matrix and unchanged auxiliary packets. [The two support estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaInputs.lean) suffice for the measured test. For constant polynomial supports representing the selected basis, [the measurement](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSupportMeasurement.lean) only needs a weight on its inverse frame. This uses [a weighted left inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMeasuredInverse.lean) and [the constant polynomial change](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalConstantChange.lean).

## Store the selected basis as actual support polynomials

[Stored segments](../../../Derivations/Lean/IPRADerivations/Foundations/SequenceSegments.lean) remain readable after prepending or appending a list. [Row-major addressing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/TableAddress.lean) and [constant buffers](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalConstantSegment.lean) now encode any rational matrix in consecutive slots. [The theta decoder](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSupport.lean) reads each entry as the exact normalized constant polynomial, with an arbitrary prefix and suffix.

## The selected basis supplies the varying support columns

[The first address packet](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSupportTemplate.lean) of each class supplies the shared action and projection. [Insert the stored rational basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSupportBasis.lean) into the selected columns. The measurement and an inverse frame estimate now give the entire changed support test. No auxiliary address needs to change.

## A square frame computed from the measured rows

[The local row basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMeasuredReadout.lean) supplies a full square frame and integral maps in both directions for a full-column measurement with integral translates. This gives the same translated action and local budget conclusions used by the selection. [The original class measurement](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisReadout.lean) supplies the same conditions.

## The residue packet's table and series rings as quotients by X^I

[TowerTableSection](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerTableSection.lean), [TowerTableQuotient](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerTableQuotient.lean), [TowerJetQuotient](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerJetQuotient.lean): for the tower packet 𝒜′ = (ℤ/q)[Y]/(f₀(Y)^D − pU₀) with X = f₀(Y) and its residue packet 𝒜̄ = (ℤ/p)[y]/(f₀(y)^I), f₀ a sequence of numbers monic of degree a modulo q.

- Onto: evaluation at the generator, entry by entry, is a section (`tower_table_section`, `towerJetResidue_section`), so the residue maps `towerTableResidue` and `towerJetResidue` are onto.
- Kernel: the constant X^I has zero residue, and the kernel is its principal ideal (`tower_table_residue_ker`, `tower_jet_residue_ker`).
- Quotient: `towerTableQuotientEquiv : Carrier 𝒜′ ⧸ (X^I) ≃+* Carrier 𝒜̄` and `towerJetQuotientEquiv : Jet 𝒜′ ⧸ (X^I) ≃+* Jet 𝒜̄`, each with its rule `…_mk`.

Hypotheses of the kernel and the isomorphisms beyond the sizes: p | q and an inverse V of U₀ in 𝒜′. Onto-ness and the vanishing of X^I do not need V.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree (`name_gate2.py`). Not cited in the blueprint sections.

## Restrict an integral action to selected columns

[Local prime tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexLocalTests.lean) and all subsequent frame bounds now accept a square readout. [The restricted regular action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularTranslates.lean) supplies integral translates of a measurement without an integrality assumption on the subspace basis. The prime estimates and the arithmetic identification of the representation remain separate obligations.

## Recover constant columns with any local readout

[The inverse frame estimate](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalConstantReadout.lean) suffices for all constant tables. [The stored basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSupportBasis.lean) now uses the very same readout as the selection proof. The earlier class measurement is a specialization.

## Compute the target measurement at every prime

[The span of a regular kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularFrame.lean) now supplies the metric, isometries, action and row basis at all primes from just the lower bounds on the two moduli. [The remaining local checks](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularFrame.lean) concern the source lists and the restricted lift in those coordinates.

## Units of the series ring over a tower packet

[TowerJetUnit](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerJetUnit.lean), `tower_jet_unit`: for 𝒜′ = (ℤ/p^k)[Y]/(f₀(Y)^D − p·u) with a scalar unit u, a truncated series over 𝒜′ whose constant term has an invertible image in the residue field (ℤ/p)[y]/(f₀) is a unit of the series ring; k and D are terms. It composes `tower_unit_lift` with `jet_unit_of_constant_inverse`. The two table contexts of `TowerTableQuotient` are now named `towerTableContext` and `towerResidueTableContext`.

Not done: a unit U₀ that is not a scalar; divided-power tables.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## The volume uses just the first column

[Read a bounded prefix](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalStoredWeight.lean) from the common polynomial list at its full row stride. [The first right support](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSupportFirst.lean) needs the local bound on just one original column before the graph change.

## One stored basis for both theta tables

[The measured theta test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaBasis.lean) follows from the original common and auxiliary bounds, the templates for each side, scalar weight comparisons and the local frame bounds. The two changed supports share their addresses and inverse weight. The volume correction still uses the original first column.

## A separate regular character for the weights

[Central coefficients](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularCentral.lean) give constant diagonals after regular translation. [Summing the diagonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDiagonalCharacter.lean) and [dividing by the group order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularCentralTrace.lean) recover the required weighted operator on any other representation. This avoids a multiplicity assumption on the selected span. Idempotence of the regular operator and the specific weighted identity are still needed.

## Recover each projection from the estimates

[The origin acts by the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalActionOrigin.lean) because its action is both isometric and idempotent. [Subtract the complementary weights](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedOrigin.lean) from the coefficient at zero. This gives a weighted expression for the projection itself from the existing moment test.

## Multiply the regular kernels by convolution

[Relative index permutations](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankDivision.lean) give [conjugation](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankConjugation.lean) on the simultaneous matrix ranks. [The product of two kernels](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalConvolutionKernel.lean) is the kernel of the convolution in that order. The product formula does not require centrality.

## Central coefficients give the two preservation laws

[The weighted product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalConvolutionAction.lean) uses exactly the convolution of the two regular kernels. [A central coefficient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCentralConvolution.lean) commutes with every kernel and [its weighted action](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCentralAction.lean) commutes with translation. Hence each projection is preserved once its estimate and the centrality of its coefficients are known.

## Complement both realizations of the same coefficients

[The rank-zero coefficient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularUnit.lean) is central and gives the identity kernel. [Taking its difference with a moment coefficient](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularComplement.lean) now produces an idempotent whenever the regular matrix in the estimate realizes that kernel.

## A regular character for the product of both projections

[The moment estimates and the two regular kernels](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionCharacter.lean) give an idempotent on one copy of the regular space. Its character expands the product on the selected space with denominator the group order. This requires central coefficients and agreement of the regular matrices with their kernels. The two estimates themselves remain to be supplied.

## Character weights and rank on the selected space

[The regular projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularProjection.lean) uses the rank of the product for the trace width. The orbit and prime tests follow from two central regular moment estimates, the diagonal test and the local source and lift tests. No character formula, commutation law or target measurement is needed as a further input.

## The greedy orbit supplies the support columns

[Append the selected basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaBasisPlaces.lean) to the input list once and compute the support addresses from the original length. [The orbit witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbitBasis.lean) now derives its local theta checks from the same prime readouts used in selection. The dimensions and rank come from the orbit and trace tests. Bounds on the other coefficients, the lift, the trace frame and the final rates are still required.

## Generate each regular matrix from its coefficient function

[A normal rational idempotent is symmetric](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalNormalIdempotent.lean). [The kernel and its transpose](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelProjection.lean) commute for central coefficients. [The regular matrix tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelEstimates.lean) therefore follow from centrality and the convolution equation, including symmetry and recovery of the row at the identity.

## Orthogonality on the selected representation

[Reindex a family by adjunction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAdjointSums.lean) to prove its sum self-adjoint. [A central convolution idempotent](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedProjection.lean) now gives the desired complementary orthogonal projection directly in any isometric action on the simultaneous ranks.

## A single witness for the regular action and the determinant

[RegularWitness.checked](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularWitness.lean) sets the trace width, runs selection, stores the resulting columns and builds both local programs. It requires the two moments and diagonal on the chosen span, the source and lift tests, and the trace, local price and rate bounds for the constructed determinant. These arithmetic inputs remain open.

## Only coefficient and model tests for the two moments

[The single projection test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelMoments.lean) computes its regular matrix and its complementary projection from the coefficient family. [Both factors on the chosen span](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularMoments.lean) now follow from central convolution idempotence, the bound at zero and the model and reference estimates.

## Two ordinary queries on the actual simultaneous groups

[OrdinaryInvolutionBounded.rh_of_regular](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRegular.lean) applies the regular construction at the cutoff and twice the cutoff. The supply argument fixes the primes, group dimension, number of places and discriminant bounds. Each query still requires coefficient and model estimates, the diagonal test, the source and lift tests, and the determinant bounds. Neither witness is yet proved.

## A one-sided rank bound for a discarded coefficient

[The counting argument](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRank.lean) needs only a lower bound for the retained dimension. [Add ranks across a zero product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRankZeroProduct.lean) and [use the constant diagonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularRank.lean) to [bound the coefficient at the identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselCoefficient.lean). A sufficiently large family killed by the discarded projector now suffices. Its construction and the level and place sizes still need proof.

## Central idempotents generated by arbitrary rational seeds

[Form the two-sided orbit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularOrbit.lean) of the seed columns, then [project onto its span](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitIdeal.lean). [The row at the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularIdeal.lean) is central and convolution-idempotent. The rank and the action on the desired representation still depend on the choice of seeds.

## The power rule and a unit criterion for divided-power tables

[TablePowerRule](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TablePowerRule.lean), for any table context:

- `slope_table_power`: (f^(k+1))′ = (k+1)·f^k·f′ with k a term and no hypothesis on f (induction in iPRA by the product rule).
- `slope_table_power_zero`, `table_same_slope_initial`, `table_power_one`: if q | k+1 the power has zero slope; tables with the same reduced constant term and the same slope agree one row further; so a table with constant term one has f^(k+1) = 1.
- `table_inverse_of_initial_unit`, `table_unit_of_constant_inverse`: f^k·f = 1, and a table whose constant term has an inverse in the packet is a unit of the table ring. No numeral bound on the length or the modulus.

[TableUnitAnyPrecision](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableUnitAnyPrecision.lean), `table_unit_of_residue_inverse_any`: in a monic packet, invertibility of the constant term modulo a divisor Q with q | Q^k (k a term) suffices. [TowerTableUnit](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerTableUnit.lean), `tower_table_unit`: over the tower packet with a scalar unit, invertibility of the constant term in the residue field suffices.

Not done: the tower statement for a unit U₀ that is not a scalar.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Both numerical conditions for the regular coefficient bound

[The root modulus and its square](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Windows/PrimeRemainderCofinalModulus.lean) fit the cofinal base. The lower prime endpoint [pays for the level](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBesselLevel.lean) while the upper endpoint gives [the place count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBesselPlaces.lean). These results use the original supply guard. The remaining rank estimate concerns the retained columns.

## From retained seeds to the two coefficient tests

[The complementary projector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSeedProjection.lean) kills the seed columns and their two-sided orbit. [Their rank](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselSeeds.lean), together with the level and place estimates, gives the full coefficient test. The seed columns can be dependent and need not already span the orbit.

## Two rank bounds suffice for both sets of coefficients

[OrdinaryInvolutionBounded.coefficients_of_ranks](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySeeds.lean) uses the actual primes in the ordinary query. The level modulus, place count and both ends of the windows are derived under the supply guard. Only the relative ranks of the two retained seed orbits remain in this part of the argument. The same seeds must also pass the model and determinant tests.

## Units of the tower packet for any unit in the relation

[TowerUnitLiftUnit](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerUnitLiftUnit.lean), `tower_unit_lift_unit`: an element of (ℤ/p^k)[Y]/(f₀(Y)^D − pU₀) whose residue in the field is invertible is a unit, for any U₀ with a given inverse V in the packet; `tower_unit_lift` had it for a scalar U₀ only. Consequences: `tower_jet_unit_of_inverse` and `tower_table_unit_of_inverse` in [TowerJetUnit](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerJetUnit.lean) and [TowerTableUnit](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerTableUnit.lean), for truncated series and divided-power tables whose constant term is invertible in the residue field.

The composition with `tower_parameter_unit`, which constructs V from an inverse of the residue of U₀, is [TowerUnitsOfResidues](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerUnitsOfResidues.lean): `tower_table_unit_of_residues` and `tower_jet_unit_of_residues` have hypotheses on residues in the field only.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree.

## Extending matrices to a second group factor

[The selected rank of a Kronecker product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKroneckerRank.lean) is the product of the two selected ranks. One may choose independent positive definite metrics on both factors and on the product. Taking one factor to be an identity matrix multiplies the rank by its dimension.

## Estimate a conjugation mean by correlations

[Average over simultaneous conjugations](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankConjugationMean.lean). The sum of correlations with all conjugates equals the group order times the squared norm of the mean. [Apply this identity to a seed model](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelConjugation.lean), using invariance of the complementary coefficients. The character and approximation bounds are still hypotheses.

## Numbering matrices at one prime

[Enumerate a single tuple of invertible matrices](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleEnumeration.lean), assigning the identity index zero. [Pair and unpair the indices](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleRanks.lean) to compare the two separate lists with the existing simultaneous enumeration. The changes of indexing preserve the identity.

## The order and row permutation for the product group

[Prove the order formula and a permutation between the two enumerations](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleCardinality.lean) by inverse maps on intervals. [Multiplication and relative position](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTuplePermutation.lean) also give permutations in each single factor.

## Tensor ranks after reindexing

[A left inverse preserves the selected rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRankTransport.lean), even with different ambient metrics. [Read the entries and rank after a row permutation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKroneckerLift.lean). In particular the multiplicities for extension by the identity hold in the joint enumeration.

## Preserve the seed rank and restrict the character calculation

[The ideal generated by seeds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitRank.lean) has at least their rank. [The weighted defect](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalModelRestriction.lean) is unchanged when the model is set to zero outside a fiber containing the support of the coefficients. This separates the trace calculation on that fiber from the translation error estimates.

## Match the two local counts of invertible tuples

[The nested and flat matrix codes act alike](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCode.lean). [The two-sided inverse test and the singularity filter agree](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularTupleValid.lean). [Recoding via the common tuple word](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCodeRank.lean) identifies the cardinalities and fixes the index of the identity, even though the two orders differ.

## Relative ranks and translations on the product group

[Both translations and relative position split](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleCartesian.lean) under the row permutation. [Recoding each factor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCodeMove.lean) gives the same two actions used in the local estimates. [Extending the seeds by an identity matrix](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitLift.lean) preserves the lower bound for rank divided by group order after taking the two-sided orbit.

## Where the lifted coefficients vanish

[A projector respects a decomposition by row labels](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFiberProjector.lean) when each column is supported on a single label. [Translation preserves this property](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitSupport.lean) for the two group coordinates. [The complementary coefficients of a lifted seed family](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLiftSupport.lean) therefore vanish unless the opposite coordinate is the identity.

## Rank hypotheses at each prime separately

[Construct the two full seed families](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLocalSeeds.lean) by extending the smaller matrices. In the ordinary window the two matrix sizes agree after adding the blocks in the opposite order. Each coefficient test follows from the corresponding local rank being at least the required mass. These bounds and the model estimates still need a common choice of seeds.

## Distinguish the rank criterion from local sampling

The ordinary coefficient theorem for seed matrices is named `coefficients_of_local_ranks` in [OrdinaryQueryLocalSeeds](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLocalSeeds.lean). This leaves the existing name for the sampling result.

## The units of the table ring and of the series ring

[TableUnitIff](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableUnitIff.lean): for a table context of positive length, a divided-power table is a unit exactly when its constant term has an inverse in the coefficient packet (`TableRing.table_isUnit_iff`), and the same for an ordinary truncated series (`OrdinaryRing.jet_isUnit_iff`). The new direction (`table_constant_inverse_of_unit`, `jet_constant_inverse_of_unit`) reads the constant term of a product. No numeral bound on the length or the modulus.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives at most `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree.

## Translation at a specified group element

[Translate on the active fiber](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSupportedTranslation.lean) and [derive the defect and reference identities](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSupportedDefect.lean) at any index satisfying the local covariance assumptions. [The group projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCodeFactor.lean) carries conjugation to the corresponding single-level operation.

## Compare nonconsecutive samples with the full family

[Group nonnegative terms by their decoded indices](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalEmbeddedSum.lean) to bound any nonempty subfamily admitting a left inverse. [The same bound holds for squared matrix norms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalEmbeddedMass.lean). This permits subgroup elements at arbitrary positions in the regular representation.

## Reducing local character and covariance calculations

[Sum over one matrix factor](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleSums.lean) with the other coordinate either unrestricted or fixed at zero. [The adjoint of an intertwining map](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalIntertwiningAdjoint.lean) intertwines the same isometries in reverse order, so covariance can be checked on the original amplitude map.

## Units and reduction of the modulus with a term exponent

[ReductionUnitsAnyPrecision](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ReductionUnitsAnyPrecision.lean): for a monic packet modulo q, a divisor Q with q | Q^k for a term k, and positive length, a divided-power table is a unit exactly when its reduction modulo Q is (`TableRing.reduction_isUnit_iff_any`), and the same for a truncated series (`OrdinaryRing.jet_reduction_isUnit_iff_any`). The earlier equivalences `reduction_isUnit_iff`, `jet_reduction_isUnit_iff` needed a numeral exponent because they used a nilpotent ideal; these use the constant term instead.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree.

## Allow subgroup samples at their actual group ranks

[The translation test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalEquivariantFamily.lean) now reads each group row at the supplied embedding. [The reference test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionMoments.lean) uses the same row positions. The decoder certifies distinctness and range, and both mass arguments apply to these positions in the unchanged group order.

## The q-th power of a divided-power table is a constant

[TablePowerConstant](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TablePowerConstant.lean): for a table context modulo q and a term k with q | k+1, f^(k+1) is the constant table f(0)^(k+1) (`table_power_constant`), so a table with zero constant term has f^(k+1) = 0 (`table_power_nilpotent`). `table_power_at_zero` gives the constant term of any power. Same method as `table_power_one`: zero slope by the power rule, then uniqueness from the constant term.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives at most `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Extract the finite matrix calculations

[The block and Krylov arguments](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovPlaces.lean) and [the singularity filter for matrix tuples](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCodeRank.lean) now depend only on general arithmetic. The group construction previously imported 1,045 modules from the GRH directory. Its new import closure contains 461 modules and no GRH dependency.

## Complete the extraction of the matrix actions

[Multiplication and its inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselMultiply.lean) and [projection to one factor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCodeFactor.lean) now live with the tuple operations. Only the applications import the Bessel address and character estimates.

## Compute the sampled defects and reference matrices

[Read the row isometries from the model](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSampledDefect.lean) at the embedded indices. [For each lifted family](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSampledModels.lean), use the restricted defect, the two translations and conjugation to construct the input to the projection estimates. Local character, covariance and mass estimates are still required.

## Pass the averaged character bound to real parts

[Real parts commute with the uniform weight](../../../Derivations/Lean/IPRADerivations/Analysis/Integration/RiemannSums/GaussianRealMeans.lean). [Splitting the norm into two squares](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/Norms/GaussianBounds/GaussianRealEnergy.lean) then [transfers the same upper bound to the real character](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadClassRealEnergy.lean) for any averaging map and any positive averaging length.

## Compute conjugation correlations on a single factor

[Restriction to the identity of the second coordinate](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleCorrelations.lean) reduces the full correlation sum to the corresponding sum on the other coordinate times the size of the inactive group. [Apply this formula to the trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleCharacter.lean) and [read the trace in survivor order](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCodeCharacter.lean).

## The ordinary moment tests from local seed data

[Compute the two supported models and the conjugation averages](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLocalModels.lean). The local rank estimates control the complementary coefficients. The character estimates only use the active subgroups. The translation error estimates may use the original unrestricted models, and one reference estimate suffices.

## Recover the correlation bound at the trace scale

[Pass a rational correlation through the Gaussian embedding](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalEmbeddedCorrelation.lean) and [clear the group order in the average](../../../Derivations/Lean/IPRADerivations/Analysis/Integration/RiemannSums/GaussianAverageOrder.lean). [The one-factor estimate scales by the square of the trace dimension](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadClassRationalCorrelation.lean).

## Enumerate strict upper blocks independently of the application

[Pair the outer rows and columns](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBlockIndex.lean) to give uniform blocks of indices, with [an explicit inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBlockInverse.lean). The arithmetic of these indices only needs the modular matrix and block sum library.

## Compute positions of the two-prime Bessel samples

[Filter invertible tuples by a mask on the entries](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleFixed.lean), then [combine the two filters](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleSamples.lean). [Keep the strict upper blocks and the extra middle square free](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselSamples.lean). The identity is retained and the sample interval embeds in the group ranks. Its identification with the intended image remains open.

## The residue map of a ramified tower detects units

[TowerUnitLiftLevel](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerUnitLiftLevel.lean): `tower_unit_defect_level` and `tower_unit_lift_level` invert an element of (ℤ/p^k)[Y]/(f₀(Y)^D − pU₀) whose residue in (ℤ/p)[y]/(f₀(y)^I) is invertible, for any level 1 ≤ I ≤ D; the lift existed for I = 1 only.

[TowerResidueUnits](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TowerResidueUnits.lean): at positive length, a divided-power table or a truncated series over the tower packet is a unit exactly when its residue is (`TableRing.tower_table_residue_isUnit_iff`, `OrdinaryRing.tower_jet_residue_isUnit_iff`). Hypotheses: the sizes, 1 ≤ I, and an inverse V of U₀. All exponents and the length are terms.

Each module elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Character tests from the single-level diagonal trace

[The sampled and reference Bessel characters](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselCharacterTest.lean) satisfy the required bound on the simultaneous group once their real parts give the trace divided by the width on the active factor. The proof uses the one-level energy estimate with its original constant two.

## Isolate the arithmetic of the window estimates

[Separate the available dimension and number of places](../../../Derivations/Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/ProductWidths.lean) with arbitrary positive multiplicities. [Specialize at the label level](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelLevel.lean) independently of primality and positivity of the modulus.

## Reduce the sampled error bound to one factor

[Factor simultaneous ranks along the axes](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleAxes.lean). [The mass on each retained fiber is the mass at the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCutMass.lean) under the isometry and covariance hypotheses. [The single-axis estimate then pays for the joint sample](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFilteredModels.lean).

## The ordinary window meets the Bessel character thresholds

[Both ordinary levels meet the exact bound on twice the place count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBesselWindow.lean) in the Bessel block order. [An active diagonal formula](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselDiagonalTest.lean) suffices for the trace premise in the sampled and rational versions.

## Use a single translation action on the two identity slices

[Derive the sampled row equations on both factors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFilteredAction.lean) from isometries, intertwining and the translation law at retained ranks. [Apply the character bound in the ordinary enumeration](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLocalCharacter.lean) by changing only the order of the dimension sum. The active trace may use a sampled or normalized phase.

## Internal exponents on divided-power tables

[TableInternalPower](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableInternalPower.lean): `tablePow c A j`, the power of a class of tables with a term exponent (the counterpart of `OrdinaryRing.jetPow`). It is well defined on classes (`table_power_of_eq`) and independent of the length used to compute it (`of_table_power_long`). Laws: `tablePow_zero`, `tablePow_succ`, `tablePow_add`, `tablePow_one`, `tablePow_congr`, `tablePow_mul` (product of two classes), `tablePow_pow` (iterated powers). For an exponent k+1 divisible by the modulus: `tablePow_constant`, `tablePow_nilpotent`, `tablePow_initial_unit`, `tablePow_inverse`.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## The free entries form a transitive relation

[Compare the contributions of intermediate indices](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixCodePaths.lean) to [preserve identity entries in a product](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTuplePaths.lean) whenever free positions form a transitive relation. [The Bessel mask has this property](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselPattern.lean), including paths through the unconstrained middle square.

## The Bessel sample is a subgroup

[Invertible tuples respecting a transitive pattern form a subgroup](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTupleSubgroup.lean). [The Bessel filter contains the identity and is closed under products, quotients and inverses](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselSubgroup.lean) for every modulus at least two.

## Ordinary projection moments from a shared translation family

[Apply a common translation law on the retained ranks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFilteredPair.lean) and [compute the filters, models and kernels at the ordinary window](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFilteredModels.lean). The remaining moment hypotheses are the two local ranks, a positive metric, the two active traces, the action equations and the single-axis error estimates.

## Recover the action from translated amplitudes

[Two compressed matrix identities suffice for intertwining](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAmplitudeIntertwining.lean) by positive definiteness applied to the defect and its adjoint. [Read the two identities at the identity and inverse](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAmplitudeRows.lean). [Both level estimates transfer from the raw amplitude differences](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAmplitudeMass.lean).

## Drop the exact Gram equality for the initial source

[Separate the rank and count output of greedy selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyPoolDirect.lean) from the column bounds. [The comparison needs just the ranks and translate count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexScalar.lean). It checks the measured columns directly at the prime places. [The regular source](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularWitness.lean) no longer has to be an exact isometry for the prescribed block metric. The separate positive metric and local lift tests remain.

## Identify the strict upper block subgroup in the sample

[Fix the middle square as well as the lower blocks](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitUnipotent.lean). [The resulting subgroup is recognized directly on the cells of its tuple word](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitUnipotentCells.lean) and is contained in the Bessel filter.

## The internal table power commutes with the maps of table rings

[TableInternalPowerMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableInternalPowerMap.lean): `restrict_tablePow`, `coefficientMap_tablePow`, `reductionMap_tablePow`. The residue map of a ramified tower is an instance of the second, not stated separately.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Allow an error in the convolution copies

[Account separately for an additive error and a multiplicative loss](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/OrderBounds/RationalAverageAllowance.lean). [The convolution bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalApproximateConvolution.lean) permits a factor of two on the averaged lower estimate and additive error at the raw $b^{-30}$ scale, keeping the required $b^{-12}$ bound.

## Local theta tests after the Gram simplification

[The basis calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbitBasis.lean) reads its prime tests directly from the shortened orbit data.

## Use weighted error and a separate Gram estimate in the determinant proof

[The projection loss](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionMoments.lean) uses a bound on the weighted matrix error. [The convolution projector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelMoments.lean) accepts this bound directly or derives it from exact equivariance. [The ordinary orbit](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbit.lean) takes one near-identity bound for the common Gram operator. The original sampled models supply it via their reference rows.

## The internal power of series commutes with the maps of series rings

[OrdinaryPowerMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryPowerMap.lean): `restrictJet_jetPow`, `jetMapHom_jetPow`, `jetReductionMap_jetPow`, with `of_jet_power_long` (the class of a power does not depend on the length used to compute it).

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree.

## An ordinary RH reduction allowing approximate translations

[Restriction to the supporting fiber leaves the weighted error unchanged](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedRestriction.lean). In [the weighted ordinary reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryWeightedModels.lean), `rh_of_weighted` takes one witness at each of the two cutoffs. Each requires the two local ranks, a positive metric, a near-identity Gram estimate, the active traces, and two weighted error bounds, together with the diagonal, source and determinant tests. Constructing these witnesses remains open.

## Gram and weighted errors from a common sample budget

[Sum the squared discrepancies and norm losses of the comparison matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalApproximateRows.lean). [The same numerical estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalApproximateMoments.lean) gives the Gram bound using the identity projector and the weighted error using the central projector computed from the coefficients.

## Compute the approximation loss from the rotation matrices

[The positive part of the norm loss is controlled by the defect of the rotation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationCharge.lean). [Combine it with the squared discrepancies from the sampled output](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationAllowance.lean). [The Gram and weighted comparisons follow from the resulting cost bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationSamples.lean).

## Sample the rotation costs at both ordinary primes

[Evaluate the two model matrices at the computed sample positions](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRotationTests.lean) and form the two cuts. The ordinary windows supply the embedding, positivity and numerical scale. The two raw masses and three computed costs suffice for the numerical error hypotheses of `rh_of_weighted`.

## Realification preserves the numerical orbit bound

[Compute adjoint products and the Hilbert–Schmidt norm in paired real coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRealification.lean). [Repeat a real orbit with fixed group order](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRepeatedOrbit.lean). [The orbit inequality for a complex map supplies the real inequality at twice the dimensions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRealOrbit.lean), with the same group order and error scale. The estimate on the original complex sum and the witness construction remain open.

## Recognize the unipotent support and compute its phase

[The slot lookup succeeds exactly on the unipotent subgroup](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitUnipotentSlot.lean). [Grading the block entries](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitChainGrading.lean) makes the chain phase [additive under multiplication and subtractive under relative products](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitUnipotentPhase.lean). The block and phase arithmetic now lives with the modular matrix tuples.

## The antiderivative and the logarithm of a divided-power table

[TableAntiderivative](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableAntiderivative.lean): `tableAntiderivative q F N A` has constant term zero and entry i+1 equal to entry i of A; its slope is the class of A (`slope_table_antiderivative`), so every class is a slope (`slope_surjective`). A logarithm of f, a table h with h(0) = 0 and h′·f = f′, exists when the class of f is a unit (`table_log_of_inverse`, `table_log_of_unit`), in particular when the constant term of f is one (`table_log`), and two logarithms agree one row further (`table_log_unique`). No numeral bound and no division by an integer.

This is the logarithm in the divided-power variable. It is not the finite logarithm of ordinary series with quotient witnesses of the inert and ramified tests.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Derive all terminal dimension tests from the selected ranks

[The rank for a positive definite metric fits both dimensions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRankZeroProduct.lean). [The ordinary determinant witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularWitness.lean) now gets the support bounds from the orbit and the projector, positivity of both row factors from the full reference rank, and positivity of the rates from the supply scale.

## Control approximate rotations without knowing the target norm

[The operator estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalHilbertSchmidtOperator.lean) bounds the loss when a rotation has Hilbert–Schmidt defect at most one eighth. [Absorbing the unknown norm](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationControl.lean) reduces the computed rotation allowance to a sampled mass bound and the sum of squared discrepancies. [Pointwise bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationRows.lean) suffice for this sum.

## Locate both determinant coefficients by bounded search

[A nonzero evaluation finds a nonzero coefficient](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Evaluation/RationalCoefficientEvaluation.lean). [The search applies to the volume and auxiliary factors](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleLive.lean), including the case of zero auxiliary multiplicity. [Positive lower bounds at one compiled sample](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleLiveTargets.lean) suffice for the two witnesses.

## Compute the projector for tuples containing a marked place

[Iterate the Kronecker product](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTensorPower.lean), starting with the one-dimensional empty product. For [nested projectors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalNestedProjectors.lean) C inside A, the [first marked place](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFirstHit.lean) gives a projector of rank rank(A)^f − (rank(A) − rank(C))^f. The identity holds for arbitrary rational idempotents with both nesting identities.

## Fix the determinant precision after basis selection

[The regular witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularWitness.lean) computes both coefficient indices and adds the two required grid sizes on the extended trace table. It needs nonvanishing of the normalized volume and, only for positive complementary dimension, the auxiliary multiplier. The estimates and the independent sample comparison still have to hold at that precision.

## Put the tuple enumeration in tensor order

[Single matrices](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTuplePlace.lean) are the valid words of length one. [Switching each digit to its filtered rank](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTuplePacking.lean) produces [inverse reindexings](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTuplePower.lean) and proves the tuple count is the power of the single count. This accounts for the initial swap of the identity in the actual enumeration.

## A table with constant term one and any logarithmic derivative

[TablePicard](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TablePicard.lean): for every divided-power table a there is a table Z with Z(0) = 1 and Z′ = a·Z (`table_log_derivative_exists`); with a = h′ it is an exponential of h (`table_exp_exists`). Built by Picard iteration `tablePicard` (Z₀ = 1, Z_(m+1) = 1 + ∫ a·Z_m, the integral being the shift `tableCons`), with `table_picard_stable`: Z_(m+1) and Z_m have the same entries of index at most m (induction in iPRA on m). No numeral bound, no division.

Uniqueness of the solution is the existing `table_linear_eq` (TableLinearUniqueness); see TableExpLog below.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## The exponential and the logarithm of tables are inverse

[TableExpLog](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableExpLog.lean): `table_exp_log` (an exponential of a logarithm of f is f, for f(0) = 1), `table_log_exp` (a logarithm of an exponential of h is h), `table_log_mul` (the sum of logarithms is a logarithm of the product). Each equality holds one row beyond the length of the context.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Bound the loss from the tensor projector

[The shortfall and block-halving estimates](../../../Derivations/Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/TupleCoverage.lean) apply to arbitrary scales. [The weighted form](../../../Derivations/Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/TupleWeights.lean) supplies the polynomial label count. [The matrix form](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFirstHitLoss.lean) bounds the discarded dimension from a single allowed rank and a single marked rank.

## Use per-row error bounds in the ordinary query

[Pointwise rotation and discrepancy estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRotationRowCosts.lean) now suffice for the three rotation allowances. [The ordinary witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRotationRows.lean) uses the first set of rotation bounds for both the Gram comparison and the first weighted test.

## Read tensor translations and use the rank fraction directly

[The permutation into tensor order](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixTuplePowerAction.lean) intertwines both directions of translation with the one-place action on every digit. [A retained rank fraction on the two-sided orbit](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSeedCoverage.lean) suffices for the identity coefficient, and lifting from one factor preserves the bound.

## Use the numerical codimension at the ordinary primes

[Each orbit](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySeeds.lean) now needs only the retained fraction at the query scale. [Each single-prime seed matrix](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLocalSeeds.lean) passes its bound to the orbit by tensoring with the identity. The Green mass calculation can be done separately on a single place.

## Reduce both rank bounds to single-place data

[Monotonicity of marked word counts](../../../Derivations/Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/TupleMonotonicity.lean) lets us apply [lower weights](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFirstHitWeights.lean) even when some primitive labels are excluded. [Two ranks at one place](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAggregate.lean) suffice for the split-prime allowance. [Reordering the rows of the tensor projector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTensorSeeds.lean) produces seeds in the required enumeration.

## Express real rotation estimates using Gaussian entries

[Realification respects products and differences](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRealProducts.lean). [The squared norms acquire a factor of two](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRealRotationBounds.lean), [also for the row tests](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRealRotationRows.lean). With identity metrics, [summing squared Gaussian entries](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixEnergy.lean) gives [the second moment for the sampled mass](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixMoment.lean).

## First-order linear equations on divided-power tables

[TableLinearSolve](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableLinearSolve.lean): `table_inhomogeneous_exists` (for tables a, b and a vector x₀ there is Z with Z′ = a·Z + b and constant term 1·x₀; variation of constants with the Picard solution and its inverse) and `table_inhomogeneous_unique` (two solutions with the same reduced constant term agree one row further). `slope_table_cons` gives the slope of a table with prescribed constant term and tail. `exists_log_derivative` and `exists_inhomogeneous` are the forms with classes of tables as coefficients.

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Build both ordinary seed matrices from one-place projectors

[The ordinary windows supply the level and place inequalities](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySinglePlace.lean). At each prime it suffices to give two nested idempotents with ranks at least the one-place allowed and marked masses. [The resulting seeds](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPlaceRows.lean) enter both the sampled row tests and the determinant assembly. The concrete idempotents and the estimates on these same seeds are still needed.

## Compute the two nested projectors from column spans

[Keeping every index](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredAll.lean) makes the filtered selection the identity and [recovers the one-place list of allowed labels](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitSingleLabels.lean). [The projections onto a concatenation and its second block](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalNestedSpans.lean) satisfy both nesting laws, including when either block has dependent columns.

## Estimate the sampled residuals by Gaussian entries

[Total squared entry bounds](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotationTests.lean) imply both rotation tests with identity metrics. [A uniform radius](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixEntryBounds.lean) on a residual matrix is sufficient after accounting for the number of entries. The raw second moment can still be bounded in aggregate.

## Compute both normalized multipliers as ratios

[Solving for a quotient](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicQuotient.lean) gives the multiplication identity for a full-rank denominator. [Appending two such ratios](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleRatios.lean) fixes their addresses through later basis extensions. [Nonzero values or Gram lower bounds](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleRatioTests.lean) supply the nonvanishing tests. The size and integrality conditions remain separate.

## Accept the single orbit inequality directly

[The projected selector](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOrbit.lean) and [the cyclic selection estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadCyclicOrbitTests.lean) now use the same single orbit bound. [The regular projection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularProjection.lean) can still derive this inequality from the finite approximation tests through `diagonal_of_check`. Neither the orbit matrices nor the regular projection stores that choice of proof.

## Estimate the orbit in permutation coordinates

[Rectangular isometries preserve the adjoint pairing](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalIsometricCompression.lean) and [equivariant ones preserve the full orbit sum](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitEmbedding.lean). [The regular span basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSpanOrbit.lean) has both properties. [The diagonal test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularDiagonal.lean) can therefore use the permutation action on the original columns with the identity metric.

## Reduce the one-place projectors to scalar estimates

[A trace and squared norm bound](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTraceRankBound.lean) applied to [a translation table](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTranslatedRank.lean) gives a rank lower bound from the function value at the identity and its sum of squares. [Nested spans on the tuple group](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleTranslates.lean) now give [both one-place projectors at each ordinary prime](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPlaceFunctions.lean). Choosing functions compatible with the later tests remains essential.

## Compute the entries for the Gaussian orbit and rotation tests

[Products](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixPartsProduct.lean) and [adjoints](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixPartsAdjoint.lean) give [the rotation residuals](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotationMatrices.lean). [An orbit second moment](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianOrbitMoment.lean) now uses [the actual Gaussian compressions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianOrbitCompression.lean). [Coordinate extraction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixCoordinates.lean) removes the need to provide separate real and imaginary matrices.

## Allow rational groups of complex character terms

[The orthogonal row test](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrthogonalPackets.lean) gives the identity value and square bound from grouped natural weights. [The Green application](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenPackets.lean) groups the squared degrees of selected one-place labels. [Both ordinary primes](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPlacePackets.lean) can now use rational sums even when individual character entries are complex. The actual rows and their orthogonality remain to be proved.

## Scaling a divided-power table by a term

[TableScaleTerm](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableScaleTerm.lean): `of_table_scale_term` (the class of m·X is the scalar m times the class of X, for a term m, in any coefficient packet; previously numerals or monic packets only), `slope_scale`, and `table_log_power` ((k+1)·h is a logarithm of f^(k+1)).

Elaborated alone against cached imports, exit 0, no warnings; `#print axioms` gives at most `propext`, `Classical.choice`, `Quot.sound`; no clash of names in the tree. Not cited in the blueprint sections.

## Interleave the copies of the regular representation

[Transposing the two indices](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalInterleave.lean) exchanges the order of copies and group elements. [Tensoring a row selection with the identity](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockTensor.lean) permutes whole blocks. [The isometric shuffle](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInterleaveMatrix.lean) therefore [intertwines the regular and tensor actions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalInterleaveAction.lean) for any positive copy count.

## Internal powers at numeral exponents

[InternalPowerNumeral](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/InternalPowerNumeral.lean): `tablePow_num` and `jetPow_num`, the internal powers at a numeral exponent are the natural powers of the table ring and of the series ring. Elaborated alone, exit 0, no warnings, standard axioms, no clash of names.

## Track local weights for the determinant ratios

[The scaled linear solve](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalScaledSolve.lean) gives [local integrality of a polynomial quotient](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalWeightedQuotient.lean). A unit denominator preserves the weight. A nonunit integral denominator may be priced by the last Smith factor. [The two ratio tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexThetaRatios.lean) use the same stored addresses as the nonvanishing proof.

## Use the real rank in a Gaussian second moment

[Gaussian weighted averages](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixAverage.lean) [commute with realification](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRealAverages.lean). [Apply this to the sampled estimates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSampledAverages.lean) and [the compression errors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianCompressionErrors.lean). [Keeping the full real rank](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianOrbitRank.lean) removes a parity requirement. [Interleaving the two copies](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRegularGaussian.lean) then gives the orbit estimate for the regular action.

## Bound the local cost of a crossed Gram ratio

[The final Smith factor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLastFactor.lean) of a full-rank integral matrix has valuation at most the determinant valuation. [A signed valuation estimate](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalQuotientBudget.lean) then [prices the Gram ratio](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGramRatios.lean) using the weights of the first columns on both sides and either the last factor or the denominator norm. The local column estimates and the numerical inequality remain inputs.

## Transfer a Gaussian estimate to the selected regular span

[The interleaved source columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSpanGaussian.lean) determine [the diagonal estimate for the regular witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGaussianProjection.lean). The estimate uses the rank in the selected space. [Pointwise compression comparisons](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianCompressionRows.lean) and [restriction to a sample](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSampledCuts.lean) also transport [the three kinds of rotation error](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSampledRotationTests.lean), assuming bounds on the Gaussian rows.

## Primitive labels pass the allowed-list filter

[Rule out a proper factor](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/Words/ProperFactor.lean) at the width of the monic word. [Every selected field label](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldAllowed.lean) of degree at least two passes the linear and repeated-factor tests for positive exclusion exponent.

[The single-place packet calculation](single_place_packets.md) proposes how to prove the two moment identities using primary matrices and pairs of flags. Its [finite checks](scripts/check_primary.py) cover norms and block cancellation. The general packet calculation still needs an iPRA proof.

## Use one column comparison for both rotations and the orbit estimate

[Restriction along an isometry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianCompressionEmbedding.lean) gives [the Gram operator and all the compressed translates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSpanCompression.lean). Apply it to [the sampled estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGaussianRows.lean) with [two explicit families of realified models](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGaussianModels.lean). [The conditional reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGaussianWitness.lean) uses the same source columns for the diagonal bound at the final projected rank. The two cutoff witnesses still need the rank, column, model, orbit, source and determinant tests.

## Count the marked labels and collapse the one-place mass

[Composition of filtered enumerations](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredComposition.lean) preserves selection order. [Apply this to one-place tuples](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitTupleSingle.lean) to [recover the direct primitive count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldSingle.lean) after screening. [The mass](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenPrimitive.lean) is this count times the square of a single computed degree. Replacing that degree by a product still requires a group order identity.

## Charge both auxiliary factors in the scalar quotient

[Normalize the scalar rows](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalQuotientInputs.lean) while preserving their local weights. [The auxiliary price](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGammaRatios.lean) compares the numerator and denominator cost to the negative sum of the two extra valuations. It accepts the same last-factor or norm comparison as the Gram estimate.

## Coefficient homomorphisms and the calculus of tables

[TableCalculusMap](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/TableCalculusMap.lean): `coefficientMap_linear_solution` and `coefficientMap_log` (the image of a solution of Z′ = a·Z, or of a logarithm, is one for the images), with `jet_map_initial_unit` and `jet_map_initial_zero` for the constant terms. Elaborated alone, exit 0, no warnings, standard axioms, no clash of names.

## Construct the regular span from its generators

[Select the initial column in each block](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockOrigins.lean) and [use the inverse relative index in the kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGeneratingKernel.lean). This recovers the starting matrix after interleaving the rows. [The computed coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGeneratedSpan.lean) give the same columns after basis selection, even with a scalar normalization. The proof works with linearly dependent columns.

## Supply the trace by fixing the real diagonal on each axis

[The normalized trace](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixTrace.lean) depends only on [the real diagonal](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRealDiagonal.lean). [The Bessel test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselGaussianTrace.lean) is satisfied by [setting these entries on the active axis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAxisModel.lean). [Both ordinary trace tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGaussianTrace.lean) are covered by [the same construction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAxisModel.lean). Error estimates must hold for the resulting models.

## Remove the separate column and trace hypotheses

[The generated-source reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratedSource.lean) uses the raw Gaussian matrix to construct the regular span and the selected coordinates. The normalized matrix supplies the samples and the full orbit bound. Set the two real diagonals before measuring errors and read the sampled width bound from the source test. The conclusion is conditional on the two prime ranks, the estimates for the generated matrices, the arithmetic source test and the determinant tests at both queries.

## Share polynomial Gram and signed determinant calculations

The [polynomial Gram construction](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPolynomialGram.lean), [local tests](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicGram.lean) and [signed valuation bound](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalWeightedGramPrice.lean) are now in Analysis. The original module paths continue to import them. The extraction retains the original declaration names and also exports the results in Analysis namespaces.

## Check the raw local source and the retained Gram discrepancy

[Local tests descend under an integral change of output coordinates](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLocalTests.lean). Undo the shuffle and [use the integral coefficients of the local row basis](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGeneratedLattice.lean) to [apply this at every prime](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGeneratedLift.lean). [Cancellation against the identity average](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianGramCancellation.lean) reduces the sampled Gram estimate to [the discrepancy on retained ranks](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRetainedGram.lean). Both simplifications are used in [the generated-source reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratedSource.lean).

## Count ordered independent columns over a prime field

[Independence of a prefix](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrefix.lean) is tested on coefficient words below the corresponding power of the prime. [An extra column succeeds precisely outside the current span](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnExtension.lean). [Count those choices](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnChoices.lean) and [multiply them](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCounts.lean). The packed enumeration still has to be identified with the matrix list used for Green degrees.

## Compute the order of the enumerated general linear group

[The decoder comparison](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredRetraction.lean) works in both directions. [The surviving one-place tuples](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSurvivors.lean) therefore have the computed order equal to the product of the independent column choices over a prime field in positive dimension.

## The tower packet and the residue field in the completion's representation

[TerminalNullCouplingThetaTowerPacket](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerPacket.lean), `tower_packet`: the four packet conditions of the existential clause of `originalJet` for (ℤ/q)[Y]/(f₀(Y)^D − pU) with X = f₀(Y) and scalar units, from `monic_substitution`. [TerminalNullCouplingThetaResiduePacket](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaResiduePacket.lean), `residue_packet`: `residue_inclusion` in the same representation. Both are the general statements read with the scoped instances of the completion; neither instantiates `originalJet`.

Compiled alone against a cache built from the tree at `7fb623a1d` plus older objects (not a build at the current head); exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

## Evaluate the primitive degree and marked mass

[Factor the enumerated group order](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnFactors.lean) using a [general identity for powers](../../../Derivations/Lean/IPRADerivations/Foundations/PowerStaircase.lean). [The primitive degree](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenOrder.lean) is the product of `p^j − 1` for `1 ≤ j < N`. Its square times `φ(p^N − 1) / N` gives the marked mass for `N ≥ 2` and a positive cutoff. The norm of the packet is still open.

## Compute the local basis costs for the scalar and volume ratios

[Choose a multiplier from a least-valuation entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOptimalScale.lean). Apply it to the filling, first selected column and inverse frame. [The regular witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularRatios.lean) now obtains its determinant tests from the remaining packet, ratio and budget conditions.

## Bound both seed projections from translation estimates on one axis

[The entrywise comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAxisEntries.lean) bounds the Gram discrepancy at retained indices. [The translation test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAxisTranslations.lean) is independent of the retained seeds and implies the Gaussian tests for either choice. It still requires the entry bounds and the mass estimate.

## Share the kernel argument for rational monic quotients

[Build a null column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Cofactors/Vectors/RationalNullColumn.lean) and [use the quotient domain property](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicDomain.lean) to exclude a rank deficit. The original three import paths remain available.

## Share inverse and Euler calculations for monic quotients

[Verify the inverse coefficients](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicInverseCheck.lean), [recover a constant from the Euler rows](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicEulerConstant.lean) and [preserve nonzero products and powers](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicNonzero.lean) in the shared polynomial library. The corrected Gram specialization stays in GRH.

## Compare simultaneous multiples of complementary divisors

The [Möbius expansion of the coprimality mask](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Mobius/CoprimeMask.lean) and the [Ramanujan coefficients](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/Trace.lean) are shared arithmetic. For `P = ax = by > 0`, [duality](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Factorization/ComplementaryDivisors.lean) gives `xy count(P,x,y) = P count(P,a,b)` for simultaneous multiples in one period.

## Generate the cyclically restricted source over the integers

[Project the coefficients onto a rational kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralKernelProjector.lean). For a full source frame and commuting actions of positive common period, [the resulting columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicGenerators.lean) recover every joint input using its original integral coefficients. Checking just their images implies the universal local test.

## Prove the converse of the cyclic generator test

[Repeat a chosen unit column](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnProbe.lean) to test a wide matrix through narrower products. [The equivalence](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicProbes.lean) covers every source dimension. At dimension zero the product vanishes, so no probe is needed.

## Remove the separate Gram condition for the normalized identity row

[Both Bessel axes preserve the identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAxisOrigin.lean) because the origin has zero phase. [The translation tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryIdentityRows.lean) now supply the Gram comparison at the origin. They retain the mass, unitarity and translation obligations.

## Evaluate the cyclic mean square for the marked packet

[Ramanujan.signed_zero and Ramanujan.sum_squares](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/Norm.lean) prove `C_P(0) = φ(P)` and `∑ C_P(i)^2 = P φ(P)` over a full period for every positive `P`. The [signed Gram argument](../../../Derivations/Lean/IPRADerivations/Foundations/SignedGram.lean) transfers the count of coprime residues to the divisor expansion. The primary norms still have to be supplied.

## Determine the eight packet exponents from their coefficient tables

[Compute the signed costs](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalAddressScale.lean) for a whole family of addressed polynomials. [The determinant test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexComputedRatios.lean) now uses those costs on both sides of the selected basis. At each exceptional prime three numerical comparisons and two ratio bounds remain.

## Carry the Ramanujan norm to coded rational functions

[Unit invariance](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/Invariance.lean) includes multiplication by any power of `p` modulo `p^N − 1` for `p ≥ 2` and `N ≥ 1`. The [rational coefficients](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/Rational.lean) satisfy the budget used for the rank bound with equality in the square sum.

## Reduce the local lift to one integral product per prime

[Use preimage columns at the level, the full augmentation at marked primes, and the identity elsewhere](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSourceColumns.lean). The [raw source criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexColumnLift.lean) is equivalent to the list and cost conditions and integrality of `Z` times a computed matrix independent of `Z`. The source shape and lists supply all required rank and action hypotheses.

## Reduce the ordinary raw second moment to bounds at the cutoff

[Combine the three contributions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMomentCutoff.lean) after [preserving the actual sample multiplicity](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/SpreadLinkMeet.lean) in the frame bound. [The ordinary estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAxisCutoff.lean) derives the required mass allowance from the link, mixed and approximation conditions.

## Give a frame calculation of primary norms

[The ordered frame calculation](primary_frames.md) averages a single rectangular block for cancellation and counts full bases in two orders. A division-free signed recurrence recovers the norm. The [small examples](scripts/check_primary.py) now test all 56 frame moments in addition to 39 norms and 199 cancellations. The general calculation is a paper proof.

## Test each computed quotient at one coefficient

[Detect integrality after scaling](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalCoefficientValuation.lean) at one least-valuation coefficient, accounting for the zero polynomial. [The numeric criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexNumericRatios.lean) uses three basis comparisons and two quotient comparisons at each exceptional prime. The field, nonvanishing and archimedean obligations remain.

## Compute both local inverse families uniformly in the prime

[Full-rank matrices](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/RationalInverseFamily.lean) and [filling columns of varying widths](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/RationalFillingInverse.lean) pair integrally with their inverses. [Use those same partners for each class](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisPairedInputs.lean) to derive the local list conditions from one short input list.

## The exponent correction of a routed network over the tower packet

[TerminalNullCouplingThetaTowerLift](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerLift.lean), `tower_network_lift`: the six conjuncts of `network_lift` for the packet (ℤ/q)[Y]/(f(Y)^D − pU), q = p^(2d), with X = f(Y), so with a residue field of any degree. Hypothesis `towerProjection` (packet conditions on numbers, one inverse of U, three conditions on the exponent jet, equal residue jets with the coupling exponent). It is `tower_source_packet` at k = 2d. The projection hypothesis is not derived for any network.

Compiled alone against a cache built from the tree at `7fb623a1d` plus older objects (not a build at the current head); exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

## Formalize division-free interpolation of the primary weight

[The frame recurrence](../../../Derivations/Lean/IPRADerivations/Combinatorics/FrameMoments/FrameProducts.lean) includes the case where the frame is longer than the dimension. [The two signed moments](../../../Derivations/Lean/IPRADerivations/Combinatorics/FrameMoments/Interpolation.lean) recover the primary weight multiplied by the common denominator. The geometric counts in [the frame argument](primary_frames.md) remain to be constructed.

## Supply short inputs for every colour and class

[The identity lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisIdentityInputs.lean) handle arbitrary row colours, including empty fibres. [Cyclic differences](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicShortBasis.lean) of an integral short basis span the joint kernel. The local tests use only integral gauges, and each difference increases the squared length bound by a factor of four.

## Deduce a square norm from weighted frame moments

[FrameMoments.norm_of_moments](../../../Derivations/Lean/IPRADerivations/Combinatorics/FrameMoments/Norm.lean) derives `(q^r − 1) ∑ f² = r m` for a signed table with the indicated primary weights, vanishing lower moments and the prescribed final moment. The [geometric realization](primary_frames.md) of those hypotheses is still open.

## Construct a common short spanning list in the ramified source

For an occupied cell with the row and colour budgets, [short_source_at](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisShortSource.lean) gives joint columns with squared lengths bounded by `4^f` times the original source bound. Their product with the computed test frame is integral at every prime. `short_source_span` supplies coordinates for every joint input. The bound is in the [intrinsic source metric](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSourceMetric.lean). Estimates for the lifted columns remain open.

## Compute the exact Bessel sample size

[Split a tuple](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselFactorization.lean) into its middle invertible block and a pure upper tuple. [The exact count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselCount.lean) is the middle group size times the number of assignments to the free upper entries. The product at the two primes is the Bessel quantity used in the link estimate.

## Bound the local denominator of the entire selection at once

[One multiplier for a measured pool](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyValuation.lean) clears the greedy selection independently of its number of steps. [The regular witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformPool.lean) uses a fixed rational reader and the original pool for four sufficient comparisons at each exceptional prime. The prices of the packet families can still depend on the final selected list.

## The read of an observed exponent over the tower packet

[TerminalNullCouplingThetaTowerRead](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerRead.lean), `tower_network_read`: the counterpart of `network_read` over (ℤ/q)[Y]/(f(Y)^D − pU), q = p^(2d), X = f(Y). Under `towerProjection` and the scale conditions, the normalized read of the extended source equals the read of the exponential jet with the corrected words `towerWords`. It composes `tower_network_lift` with `word_transfer_read`. The claims row of the tower lift now compares it with `full_network_lift` (agreement of all coordinates modulo p there, of residue jets here).

Compiled alone against a cache built from the tree at `7fb623a1d` plus older objects (not a build at the current head); exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

## Select a short basis in the source

[Pivot columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCyclicPivots.lean) retain the bounds on the original columns. [The same independent list](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSourcePivots.lean) passes the source tests at every prime. It spans the joint space with explicit coordinates and its codimension times the period is at most the number of places times the source dimension. This applies before lifting.

## Extend an independent prefix to a full basis

[Count full completions](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompletions.lean) from a fixed prefix and [choose one at a specified rank](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnBases.lean). [Recover the input coordinates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCoordinates.lean) by inverting a completion. This supplies the left inverse needed for the block cancellation in [primary norms](primary_frames.md).

## Use the scheduled block allowance at each prime

[The scheduled cost](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexScheduledAllowance.lean) bounds the extra valuation of the first selected column over the fixed reader. The multiplier comes from [the last invariant factor](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBudgetScale.lean) and works [throughout greedy selection](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyBudgetPrice.lean). The four remaining comparisons still need arithmetic estimates.

## Factor the full order by the Bessel sample at the query

[The index formula](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselIndex.lean) separates the middle dimensions and the free entries from the full group order. [At both query primes](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBesselCount.lean) this gives the equality of the full size with the sample size times the product of two explicit indices.

## The coefficient read of a routed network over the tower packet

[TerminalNullCouplingThetaTowerCoefficient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerCoefficient.lean), `tower_network_coefficient`: the counterpart of `network_coefficient`. In the theory of a generated model the normalized read of the extended source over (ℤ/q)[Y]/(f(Y)^D − pU) at a word and a coordinate is the explicit coefficient of the exponential jet with the corrected words. It composes `tower_network_read` with `word_exponential_read`. The lift, the read and the coefficient of the degree-one chain now have tower counterparts; all assume `towerProjection`.

Compiled alone against a cache built from the tree at `7fb623a1d` plus older objects (not a build at the current head); exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

## Bound the rank of the common basis at the scheduled level

[The prime quantifier](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSimultaneous.lean) binds only the local frame. [At the selected level](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSourceBasis.lean) the basis has positive rank `r` with `s ≤ 2r` and `b⁸s ≤ b⁸r + s` for width `s` and base `b`. This uses the shape and numerical guards, independently of any target matrices. A bound for the lifted columns remains open.

## Derive the sampled error from an entrywise precision

[The second moment](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMomentRadius.lean) is controlled by the radius of each entry. [The sample index](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBesselMoments.lean) sets the precision denominator to `b^20 (1 + index · s)`. [The translation estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBesselCutoff.lean) uses the actual middle group order. The approximating family and its link and mixed bounds remain to be constructed.

## Count prefix tests on the selected bases

[Filtered sums](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredSum.lean) allow distinct arguments for the original and reindexed terms. [The sum over ordered bases](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSelectedSums.lean) of a prefix test is the frame sum times its number of completions. [Signed double counting](../../../Derivations/Lean/IPRADerivations/Foundations/SignedIncidence.lean) supplies the corresponding general identity for weighted rows and columns.

## Recover a single rectangular map from local square frames

[Assemble rectangular blocks](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRectangularBlocks.lean) and compute the Gram matrix as a sum of blocks. [Factor the same map through the local row bases](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBlockReadout.lean) by an explicit integral map at each prime. This preserves integrality even on columns with denominators.

## The original jet test from projection data over the tower packet

[TerminalNullCouplingThetaTowerJet](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerJet.lean): `towerProjectedJet` (the counterpart of `projectedJet` over (ℤ/q)[Y]/(f(Y)^D − pU), q = p^(2d), X = f(Y)), `original_jet_of_tower` (it implies `originalJet`; the existential clause is witnessed by the tower packet, its parameter and the word residual), and `comparison_of_tower_jet`. First statement giving `originalJet` with a residue field of degree greater than one. Conditional: `towerProjection` and the read of the source, which carry the curve, are hypotheses; no network is constructed.

Compiled alone against a cache built from the tree at `7fb623a1d` plus older objects (not a build at the current head); exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

## Generalize the Newton run argument

[Constant runs of decreasing signed sequences](../../../Derivations/Lean/IPRADerivations/Analysis/FiniteOperations/FiniteSums/SignedRuns.lean) now have a general proof outside GRH. [Signed substitution under a binder](../../../Derivations/Lean/IPRADerivations/Core/SignedShift.lean) is also available to the frame counts.

## Obtain the norm from two frame counts and a profile

[The weighted double count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnIncidence.lean) includes the number of completions of each prefix. [The resulting formula](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnIncidenceNorm.lean) clears the norm by `p^(dr) − 1` and uses the actual list of invertible matrices. The profile, accepted-prefix counts and signed sum for each basis remain to be supplied for [the primary weight](primary_frames.md).

## Clear denominators optimally at all primes at once

[Prescribe signed valuations](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/PrimeDivisibility/PrescribedValuations.lean) by a ratio of finite prime-power products. [One global scale](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGlobalScale.lean) works for every prime of the matrix, with optimal valuation whenever a nonzero entry exists. The zero matrix has a separate totalized bound.

## Identify the Gram matrix of the same measurements at every prime

[Use the rectangular filling tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisFillingReadout.lean) before the local changes of basis. [For orthogonal input lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisFillingGram.lean) this gives exactly the intrinsic source metric. The computed inverses of the individual input matrices preserve orthogonality.

## Estimate the sampled translations by counting pairs

[Group real and imaginary terms](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianGroupedMoment.lean) and [count diagonal and mixed contributions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianPairScans.lean) for each. [The resulting bound](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBesselPairs.lean) uses the full allowance on each coordinate. Supplying the actual counts, approximation and action data is still required.

## Construct short integer columns in the ordinary filling space

[The inverse lists of the unit inputs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisOrthogonalUnits.lean) make the common measurement isometric. [Its value on every pivot column](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisIntegerReadout.lean) has denominator one by the local tests. [At the ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryShortColumns.lean), given the source shape, the measured columns are independent and retain at least the Gaussian width. The Euclidean cap on squared lengths is the original cap for cyclic differences. This realizes the source in the filling space. The target lift, source shape itself and arithmetic comparison still require construction.

## The cleared source over the tower packet

[TerminalNullCouplingThetaTowerClearedRead](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerClearedRead.lean), `tower_cleared_source_read`: the counterpart of `cleared_source_read`. Inside a normalized read at a word of degree d, the extended source over the tower packet equals the homogeneously cleared product `towerClearedSource`. Compiled alone against the cache built from the tree at `7fb623a1d` plus older objects; exit 0, no warnings, standard axioms.

## Compute the four pair lists from one reference

[The ordinary translation estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryReferenceScans.lean) now computes each pair list, its charges and its output assignment from shared reference data. The reference bounds, retained pair identities, entrywise approximation and unitary action still require verification.

## Supply a common auxiliary multiplier for the coefficient test

[Build the multiplier](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGammaScale.lean) from the two auxiliary address tables in the original prefix. [Its local estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGammaTests.lean) survives adjoining the other ratios and the support. This choice removes the gamma comparison under the range and field guards. Its suitability for the archimedean estimates remains open.

## Verify all prime tests by one equality on the short basis

[Agreement on the pivot columns](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalImageAgreement.lean) suffices to compare the lift with an integer linear map on the measured values. [The resulting test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisIntegralLift.lean) allows rational pivot coordinates. [The computed local lift](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexReadoutLift.lean) passes all raw prime tests with a zero extra clearing cost in this case. This condition is sufficient and may cost more in the archimedean estimates than using a proper restriction.

## Calculate both scalar ratios from the initial lists

[The primary prices](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexPrimaryPrices.lean) are independent of the appended ratios when the addresses are in range. At primes below a chosen cutoff, the [volume denominator](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexVolumeTests.lean) spends the available right-hand allowance. [The determinant reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexRegularConstants.lean) requires the address test, two primary inequalities and the geometric and size estimates with those ratios.

## Fill the pair tests from individual norm estimates

[The row construction](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianFilledScans.lean) uses one real list and one imaginary list for both the mixed and diagonal terms. [The ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCutPairs.lean) supplies the frame estimate and uses the actual sample count. The individual bounds, reference projection, retained pair identities, entrywise approximation and action data remain inputs.

## Clear all local tests with a single computed multiplier

[The integer extension](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegerExtension.lean) composes prescribed values with a left inverse of the measured columns and clears the denominators of the resulting map. [The local lift](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexScaledReadout.lean) now passes at every prime for any rational input after scaling, assuming the source shape conditions and positive step budget. The size of this scale in the determinant bound is still open.

## The tower projection from agreement modulo p

[JetMapCompose](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/JetMapCompose.lean) (general): `jet_map_compose` (the image of a series under `composeBody f g` is the image under g of the image under f), `jet_map_compose_congr`, and `tower_residue_of_projection` (series that agree in all coordinates modulo p have the same residue jet in the residue packet of a ramified tower).

[TerminalNullCouplingThetaTowerProjection](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerProjection.lean), `tower_projection_of_full`: `towerProjection` from its other conjuncts and agreement of all coordinates modulo p, the hypothesis of `full_network_lift`. So the tower chain applies under that hypothesis. The converse is not claimed.

Both elaborated alone, exit 0, no warnings, standard axioms; the completion module against the cache built from the tree at `7fb623a1d` plus older objects.

## Reduce the column tests to a single prefix at each length

[Intertwining on a basis](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnIntertwinerTest.lean) determines the corresponding conjugate at full length. [The norm formula](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnIntertwinerNorm.lean) now uses only fixed prefixes for a class function. [Eliminating the prescribed columns](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnFixedSuffix.lean) leaves a sum over the free suffix. The proof of cancellation for the actual primary weight is still needed.

## Evaluate the two constants exactly at every precision

[A constant quotient by one](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleConstantQuotient.lean) is independent of the approximate root. [The selected estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexScalarEstimates.lean) are equivalent to the matrix estimates and the two scalar comparisons with their margin gaps. The scalar inequalities still have to be proved for the constructed coefficients.

## Realize the source dimensions for paired copies

[The seed cell](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSeedSource.lean) has one marking and no boxes. Each Gaussian copy contributes the full cyclic width and requires two real copies. The source conditions now follow from positivity of the place count. Choosing this cell alone gives no moment or determinant estimates.

## Obtain the local index from two blocks of congruences

[Two blocks of rows modulo the same prime](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTracePairedRows.lean) supply the doubled exponent. [The ordinary trace lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTraceLists.lean) compute the decoder and reduce the pair geometry to the trace diagrams and lattice tests. The counts against the sample size, reference moments, diagrams and individual estimates are still required.

## Construct the local lift at the ordinary query

[The cleared Gaussian witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryClearedSource.lean) uses the computed multiplier, paired input lists and local maps. The source tests now follow from the cell shape and positive frame power at an admissible query. [Compensating the projection scale](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSourceScale.lean) preserves the normalized realification. The selected determinant still uses the unnormalized columns and requires a size estimate.

## Reduce prefix cancellation to permutations and lift counts

[The block sum](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnBlockSum.lean) ranges over a square block and a rectangular block. [Successive permutation averages](../../../Derivations/Lean/IPRADerivations/Combinatorics/PermutationRecurrence.lean) make the first total zero and keep it zero. [The block criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnBlockLifts.lean) applies this when the counts, invariance and perturbation maps are given, and covers empty support separately. Constructing those maps and counts for the actual weight remains open.

## Remove the local source assumptions from the paired criterion for RH

[The generated witness](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratedSource.lean) now separates the local tests from the global conditions. [The paired construction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySeededSource.lean) proves the former at each request, using an arbitrary positive copy count. The conditional theorem `rh_of_paired_sources` still needs the seed ranks, both Gaussian measurements, the retained Gram test, the Gaussian bound and the determinant tests at both queries. No choice satisfying those hypotheses has yet been proved to exist.

## Eliminate the two scalar radii

[The exact intermediate radii](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleExactRadii.lean) yield two strict comparisons with the scheduled rates. [Both are necessary](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexExactRates.lean) at any allowed margins. Conversely, if they hold, only the matrix estimates on the recomputed grid are needed for the full estimates. Other determinant conditions are unchanged.

## Compute the signed logarithmic allowances

[Round finite rational logarithm bounds upward](../../../Derivations/Lean/IPRADerivations/Analysis/Logarithm/PositiveAxis/Bounds/RationalLogarithmCeiling.lean) with either sign. [The scheduled determinant](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexPricedConstants.lean) now supplies both scalar estimates, retaining a possible negative contribution from the volume term. It still requires the field data, address bounds, primary comparisons, matrix estimates, independence, comparison and rate geometry for those allowances.

## Supply both local ranks and recover the Gram test

[The full coordinate bases](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLocalSeeds.lean) have the required ranks. [Setting the identity rows](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryIdentityRows.lean) obtains the Gram test from the first translation estimate. [The coordinate criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCoordinateSource.lean) still needs two translation tests, a Gaussian orbit estimate and the determinant tests at each request. These must hold for the resulting projection.

## A coupling atom under any coefficient homomorphism

[TerminalNullCouplingThetaHomAtom](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaHomAtom.lean): `degree_list_hom` (a coefficient homomorphism maps a packed occurrence list to the list with the image coefficient) and `coupling_atom_hom` (for a homomorphism f to a packet (p, G, r, T) of prime modulus, the image of a coupling atom with coefficient Z is the action of f Z on the p^j-th power of the routed sum in that packet). `project_atom` is the case of the degree-one projection; the residue map of a ramified tower is another, with a residue field of any degree.

Not written: the rows, the whole coupling exponent, and a tower counterpart of `projection_of_routed_sum`.

Compiled alone against the cache built from the tree at `7fb623a1d` plus older objects; exit 0, no warnings, standard axioms.

## Compute prices after proving the orbit conditions

[The global input test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGlobalInputs.lean) needs no determinant data. The two translation estimates and orbit moment suffice for this test with coordinate seeds. [Installing determinant prices](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPricedSource.lean) preserves the local and global inputs. The price tests still require estimates and geometry on the scheduled frame.

## Separate the original moments from determinant pricing

[The compensated table codes agree exactly](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSourceCode.lean). The [ambient estimate](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianAmbientMoment.lean) uses the entire real dimension, so it can be stronger than the test using the selected rank. In exchange, [the input moments](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAmbientSource.lean) can all be checked before clearing. The conditional theorem [`rh_of_ambient_prices`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAmbientPrices.lean) requires the two translation tests and this moment bound on the original normalized input, plus the scheduled price tests on the actual selected data, at both queries. The clearing multiplier still affects the determinant.

## Compare chart widths with the actual sample count

[Reduction at two coprime levels](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticePairedCount.lean) separates the stabilizer matrices. [At an ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryChartBounds.lean) the product of the two local target sizes is the sample count. It remains to encode each reduced stabilizer in its target with a decoder, bound the remaining multiplicity and supply the moment and diagram estimates.

## Average perturbations of the rectangular block

[Packed rectangular products](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedAssociativity.lean) are associative. [Translation by a product](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedTranslations.lean) is a permutation. When the section condition holds, [the correction equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCorrection.lean) determines the unique perturbation for each candidate. [The lift average](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLiftAverage.lean) follows by counting these fibers. Constructing the section and enumerating the candidate equations remain necessary.

## Restrict the two primary inequalities to finitely many primes

[Simultaneous rescaling](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/PrimeDivisibility/PairedValuations.lean) uses the least nonnegative exponent dominating both prices at each prime in the range. [The two inequalities beyond the range](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexOutsideRange.lean) follow from the original data. Using the multiplier in the determinant argument requires tracking its effect on the other estimates.

## Decode a stabilizer by bounded search

[Search a filtered interval](../../../Derivations/Lean/IPRADerivations/Foundations/FilteredPreimage.lean) for the first preimage. [For the split Bessel filter](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselLocalRanks.lean), a faithful map to invertible tuples fixing the specified columns and dual rows now suffices to obtain local ranks and decoders. Constructing that map on the integral chart remains necessary.

## Retain the leading constant in the orbit estimate

[Weighted Young inequalities](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMomentYoung.lean) apply before and after summing the squared matrix norms. [For $d$ positive](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMomentBudget.lean), an approximating moment at most $(1+3/d)K$ and a squared error at most $K/d^2$ give the required $(1+9/d)K$. For $K=s^2$ the radius $1/(d(N+1))$ suffices over $N$ matrices of size $s$. The actual approximant and its estimates remain to be constructed.

## Obtain proper cancellation from the kernel counts and sections

[The stages](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLiftStages.lean) now follow from kernel counts, the count recurrence and a section annihilating the previous components and inverting the new ones. [The cancellation test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnKernelTests.lean) allows these data to depend on the block and the prefix. The support condition, kernel data and sections still need to be established for the actual columns.

## Meet the two primary inequalities by rescaling the filling

[One multiplier](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexAdjustFilling.lean) pays both deficits. [The adjusted frame](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexAdjustedFrame.lean) satisfies the primary inequalities at all primes given the standard tail and a nonzero entry of the original filling. Its new size bound is computed before pricing. The matrix estimates and rate comparison must hold with that bound.

## Let all four scans share one moment allowance

[Real and imaginary contributions](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianKeyedMoment.lean) can use different bounds for diagonal terms and for pairs. [The weighted comparison](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianKeyedBudget.lean) only needs the sum of those four bounds to fit within $(d+3)s^2$, along with an entrywise approximation. The equal allocations used for the existing sampled estimates remain available.

## Certify the integer-row and mixed discriminant-seven CM seeds in divided powers

[Integer speeds through three](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/IntegerRowThree.lean) and [the mixed seeds at discriminant −7](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/MixedSepticSeeds.lean) supply denominator-free rational-map and theta polynomials for `2`, `3`, `ω = (1 + τ)/2`, `1 + τ = 2 ω` and `2 + τ = 1 + 2 ω`, together with their common `β = 2/k` calibration, characteristic-three Frobenius reduction and Euler grid steps. [The integer-row table certificates](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/IntegerRowThreeCertificate.lean) and [the mixed septic table certificates](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/MixedSepticCertificate.lean) instantiate these identities in `TableRing.Carrier c`, deriving `curvePolynomialCertificate`, `curveThetaTest` and `Γ ⊢[PRAAx]` equations for `P₃ + x A₂ = P₂²`, `P_{1+τ} + A_ω² = B_ω²`, `P_{2+τ} P_τ + x A_{1+τ} = P_{1+τ}²` and the characteristic-three Frobenius reduction on coded tables. Supplying the concrete coded coefficient tables and uniform local realizations across all places of a query remains open.

## Apply the adjusted prices at a Gaussian source

[The ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAdjustedSource.lean) can now use one nonzero entry of its original filling to discharge the primary inequalities and the new size bound. The adjustment preserves the raw source and input tests. [The remaining tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexAdjustedPrices.lean) are on the adjusted frame.

## Compute the successive kernel heights from coset counts

[Prefix counting](../../../Derivations/Lean/IPRADerivations/Combinatorics/FrameMoments/LiftHistory.lean) recovers the powers and their recurrence from one initial power and the empty or occupied cases. [The column test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCosetCertificate.lean) now needs coset comparisons, sections and the terminal weight rule. The initial count and the reindexings for the actual equations must be supplied.

## Combine the three input scans and the adjusted determinant at both requests

[The input tests](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryInputScans.lean) use two sampled approximations and one full orbit approximation on the same normalized table. [The conditional result](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAdjustedScans.lean) also uses a nonzero entry of the original filling and the remaining estimates on the selected determinant after scaling. The data, approximation bounds, unitary and translation tests and the adjusted determinant estimates remain to be supplied.

## Prove minimality of the simultaneous integral multiplier

[Compare absolute values by prime valuations](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/PrimeDivisibility/AbsoluteComparison.lean) and [deduce minimality among integral adjustments](../../../Derivations/Lean/IPRADerivations/Analysis/RationalArithmetic/PrimeDivisibility/PairedMinimum.lean). [For a matrix with a live entry](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGlobalShift.lean), the change in the global multiplier cancels the change of scale in absolute value.

## Track the change of filling in the determinant estimates

[The auxiliary multiplier](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexAdjustmentCost.lean) changes by the inverse square of the common scale in absolute value. [The volume divisor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexAdjustmentReserve.lean) is determined by the original right reserve and the difference of the original prices. The effect on the size of the selected matrix still needs to be paid.

## Eliminate the two families of sampled differences for a specific model

[Use the compressed action as its own comparison model](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSelfComparison.lean). Every sampled difference vanishes. [Every translated difference](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianSelfTranslation.lean) also vanishes, for any multiplier. This choice still requires the trace and unitarity conditions on that same compression, together with control at the identity and on the full orbit.

## Compute the two rank maps from fixed bases

[The restriction of a lattice stabilizer](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeRestrictedTuples.lean) gives an invertible tuple on each scalar summand. A basis among the primal and dual rows separates stabilizers. [For the Bessel axes](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselChartBasis.lean) the local basis conditions now suffice for both chart ranks. The required bases must still be supplied.

## Verify the two changes of variables in the coset count

[Subtraction of a solution](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedPivotComparison.lean) and [multiplication by a unit](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedScaleComparison.lean) give the two comparisons from equations on the output matrices. [The two upper products](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedUpperLaws.lean) read the low columns of each packed candidate. The lower output, initial counts and sections still require constructions.

## Use the actual compression in both measurements

[The Gram equation](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianOrthonormal.lean) gives the identity compression at the origin. [For both ordinary measurements](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCompressionMeasurements.lean), exact isometries on retained rows give the unitary estimates and all the error terms vanish. This route needs an orthonormal source, retained isometries, two axis trace identities, a full orbit estimate and the determinant estimates.

## Apply the local basis test to the ordinary cut prices

[Paired lists](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBesselLists.lean) use the fixed basis data. [The ordinary trace scan](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySplitCharts.lean) obtains its chart width and cut prices without separate per-stabilizer encoders or decoders. The bases, the other list checks and the dimension, term and moment estimates remain necessary.

## Scale an entire block of selected columns

[Changing the columns](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalDiagonalGraph.lean) keeps a uniform weight on the selected block. [Monic compression](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalDiagonalCompression.lean) retains the auxiliary weights. [The determinant correction](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Determinants/RationalEmbedding/RationalDiagonalVolume.lean) for two prefixes of length $k$ scaled by $x,y$ is $x^k y^k$.

## Allow a correction on both selected blocks

[The mixed comparison](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformComparison.lean) now permits a scalar on every column of each selected prefix. [Both scalar factors survive the graph change](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformGraph.lean) without a separate first-column condition. It remains to choose the two scalars and control their combined price.

## Derive the retained isometries from stability

[The range projector](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianStableColumns.lean) intertwines the compressed action and the original one when the Gram equation holds and the projector commutes with the action. [At an ordinary request](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCompressionTests.lean) this supplies the Gaussian tests given the axis traces. The full orbit and determinant inequalities still have to be proved.

## Cancel a common scalar in the joint determinant price

[Signed weights](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Products/RationalPrescribedWeight.lean) can move a prescribed local valuation into a scalar correction. [Scaling both prefixes](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Determinants/RationalEmbedding/RationalDiagonalPrice.lean) by the reciprocal of a shared nonzero factor cancels its full power in the product of the two determinants. The joint price still needs to be compared with the available geometric bound.

## Construct all coset steps from the two matrix blocks

[The lower output](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLower.lean) sums the fixed matrices times the coefficient matrices read from the packed candidate. [All comparison steps](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedMapSteps.lean) follow from the scalar action, one initial intertwiner count and splitting rows. These three inputs, the final kernel identification and the support test remain to be constructed.

## Express the two trace tests on the ambient kernel

[Cyclically permuting the factors](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianCompressionTrace.lean) expresses the real trace using the real part of the ambient kernel. [The ordinary trace conditions](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCompressionTrace.lean) are equivalent to two sums along single-factor translations. An explicit kernel with the required values and an orthonormal factorization still have to be constructed.

## Separate the choice of Gaussian model from the determinant adjustment

[The orbit calculation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGlobalInputs.lean) now accepts any Gaussian comparison model satisfying the trace, measurement and Gram tests. [A regular witness with orbit data](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAdjustedOrbit.lean) produces the checked orbit from a live filling and the adjusted determinant estimates. This permits a choice between the direct compression and the separate axis models.

## Share the normalized coefficient calculation

[Scalar row reading](../../../Derivations/Lean/IPRADerivations/Analysis/Polynomials/Horner/MonicDivision/RationalScalarRowReading.lean) now supplies coefficient recovery and the evaluation of a constant over one. The field coefficient and cofactor calculations both use this general polynomial result.

## The inert criterion applied to three curves

[TerminalNullCouplingThetaInertCurveInstances](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaInertCurveInstances.lean): `septic_inert_criterion` (discriminant −7, p ≡ 3, 19, 27 mod 28, p ≠ 3), `cubic_inert_criterion` (discriminant −3, p ≡ 11 mod 12) and `lemniscatic_inert_criterion` (discriminant −4, p ≡ 3 mod 4): `inert_action_tests` applied with no hypothesis on the curve, for a prime that is a term and every d ≥ 1. Examples only: none is the curve of the intended family.

Compiled alone against a cache built from the tree at `7fb623a1d` plus older objects (not a build at the current head); exit 0, no warnings; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

## Derive a two-query criterion for the direct compression

[The compressed action](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCompressionOrbit.lean) supplies both measurements and the Gram estimate. [The conditional result](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCompressionSource.lean) needs the following at each request. The normalized input has orthonormal columns, its range projector commutes with the retained translations, the two single-factor trace sums have the prescribed values and the full orbit moment meets the bound. A nonzero filling entry and the adjusted determinant estimates are also required. No approximating tables for the two sampled differences are needed on this route.

## The coupling exponent under any coefficient homomorphism

[JetMapWordSums](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/JetMapWordSums.lean) (general), `jet_map_word_sum`: a coefficient homomorphism maps the word table of a packed sum to the word table of the sum with the same body in the target packet, when it does so for every summand.

[TerminalNullCouplingThetaHomExponent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaHomExponent.lean): `xi_word_row_hom`, `xi_words_hom`, `coupling_exponent_hom`. A coefficient homomorphism to a packet of prime modulus p maps the coupling exponent with coefficients Λ to the coupling exponent of the target packet with the image coefficients (`arrayImage`). `project_xi_words` is the case of the degree-one projection. The application to `towerProjection` is not written.

Both elaborated alone, exit 0, no warnings, standard axioms; the completion module against the cache built from the tree at `7fb623a1d` plus older objects.

## Charge the two selected blocks separately

[The signed costs](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformPrices.lean) give a scalar on each block. Their product raised to the selected rank supplies the volume correction. [The graph estimates](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformBasis.lean) use the same basis on both sides. [The projected weights](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformCosts.lean) only need bounds on the original reader.

## Keep the exact loss from singular tuples

[The singular count](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularDensity.lean) implies that the ratio of all tuples to invertible ones is at most `(L + 1)/L` whenever `(L + 1)s ≤ p − 1` and `L ≥ 1`. [The same factor](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCounts.lean) bounds the sum of basis counts, with repetitions allowed.

## Read compressed translations from a single kernel

[Right differences](../../../Derivations/Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankRightDifference.lean) transform by conjugation. If the real range projector has entries given by the right difference times the two-dimensional identity, [the trace of each compression](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRightKernel.lean) is the group size times the coefficient at the translating element. Invariance of the coefficients under retained conjugations gives stability.

## Bound the reference energy by 1 + 1/L

[The normalized chain phase](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitNormalizedMass.lean) has correlation exactly `basisSum / basisDen`, with positive denominator. [The sharpened estimate](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitCorrelationRatio.lean) proves `L × meanEnergy ≤ L + 1` whenever `(L + 1)s ≤ p − 1` for prime p. It uses the original computed charts and counts.

## The tower projection from the residue packet

[TowerResidueHomLead](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteSeries/TowerResidueHomLead.lean) (general): `tower_residue_hom_of_lead` and `tower_residue_hom_prime_power`, the residue map of the tower packet as a coefficient homomorphism from the two conditions on the coefficients of the defining polynomial.

[TerminalNullCouplingThetaTowerExponent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerExponent.lean), `tower_projection_of_residue`: `towerProjection` from the equation, in the residue packet, of the residue jet of the exponent with the coupling exponent of the residue packet with the residues of the coefficients. The counterpart of `projection_of_routed_sum` for a residue field of any degree. The equation itself stays a hypothesis.

Both elaborated alone at the first attempt, exit 0, no warnings, standard axioms; the completion module against the cache built from the tree at `7fb623a1d` plus older objects.

## Construct the field action on the packed rows

[Multiplication by a field element](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/Words/MultiplicationMatrix.lean) has row i given by multiplying that element by X to the power i. [The first row parametrizes all matrices commuting with the companion](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/Words/MatrixChart.lean), yielding the count `p^d` from field validity. [Repeated diagonal blocks](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCopiesProduct.lean) act independently on the corresponding row blocks.

## Combine the two prime losses

[The rational correlation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselCorrelationCount.lean) of the reference samples has the same integer numerator as the Gaussian identity. [The product](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProductRatio.lean) is bounded by `N (1 + 3/L)` for total group size N once both primes meet the precision condition and L is positive. This estimate still needs the identification of the full compression moment with the scaled product.

## Apply the ratio at both ordinary primes

[The ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryReferenceRatio.lean) supplies both precision inequalities at `L = b^4`. The product bound has loss `3/L`. Separately, [the squared norm of a compression](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRangeEnergy.lean) is the trace of `Kᵀ U K Uᵀ` when the range projector equals `K ⊗ I₂`.

## Remove the exceptional column from the ordinary determinant criterion

[The two scalar multipliers](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformOrbit.lean) give the local readings on the entire selected basis. [The resulting ordinary check](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUniformSource.lean) requires the raw source, global inputs and uniform tests. This route dispenses with the live filling entry and its separate first-column price.

## Arrays of images, moved out of GRH

[SequenceImageArray](../../../Derivations/Lean/IPRADerivations/Foundations/SequenceImageArray.lean) (general): `columnImage`, `arrayImage` (moved from `TerminalNullCouplingThetaHomExponent`), `array_image_at`, and the constructed array `imageArray` with `image_array_entry` and `array_image_map`.

Corollaries without a hypothesis on the coefficients: `coupling_exponent_hom_array` and `tower_projection_of_residue_array`. For the tower, one equation in the residue packet remains as a hypothesis.

All three modules elaborated alone, exit 0, no warnings, standard axioms.

## Evaluate the traces and correlation of the product kernel

[The coefficient](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAverageKernel.lean) is the product of the two reference values times the density. [For a column isometry with this range](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAverageKernel.lean), the trace tests and stability hold at the query. [The simultaneous correlation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAverageCorrelation.lean) is the density squared times the product of the two reference correlations.

## Use one signed estimate for the determinant costs

[Combine the three charges](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateVolumeCancellation.lean) over their common denominator before comparing with the combined allowance. This permits a saving in one term to pay for a larger cost in another. The previous three separate estimates suffice by `of_separate`. [The geometry test](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGeometry.lean) now uses this combined inequality.

## Identify the full orbit moment with a conjugation correlation

[Each column of a right invariant kernel](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelCorrelation.lean) enumerates every group rank once. Under translation the rank is conjugated. [The full moment](../../../Derivations/Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRightMoment.lean) is therefore exactly the group order times the correlation of the coefficients.

## Discharge the full orbit moment for the proposed range

[The width equation](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAverageMoment.lean) gives `s = N × density`. The two-prime bound and the moment identity then give `b^4 × moment ≤ (b^4 + 3) × s²`. [At the ordinary query](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAverageMoment.lean) only the Gram and range tests are needed for this estimate. Constructing such columns with an admissible source width remains open.

## Separate the coordinate probes from Fourier inversion

[Single-entry trace pairings](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitPointPair.lean) and [unit-vector probes](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitUnitProbe.lean) use only the tuple arithmetic. Their proofs are now available without importing the GRH argument.

## Reduce the two ordinary requests to the average range and uniform determinant tests

[The orbit construction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAverageOrbit.lean) uses the normalized input for the reference model. [The conditional theorem `rh_of_average`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAverageSource.lean) needs a compatible source shape, positive frame power, the column Gram and range equations and the uniform determinant tests at each request. The source width must agree with the trace of the proposed projector. Neither that compatibility nor the determinant estimates have been established for an actual pair of witnesses.

## Derive the initial count for a sum of companion blocks

[Each block](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/Words/CompanionBlocks.lean) contributes one arbitrary field element to the intertwiner space. [The primary norm reduction](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompanionNorm.lean) now constructs the invertible matrix, the prefix stability and the lower stages of the count from the polynomial data and split maps. Class and weight profiles, frame counts, the last lift and top weight remain inputs.

## The tower projection reaches the projected coupling and the gap family

[TerminalNullCouplingThetaPrimeExponent](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaPrimeExponent.lean), `prime_exponent_projected`: in any packet of modulus p and width I, the word table of the coupling exponent is `projectedCoupling` at width I. No projection is involved.

[TerminalNullCouplingThetaTowerProjected](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaTowerProjected.lean): `tower_projection_of_projected` (the tower hypothesis from the equation of the residue jet of the exponent with `projectedCoupling` at the width of the residue packet) and `tower_projection_of_gap_family` (from the equation with a gap family and the Gram routes of `network_resolution`, over any monic relation of that width).

The equation with the gap family and the Gram routes stay hypotheses; no network is constructed.

Both elaborated alone at the first attempt, exit 0, no warnings, standard axioms, against the cache built from the tree at `7fb623a1d` plus older objects.

## Compute the signed scalar allowances

[The local readings](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformQuote.lean) hold at every prime. Thus the two local correction rows may be zero. [Their ceiling terms](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateZeroCorrections.lean) then vanish exactly. [The remaining checks](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexUniformCaps.lean) keep the actual signed scalar costs in a single Archimedean inequality along with the field, address, matrix and independence conditions.

## Combine the computed allowances with the average construction

[The quoted determinant criterion](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryQuotedOrbit.lean) accepts any verified orbit. [The resulting conditional RH theorem](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAverageCaps.lean) allows separate widths, source shapes and precision parameters for the two queries. The matrix and geometric estimates still need proofs for actual inputs.
