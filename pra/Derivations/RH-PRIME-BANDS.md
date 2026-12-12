# A finite comparison with the OpenAI proof of RH

The [ordinary RH milestone](GRH-CLAIMS.md#the-rh-milestone) asks for
`Prf PRAAx [] RiemannIPRA.RH`. The [scope note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md)
and [Lean implementation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L25)
give Mathlib's analytic RH as a consequence of the theorem for number fields.
The [comparator configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json)
distinguishes the challenge statements from the solution. This comparison
uses the source and the preprint. We have not run the external comparator.

**Recommendation.** Retain the determinant proof as the main route. Test
Gaussian smoothing at the existing finite root cut as a separate route.
Two finite steps of that experiment are checked below. The main
question is whether the prime excess can be detected before the
errors in the approximations become too large.

## Where the arguments meet

For ordinary RH the [paper's rational case](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L652-L728)
weights each prime by $(p-1)\log p/p^2$. Its contradiction requires
excess over $\log q$ for one common set of intervals under many dilations.
The [regularity hypotheses](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1619-L1651) on the intervals matter.
An estimate for a single dilation does not suffice.

The paper derives opposite bounds on the increase in a tensor functional
per output. The [upper bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2977-L3007) uses the prime excess.
The [lower bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L11427-L11454) constructs independent digits
with the required multiplicities. A quantitative version could bypass
our finite representation projections, lattice counts and CM theta
values. The two bounds concern the same tensor. Neither gives a Gram
estimate for our matrices or a lower bound on the rank of our lifts.

The best interface here is
[`rh_of_root_exclusion`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/RHRootGuardExclusion.lean).
It suffices to derive a contradiction in each of two contexts, one at
$N=t+100$ and one at $2N$. Each supplies a crossed entry in a computed
Taylor split whose real part exceeds $1/2+1/(16T)$, with $T$ the
[binary length of twice the base cutoff](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Contours/Rectangles/OneSidedReportScaleTerms.lean).
The entry is an approximation. Applying an explicit formula for an exact
zero to it requires a separate argument. In particular, the paper's use of a genuine zero
with real part below one cannot be deduced solely from a failed cut,
whose rectangle extends rightward to two.

## Two finite simplifications

### An explicit Gaussian parameter

In the [smoothing argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1874-L1967), write $w$ for the
dilated log scale divided by the original log scale. The magnitude of a
zero's contribution depends on the rate

$$
f(w)=(\beta-1)w+\frac{(1-\beta)^2-\gamma^2}{2C}.
$$

Take $\beta=x/D$, $|\gamma|=y/D$, $c=1/C$ and
$\delta=1/(256T)$. For $T\ge4$ this meets $0<\delta<10^{-3}$.
[`OrdinaryGaussianRates.at_crossing`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianRates.lean)
proves the cleared inequality $f(1)>-1/2+9\delta$ in the actual root
context whenever $C\ge 1+32Ty^2$. Indeed, the possible loss
$\gamma^2/(2C)$ is at most $1/(64T)$, whereas the cut gives a
margin greater than $1/(16T)$.

**Choosing the scale before choosing the grid.** A direct way to break
ties on a finite list is to make $C$ large enough to dominate the sums of
squared numerators in the comparisons. The bounds in the same module,
`larger_real` and `lower_ordinate`, implement this with an explicit
pairwise threshold. Refining the grid can then raise $C$ and weaken
the Gaussian decay at high ordinates.

The following choice avoids this dependence. Let $J$ be the height
index of the report and put

$$
H=J+1,\quad C_0=1+128T+32TH^2,\quad
P=8D^2,\quad A=C_0P+1,\quad C=A/P .
$$

Here $D$ is any positive common denominator for the grid. Throughout

$$
|w-1|\le 1/(2A)
$$

we have three estimates in iPRA. Each is stated with denominators
cleared and $w=W/V$ with $V>0$.

* **The crossed entry.** [The report geometry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianReport.lean)
  bounds its absolute ordinate by $H$. The [rational window bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianWindow.lean)
  then gives $f(w)>-1/2+8\delta$. The theorem `report_window` uses
  only the upper endpoint of the window and works even if the entry
  is written with a different denominator.
* **Competing entries.** For grid points $0\le x\le2D$ and $y\ge0$,
  [compare_scores and score_gap](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianTilt.lean)
  order distinct pairs $(x,y)$ independently of $w$. The winning
  rate exceeds the other by at least $1/(2AD)$.
* **High ordinates.** For any $0\le\beta\le2$ and
  $\gamma^2\ge1+12(C_0+1)$, [tilted_tail](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianShared.lean)
  gives $f(w)\le-1-(\gamma^2-1)/(4C)$. This follows from a
  [quadratic estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianTail.lean) valid for every
  $0<C\le C_0+1$. The cutoff is independent of $D$.

To see the ordering, add $w$ to the rate and multiply by $AD$.
The result is

$$
4D\big(2DC_0 x+(D-x)^2-y^2\big) + \big(1+A(w-1)\big)x.
$$

The first term is a multiple of $4D$. The second lies between
$x/2$ and $3x/2$, hence between zero and $3D$. It preserves every
strict comparison of the first terms. At a tie it separates distinct
abscissas by at least $1/2$. If the abscissas agree, equality of the
first terms also forces equal absolute ordinates.

This separates **rational data**. The gap and window can shrink as
$D$ grows. A root approximation accurate to $1/D$ alone would not
justify resolving a gap of order $1/D^3$. We still need a bound on
the total tail, control of approximation errors and a phase argument
for coincident or very close contributions.

### Separate all the prime samples at once

For the [interval selection](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2005-L2099) use the period
$\log q$ with integer $q\ge2$. For distinct primes $p,r\le B$,
compare $p q^a$ and $r q^b$. Cancel the smaller power. A prime on
one side differs from a multiple of another prime on the other side.
The absolute gap is at least one and the smaller integer is at most $B$.
The ratio of larger to smaller is therefore at least $1+1/B$.

[`OrdinaryPrimeBands.unique_in_band`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimeBands.lean)
proves in iPRA that a common dilation cannot put two such primes
into $[L,U]$ if $BU<(B+1)L$. Negative lift indices can be cleared
by adding the same integer to both exponents. Rational endpoints and
dilations admit a common denominator.

At a fixed dilation the enlarged neighborhoods used by the random cuts
are disjoint as soon as their log width is below $\log(1+1/B)$.
Here $B$ can be rounded up from $Xm^{2\xi}$ and the width is
$O(m^{-8})$, so this holds eventually in the paper's regime.
Thus for this period one can use a single independence estimate over
all primes, dropping the subdivision by log size. This observation
does not cover an arbitrary real period. It also leaves the concentration
estimate and simultaneous choice over a finite dilation net to prove.

## What would justify changing routes?

1. **A finite explicit formula.** Starting from the failed Taylor cut,
   obtain a common family of dilations with the required weighted excess.
   Budget the error in the roots, their phases, the omitted ordinates,
   higher powers and trimming. The checked calculations above
   give rate, separation and pointwise tail bounds.
2. **Quantitative tensor comparison.** Replace the simultaneous choice
   of [tensor functionals](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2342-L2378) and the
   [limiting construction of certificates](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L5501-L5566)
   with bounds usable in the object theory. The proof passes to an
   [ultrafilter](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L5672-L5736) to obtain a limiting algebra
   and uses [another limit](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L5840-L5851) in the activation
   argument. Finite certificates in the conclusion alone give no
   primitive-recursive size bound for varying inputs. These uses of
   limits leave open whether efficient finite replacements exist.
3. **A common scale.** Produce both bounds for one finite tensor at
   the scale allowed by step 1. The paper fixes $\delta$ before sending
   $X$ to infinity. Here $\delta$ varies with the input. The two
   asymptotic error terms must be small enough at a scale where the
   finite Taylor approximation is still valid.

The [Vandermonde example](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L546-L585) also suggests independent
triangular changes at each prime. We already allow
[prime-dependent changes](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryInvolutionChangeEndpoint.lean).
The elementary polynomial $Y^p-Y$ vanishes on the prime field. It can
fail on larger residue fields, and the reference
[Frobenius factors](../../grh/Lean/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean)
also involve twisted matrices and cofactors. The example alone does
not supply the required column valuations or multiplicity.
