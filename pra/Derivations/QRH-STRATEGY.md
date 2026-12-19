# Quasi-RH and the determinant route to RH in iPRA

This note compares the two Lean proofs at [commit 0b05ceb154f3](https://github.com/VladimirReshetnikov/RH/commit/0b05ceb154f325a50895149c83006e4c7b53c19a).
Here **QRH** means that $\zeta(s)\ne 0$ when $\Re s>7/8$.
The goal in [the iPRA library](README.md) is to prove that an iPRA derivation
of ordinary RH exists. This note proposes work toward that goal. The [GRH ledger](GRH-CLAIMS.md) tracks the formal work.

**Recommendation.** Keep the determinant argument as the main route to ordinary
RH in iPRA. Test QRH as a fixed-exponent milestone on that route. The most
promising idea to borrow from `qrh` is a finite identity for Gram sums with
coprimality restrictions. Porting the whole proof would also require effective
versions of its Hecke character, cubic sieve and spectral arguments.

## How the proofs exclude zeros

Both proofs first address a family of L-functions. The difference that matters
for iPRA is which estimate must hold uniformly.

| | [`grh/Lean/grh`](../../grh/Lean/grh/src/Main.lean) | [`qrh`](../../qrh/OAI/NumberTheory/DirichletL/Nonvanishing.lean) |
|---|---|---|
| Dirichlet L-function conclusion, away from poles | No zeros for $\Re s>1/2$ | No zeros for $\Re s>7/8$ |
| Auxiliary family | Dirichlet characters at a raised level and their quadratic twists | Hecke characters over the Eisenstein integers |
| Main estimate | Two bounds on the same index-corrected covolume | Two bounds relating a prime sum to an inverse Mellin transform |
| Contradiction | A one-sided prime remainder bound excludes a proposed zero | Analytic continuation excludes zeros close to the supremum of their real parts |

### The determinant proof

For a suitable modulus $q$ and auxiliary prime $d$, the proof studies the
centered remainder

$$
R_{q,d}(x)=
\sum_{\substack{n\le x\\ n\equiv 1\pmod q}}
\Lambda(n)\left(1-\left(\frac{n}{d}\right)\right)
\left(\frac{1}{n}-\frac{1}{x}\right)
-\frac{\log x}{\varphi(q)}-c_{q,d}.
$$

1. Theta lifts give [short integral forms](../../grh/Lean/grh/src/New/Reduction/ShortAndEnough.lean) with controlled index.
2. A [second-moment argument](../../grh/Lean/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean) gives enough independent translates to span almost the entire target space.
3. [Determinant heights and twists](../../grh/Lean/grh/src/New/Determinant/Twist/LongForms.lean) give a lower bound on the covolume of such a family.

Comparing the upper and lower bounds cancels their main terms. The result is
[`New.star_inequality`](../../grh/Lean/grh/src/New/Reduction/MainInequality.lean#L85),

$$
m\cdot\mathrm{totalRemainder}\le 11fa(\log b)^4.
$$

The construction gives $m\ge\sqrt{x}$. After [eliminating the distant cutoff
and bounding losses](../../grh/Lean/grh/src/New/Reduction/OneSidedBound.lean#L190),
one gets $R_{q,d}(x)\le x^{-1/2+\varepsilon}$ eventually for every
$\varepsilon>0$. The [one-sided criterion](../../grh/Lean/grh/src/New/Reduction/Zeros/Criterion.lean#L37)
only needs an eventual **upper** bound $x^{b-1}$ for every prescribed auxiliary prime
$d$ to exclude zeros with real part greater than $b$, where $b>1/2$.
In particular, $b=7/8$ needs only $x^{-1/8}$.

### The QRH proof

Let $\beta$ be the [supremum of the real parts of zeros](../../qrh/OAI/NumberTheory/DirichletL/Hecke/ZeroSupremum.lean#L10)
in the [Hecke family](../../qrh/OAI/NumberTheory/DirichletL/Hecke/Family.lean#L13),
including $1/2$ in the set to ensure it is nonempty. Suppose $\beta>7/8$.
Choose a primitive character with a zero whose real part is sufficiently
close to $\beta$. Removing finitely many Euler factors gives a character
$\chi$ with the same zero.

The proof constructs a prime-ideal sum $J$ and a [Gaussian-smoothed inverse
Mellin transform](../../qrh/OAI/NumberTheory/DirichletL/Hecke/Signal.lean#L14)
$S$ of a regularized reciprocal $H(s)/L(s,\chi)$, normalized by $Z^{-11/16}$.
The factor $H$ is analytic and satisfies $|H-1|\le 1/2$ for $\Re s>7/8$.
The [two estimates](../../qrh/OAI/NumberTheory/DirichletL/Hecke/CommonProbe.lean#L13)
use exponents $0<\omega<\beta-7/8$ and $\sigma>0$ uniform across primitive characters.

$$
J(Z)=O(Z^{3/16+\omega}),\qquad
J(Z)-S(Z)=O(Z^{\beta-11/16-\sigma}).
$$

Undoing the normalization and applying [analytic continuation](../../qrh/OAI/NumberTheory/DirichletL/Hecke/SignalIdentity.lean#L103)
excludes zeros with

$$
\Re s>\max(7/8+\omega,\ \beta-\sigma).
$$

Both entries are strictly below $\beta$, contradicting the choice of zero.
[Factorization over the Eisenstein field](../../qrh/OAI/NumberTheory/DirichletL/Hecke/Dirichlet.lean)
then transfers the conclusion to Dirichlet L-functions and hence to zeta.

### Why rebalancing the QRH scales does not reach RH

The nominal scales are $X=Z^{17/48}$ and $Y=Z^{23/48}$.
The following calculation varies them to $X=Z^u$ and $Y=Z^v$ while keeping
[the product exponent](../../qrh/OAI/NumberTheory/DirichletL/Detector/LowNominalGeometry.lean#L55)
$u+v=5/6$. Ignore fixed factors and small exponent losses.

* The [Gram estimate](../../qrh/OAI/NumberTheory/DirichletL/Detector/LowGramScale.lean#L37)
  has scale $\sqrt{X(Y/X)^{1/6}}$, with exponent $(5u+v)/12$.
* The [signal scale](../../qrh/OAI/NumberTheory/DirichletL/Detector/PrincipalRemainderBounds.lean#L518)
  at real part $a$, with $\xi=1/6$ and $\upsilon=1$, is
  $X^{1/3}Z^{a+1/6-1}Z^{1/36}$, with exponent $a-29/36+u/3$.
  The last factor comes from the product over the auxiliary slots.

For the signal exponent to exceed the Gram exponent one needs

$$
a>\frac{29}{36}+\frac{5u+v}{12}-\frac{u}{3}
=\frac{29}{36}+\frac{u+v}{12}=\frac{7}{8}.
$$

At the original scales the two exponents are $a-11/16$ and $3/16$.
Their difference stays fixed under this rebalancing. This calculation concerns
the displayed estimates only. Stronger estimates or a different detector could
change the threshold.

## What can iPRA reuse?

The existing [ordinary RH derivability theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryHypothesisDerivability.lean#L43)
separates ordinary RH from a second obligation. The arithmetic matrix must
also hold at every nonstandard element of every countable model of the axioms.
Once a QRH sentence with a universal quantifier-free matrix has been justified,
the [general completeness theorem](Lean/IPRADerivations/Foundations/ModelCompleteness.lean#L1418)
offers the same approach. The standalone Lean proofs can address the standard
part. The nonstandard part requires its own argument.

| Existing work | Arithmetize `qrh` | Weaken the determinant argument |
|---|---|---|
| iPRA proof calculus, primitive recursion, bounded search, integer and rational arithmetic | Reuse directly | Reuse directly |
| Finite complex analysis, Taylor bounds, contours, Euler products and Perron sums | Reuse many lemmas for new approximations | Adapt existing estimates and cutoffs |
| Characters and prime sums | Extend to ideals and Hecke characters | Retain the existing character and twist machinery |
| Finite linear algebra and Gram estimates | Reuse for new sieve and moment bounds | Retain the existing rank and determinant reductions |
| Arithmetic RH sentence and semantic proofs | Adapt to the weaker exponent | Same adaptation |
| Hard remaining estimates | Develop effective cubic sums, large sieves, spectral and moment arguments | Supply compatible rank, valuation and height data with sufficient accuracy |

For scale, the transitive local imports of two existing iPRA theorems overlap substantially.

| Starting module | Modules reached |
|---|---:|
| [`OrdinaryInvolutionScalarEndpoint`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryInvolutionScalarEndpoint.lean) | 5,662 |
| [`OrdinaryPrimePowerHighOrdinate`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerHighOrdinate.lean) | 2,873 |
| Intersection | **2,855** |

The counts include each starting module and recursively follow `import` and
`public import` lines under `IPRADerivations` at the revision above. Of the
shared modules, 963 are in `Analysis` and 1,292 in `AnalyticNumberTheory/GRH`.
These counts measure shared dependencies within the existing library. They
cannot estimate the percentage of a QRH port already complete.

In particular, a direct port would need to handle the [quadratic](../../qrh/OAI/NumberTheory/DirichletL/QuadraticSieve/LogarithmicLoss.lean#L474) and [cubic large sieves](../../qrh/OAI/NumberTheory/DirichletL/CubicSieve/Sharp.lean#L55),
[compactness in the spectral argument](../../qrh/OAI/NumberTheory/DirichletL/CubicSieve/RadialWindows.lean#L518)
and [moment induction](../../qrh/OAI/NumberTheory/DirichletL/Energy/CertifiedExistence.lean).
The main question is how to obtain bounds valid at the required inputs in
nonstandard models.

## A fixed-exponent milestone on the determinant route

### Proposed arithmetic statement

Keep the [ordinary specialization](Lean/IPRADerivations/AnalyticNumberTheory/Riemann/Hierarchy.lean) $(d,H,u,v)=(1,0,0,1)$ of [`dyadicGap` and `allowance`](Lean/IPRADerivations/AnalyticNumberTheory/Riemann/Hypotheses.lean#L14).
Write $G(n)$ for the absolute difference of the coded log prime product at
$2n$ and twice its value at $n$, and $A(n)$ for the allowance. For $n\ge100$,
consider the following two bounds.

| Statement | Integer inequality |
|---|---|
| Existing RH matrix | $G(n)^2\le n A(n)^2$ |
| Candidate QRH matrix | $G(n)^8\le n^7 A(n)^8$ |

Raising the first inequality to the fourth power and using $n^4\le n^7$
gives the second. The candidate still needs a proof of equivalence to analytic
QRH, including constants, rounding errors and the finite initial range.
Start with the existing [forward](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SemanticForwardOrdinary.lean)
and [converse](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SemanticConverse.lean)
arguments. A rational exponent $p/q$ with $q>0$ would use $G^q\le n^p A^q$.

### What a fixed parameter would buy

The proved iPRA implication [`near_bound_of_scalar11`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/ScalarElevenCofinal.lean#L120)
assumes both source conditions, a sufficiently large cutoff, a positive scale
and the scalar inequality $T\le W+11U$. For the positive part $E/D$ of the
centered **near** remainder, its conclusion is

$$
n^t E^{2t}\le D^{2t}n.
$$

For positive $n,D,t$ this corresponds to $E/D\le n^{-1/2+1/(2t)}$.
The last column below describes what the classical criterion would give **if**
that decay were transferred to the required prime remainders.

| $t$ | Near remainder bound | Classical threshold |
|---:|---:|---:|
| 2 | $n^{-1/4}$ | $3/4$ |
| 3 | $n^{-1/3}$ | $2/3$ |
| 4 | $n^{-3/8}$ | $5/8$ |
| 8 | $n^{-7/16}$ | $9/16$ |

Already at $t=2$, canceling $n\ge1$ gives $nE^4\le D^4$. Squaring and
weakening gives $nE^8\le D^8$, exactly the integer form of the $n^{-1/8}$
bound. This calculation avoids division by $D$.

**The transfer remains open.** The [ordinary RH reduction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryScalarModels.lean#L25)
uses a moving order and asks for data at both the cutoff and twice the cutoff.
Fixing $t$ changes the sources and the cutoff requirements. A proof must
connect the resulting near bounds to the proposed QRH matrix uniformly,
including the errors from finite approximations. It must also discharge the
scalar hypotheses. One [sufficient determinant condition](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMaximum.lean#L41)
requires a nonzero rational norm, suitable dimensions and rank, and a height
bound computed from the local valuations of that **same norm**. The QRH proof
supplies no such witnesses.

## Three ideas worth testing for RH

1. **Coprimality in Gram sums.** The [disjoint Gram expansion](../../qrh/OAI/NumberTheory/DirichletL/CubicSieve/CrossFactorization.lean#L405)
   rewrites a restriction on pairs of finite supports as a sum of squares with signs.

   $$
   \sum_{S_i\cap S_j=\varnothing}\overline{z_i}z_j
   =\sum_D(-1)^{|D|}\left|\sum_{i:D\subseteq S_i}z_i\right|^2.
   $$

   Here $D$ runs over subsets of a finite set containing all supports.
   The [coefficient energy](../../qrh/OAI/NumberTheory/DirichletL/CubicSieve/CrossFactorization.lean#L446)
   incurs a factor $2^{|S_i|}$ per coefficient. Test whether the correlations
   in [`SpreadInducedRequest.estimates`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadOriginalMoments.lean#L31)
   admit this form using the existing [Möbius mask](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Mobius/CoprimeMask.lean#L89).
   Check the resulting loss against the required near-full rank before developing the general lemma.

2. **Choosing a height window.** [`exists_buffered_bin`](../../qrh/OAI/NumberTheory/DirichletL/Detector.lean#L41)
   uses telescoping to find two consecutive windows where the maximum increases
   by at most one grid step. [Applied to zeros](../../qrh/OAI/NumberTheory/DirichletL/PrimeRows/DetectorBins.lean#L44),
   this leaves room to the right of a nearly extremal zero. Try the finite
   argument on a common list of approximate roots. If successive windows use
   different approximations, bound the discrepancy first. Window selection
   alone does not exclude the extremal root.

3. **Track exponent losses explicitly.** Follow the [endpoint margin](../../qrh/OAI/NumberTheory/DirichletL/Endpoint.lean#L68)
   and [width schedule](../../qrh/OAI/NumberTheory/DirichletL/Energy/WidthSchedule.lean)
   in `qrh`. At the classical level the gap from $-1/2$ to $-1/8$ leaves
   $3/8$ in the exponent for **all** losses together. The [signed remainder
   inequality](../../grh/Lean/grh/src/New/Reduction/OneSidedBound.lean#L38)
   makes the dependence on the loss factor explicit. Test weaker determinant
   estimates against that margin. For full RH the extra exponent must become
   arbitrarily small, with cutoffs that still work at the moving order.

## Suggested order of work

1. Define the rational-exponent matrix and verify that $1/2$ recovers the existing sentence. Establish the semantic equivalence for $7/8$.
2. Isolate the implication from $nE^8\le D^8$ at the required sources and cutoffs to the QRH sentence. Identify every use of a moving order.
3. Compute the largest losses the resulting finite argument permits. Test the Gram identity against the actual translated forms and the rank condition.
4. Pursue the fixed-exponent milestone if it materially weakens the remaining determinant obligations. Carry any uniform improvements back to RH.
