# Rotation averages in the ordinary RH determinant argument

The conclusion of
[`coefficients_full_of_rotations`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotatedRank.lean)
and the earlier
[`coefficients_full_of_exponential_samples`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalExponentialRank.lean)
has the form of the column rank hypothesis in
[`reference_estimate`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRepresentativeEstimate.lean).
Both iPRA derivations are conditional. Producing their inputs from the ordinary
theta construction remains open, as do the other hypotheses of that estimate.

## What the derivation computes

Use $M$ quadrature rows and $N$ terms per row. Suppress the common input $x$.
Given reference terms $a_j$, scalars $b_i$ and arbitrary higher coefficients,
[`family`](Lean/IPRADerivations/Analysis/Exponential/Polynomials/GaussianExponentialFamily.lean)
constructs

$$
C_{ij}(z)=a_j b_i+zC'_{ij}(z),\qquad D_{ij}(z)=zD'_{ij}(z).
$$

Write $m,r$ for their degree bounds and $E_K$ for the exponential series
through degree $K$. The sample is the conjugate of

$$
\sum_{j<N} C_{ij}(z) E_{K+t}(D_{ij}(z)).
$$

At zero this conjugate equals $y_0\overline{b_i}$, where
$y_0=\overline{\sum_j a_j}$. For raw weights $u_i$ put

$$
\sigma=\sum_{i<M}\overline{b_i}u_i,\qquad w_i=u_i/\sigma .
$$

The proof needs $\sigma\ne 0$. The normalized identity
$\sum_i\overline{b_i}w_i=1$ is exact. The bound on the average also
accounts for the size of the normalized weights, which can be large.

1. Given $Q\ge1$, [`normalized_recovery`](Lean/IPRADerivations/Analysis/Polynomials/Evaluation/Circle/GaussianNormalizedExponentialAverage.lean)
   computes integral bounds $g_i$ for $|w_i|$ and sets $q=1+3Q\sum_i g_i$.
2. Take $H,B$ to be maxima of the rounded Horner bounds for $C,D$
   on the unit disk. The [exponential cutoff](Lean/IPRADerivations/Analysis/Exponential/Polynomials/GaussianExponentialPolynomialTail.lean)
   is $K=2(2B+1)+\ell(NHq)$, where $\ell(s)$ is the least nonnegative
   integer $j$ with $s\le2^j$.
3. Put $d=m+Kr$ and $L=2^{1+\ell(d)}$. The
   [common grid](Lean/IPRADerivations/Analysis/Polynomials/Evaluation/Circle/GaussianExponentialCommonGrid.lean)
   uses the coefficients at order $K$ to choose a precision for $L$
   Gaussian rational points $z_s$ of modulus one.
4. With $P_{si}$ the conjugate sample at $z_s$, the resulting estimate is

$$
\left|L y_0-\sum_{s<L}\sum_{i<M}P_{si}w_i\right|\le L/Q .
$$

It holds for **every** later order $K+t$ on the same grid. The sample
count, the grid, and the weights are independent of $t$.

## What must still be supplied for rank

Work on the kernel of the raw row matrix $J$ before applying the inverse
metric. For each significant column take $y$ from the pair containing the largest
absolute coordinate, comparing both real and imaginary parts. The
[column test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalExponentialColumn.lean)
allows different grids for different columns. Use $Q=\Lambda T$, where
$\Lambda$ is the comparison denominator and $B_0/T$ the sample tolerance.

* Bound $|y-y_0|\le F/Q$ with $F+1\le 4SB_0$.
* For every translated sample give a value within $B_0/(2T)$ whose
  magnitude is at most that of some sample in the same column.
* Bound the change of weight $|w_i-W_{si}|\le4g_{si}/\Lambda$ with
  $\sum_i g_{si}\le S$. The [midpoint comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDirectSampleCover.lean)
  computes the common comparison values. These $g_{si}$ control weight
  differences and serve a different purpose from the $g_i$ above.
* For $\sum_{s,i} P_{si}W_{si}$ supply
  [one pair of period rows](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAggregatePeriod.lean)
  per significant column. The entrywise error $E/Q$ before projection
  and sample error $A/Q$ must satisfy $A+2kEH_K\le 4LSB_0$,
  where $k$ is the number of columns and $H_K$ bounds the kernel entries.

The earlier rank theorem takes $S=Rc$ and $\Lambda=R(c^e-2)$ with
$R\ge1,c\ge6,e\ge3$. It also needs a nonsingular metric and a
[recovery estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSampleMassRecovery.lean)
for a fixed full-column-rank matrix. The recovery error must fit the
rational separation bound. A large grid alone gives no such guarantee.

## Leading minors as amplitude polynomials

The source
[order on the signed basis](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ExchangeData.lean)
assigns $-1-j$ on the positive side and $j$ on the negative side. The
[highest vector](../../grh/Lean/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean)
is a product of leading minors. The following finite matrix identities
are proved in iPRA for Gaussian rational entries.

Let $Y$ be $s$ by $n$ and $M$ be $n$ by $s$, with $1\le n$ and $s\le n$.
For a nonnegative integer $\delta$ put $w=\sum_{i<s}(i+\delta)$.
The theorem
[`determinant_rotation`](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianRotatedCauchyBinet.lean)
proves

$$
\det(Y\,\mathrm{diag}(z^{j+\delta})M)=z^w P(z),\qquad
P(z)=\sum_{0\le j_0<\cdots<j_{s-1}<n}
 z^{\sum_{i<s}(j_i-i)}\det(Y_{:,J})\det(M_{J,:}).
$$

The code computes $P$ before evaluating at $z$. It never divides by
$z$ or by a minor. Here are the two bounds behind the construction.

* Each $j_i$ lies between $i$ and $n-s+i$. The proof of
  [`displacement_le`](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianIncreasingDisplacement.lean)
  gives the degree bound $s(n-s)$. The [coefficient list](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianMinorPolynomial.lean)
  uses $1+s(n-s)$ slots even though the sum scans $n^s$ words.
* Only the [initial segment](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianInitialWord.lean)
  has displacement zero among increasing words. Thus
  [`at_zero`](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianMinorProjection.lean)
  gives $P(0)=\det(Y_{:,[s]})\det(M_{[s],:})$, where $[s]=\{0,\ldots,s-1\}$.
  The statement includes singular leading blocks and the empty selection.

For a [product of these determinants](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianProductOfMinors.lean),
`chain_rotation` adds their initial weights and `chain_length` adds their
degree bounds. At zero, `chain_center` separates the product of the
left leading minors from the product of the right leading minors.
If these two products equal $a_j$ and $b_i$ respectively,
[`amplitude_rotation`](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianMinorAmplitude.lean)
computes the higher amplitude coefficients for the exponential family
above. The [uniform version](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/GaussianUniformMinorAmplitudes.lean)
constructs both profiles when the left matrices depend on the summand
$j$, the right matrices depend on the row $i$, and the dimensions and
shifts depend only on the shared input. For factors indexed by $t$,
its degree budget and initial weight are

$$
m=\sum_t s_t(n_t-s_t),\qquad
w=\sum_t\sum_{l<s_t}(l+\delta_t).
$$

Thus the same amplitude width works across the family. This requires
proving that the theta data admit this separation, including the
finite-coordinate factors and phases.

The [exponent constructor](Lean/IPRADerivations/Analysis/Exponential/Polynomials/GaussianPositiveExponent.lean)
handles $D_{ij}(z)=\sum_{t<R_{ij}} c_{ijt} z^{1+e_{ijt}}$ when
$e_{ijt}\le d(x)$. The count, coefficients and individual exponents
may vary across the samples. The width parameter for the exponential
family is $r=1+d(x)$, so $D_{ij}(0)=0$ by construction.

## From the quadratic pairing to samples

Take Gaussian rational matrices $X$ of size $A\times B$, $U$ of size
$C\times A$ and $P$ of size $C\times B$. The matrices may depend on
$i,j$. Only their dimensions need to be common. Put

$$
X(z)_{ab}=z^{1+a+b}X_{ab},\qquad
D_{ij}(z)=\operatorname{tr}(P^* U X(z)).
$$

The [pairing calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianQuadraticPairingExponent.lean)
computes the coefficients by summing $X_{ab}(P^* U)_{ba}$ at the
corresponding powers. It uses $r=1+\max(A-1,0)+\max(B-1,0)$, also
when the rectangle is empty. The positive powers ensure that the
exponential contributes exactly one at the center.

Let $H_{ij}(z)$ denote the product of rotated determinants above.
Write $R_i(z)$ for the sum of the original expressions at any fixed
truncation order $h$. The [sum identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMinorExponentialSum.lean)
gives

$$
R_i(z)=\sum_{j<N}H_{ij}(z)E_h(D_{ij}(z))
      =z^w\sum_{j<N} C_{ij}(z) E_h(D_{ij}(z)).
$$

This holds even at zero. At a unit grid point $z_s$ the
[actual sample](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMinorExponentialSample.lean)
at order $h=K+t$ is therefore $P_{si}=z_s^w\overline{R_i(z_s)}$.
The [cover transfer](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotatedSampleCover.lean)
applies the same map $v\mapsto z_s^w\overline v$ to a comparison
value for $R_i(z_s)$. It preserves the index of the paired sample,
the magnitude bound, the tolerance $B_0/(2T)$ and the weight budget.
Thus the geometric comparison can be done directly on the original sums.

There is also a conditional [bound for all truncations](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianQuadraticExponentialRadius.lean).
Write $\mathcal E$ for the squared Frobenius norm. For $|z|=1$ set
$U'=U\,\mathrm{diag}(z^{1+a})$. Suppose $d,t_0\ge1$ and

$$
d\mathcal E(P)\le p,\qquad d\mathcal E(U)\le f,\qquad
t_0^2\mathcal E(U'X)\le s_0^2\mathcal E(U').
$$

The [factorization](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotationThroughProduct.lean)
$U X(z)=U'X\,\mathrm{diag}(z^b)$ preserves the output energy of $U'X$.
[Frobenius Cauchy–Schwarz](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/Frobenius/GaussianScaledPairingCaps.lean)
then gives a rational bound, including when either energy vanishes.

$$
|D_{ij}(z)|\le \rho=\frac{s_0(p+f)}{2t_0d},\qquad
|E_h(D_{ij}(z))|\le E_h(\rho)\quad\text{for every }h.
$$

## Rank from the original sums

The [weighted identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotatedKernel.lean)
moves the common character into the weights. For any $W_{si}$, even
when it depends on the rotation, we have

$$
\sum_{s,i} P_{si} W_{si}
=\overline{\sum_{s,i} R_i(z_s)\,\overline{z_s^w W_{si}}}.
$$

This is exact in iPRA. Thus the geometric estimate for one period
can use the original sums, with the indicated conjugations.

There is a better precision choice when the quadrature weights shrink
with the mesh. Suppose $\sum_i\overline{b_i}w_i=1$ and $|w_i|\le g_i/R$
with $R\ge1$ and $\sum_i g_i\le GR$.
[Mass recovery](Lean/IPRADerivations/Analysis/Polynomials/Evaluation/Circle/GaussianExponentialMassRecovery.lean)
uses $q=1+3GQ$. This target can stay fixed when splitting each
weight into many equal parts. For example, duplicating a node $u$
times and dividing each weight by $u$ allows the same $G$ by
replacing $R$ by $uR$ and repeating the old numerators. The costs of
the amplitude and exponent, and the precision of the rotation itself,
still have to be controlled.

The [column test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotatedPeriodTest.lean)
combines this estimate with the original sample cover and the aggregate
period. The [rank theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRotatedRank.lean)
allows a different choice of dimensions, $M,N,t,R,G$ and period
witnesses for each column. It uses $\Lambda\ge1$, $32S\le\Lambda$
directly. The reference estimate, cover, period, metric and recovery
requirements above still apply.

## Two finite estimates for the theta construction

**Selecting a translate.** Given a degree bound $d$ and an index
$e\le d$ with $[z^e]P=1$, the
[peak theorem](Lean/IPRADerivations/Analysis/Polynomials/Evaluation/Circle/GaussianCoefficientPeak.lean)
computes a unit Gaussian rational $z$ with $|P(z)|\ge 3/4$.
It maximizes the squared norm on the finite orbit used in the
coefficient bound. If every value were at most $3/4$, that bound
would give $1\le3/4$. Only one approximation at the chosen node is
needed for the [inverse estimate](Lean/IPRADerivations/Analysis/Polynomials/Evaluation/Circle/GaussianCoefficientPeakInverse.lean).

$$
\left|P(z)-z^e v\overline v\right|\le 1/4
\quad\Longrightarrow\quad |v|\ge 1/2,\qquad
v\,v^{-1}=1,\qquad |v^{-1}|\le 2.
$$

**Translating an average.** For any finite progression $f$ write
$A(s,M)=\sum_{a<M}f(s+a)$. Splitting the prefix of length $s+M$
in two ways gives $A(s,M)-A(0,M)=A(M,s)-A(0,s)$.
The [window estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/GaussianWindowShift.lean)
therefore bounds the change in the average by $sA/(MD)$ if
$|f(M+a)-f(a)|\le A/D$ for $a<s$ and $M,D\ge1$. The same estimate
works with $A=2H$ when the two endpoint values are bounded by $H/D$.
There is no requirement that $s\le M$.

For the [rational rotation](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/GaussianWindowDyadicOrbit.lean)
of depth $k$ and precision $t$, put $M=2^{k+1}$. The bound
$|z^{M+a}-z^a|\le M/2^t$ holds for every $a$. A Lipschitz estimate
with constant $H$ for the integrand at these pairs would give
$|A(s,M)-A(0,M)|/M\le sH/2^t$.

## A common translate from a finite sign table

The finite argument below avoids finding a basis of the support lattice.
The iPRA proofs cover the sign table, the selection, and the error
propagation. The identification of the table and of the remainder with
the adelic data is a proposed application.

### The finite theorem in iPRA

Let $B$ be an arbitrary $N$ by $N$ table of natural numbers and $g$
an arbitrary list of Gaussian rationals. For the binary digits $w_i$
of a word $0\le w<2^N$, put $s_{ij}=(-1)^{B_{ij}}$ and

$$
D(w)=1+\sum_{j<N}|g_j|^2s_{jj}\prod_{i<N}s_{ij}^{w_i}.
$$

The [column sum](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/SignAverages/GaussianBinaryColumns.lean)
over all words for a fixed $j$ is

$$
|g_j|^2 s_{jj} \prod_{i<N} (1+s_{ij}).
$$

If $s_{jj}=-1$, the factor at $i=j$ vanishes. Otherwise the product
is zero or $2^N$, and the contribution is nonnegative. The constant
one contributes exactly $2^N$. Hence the mean is at least one.
[Maximizing the real part](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/SignAverages/GaussianRealMaximum.lean)
gives a primitive recursive choice of a word $w_*$ with
$\operatorname{Re}D(w_*)\ge1$. The
[diagonal theorem](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/SignAverages/GaussianDiagonalPeak.lean)
also gives $D(w_*)D(w_*)^{-1}=1$ and $|D(w_*)^{-1}|\le1$.
When $N=0$ there is one word and the value is one.

The [general selection rule](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/SignAverages/GaussianBinaryPeak.lean)
allows $M$ rows and $N$ columns. The coefficients may be complex.
Each column with negative real coefficient needs a row with sign $-1$.
The same row can serve several columns. This reduces the search to
$2^M$ words when a short list of such rows is known.

### Precision needed at the selected word

Let $c_j=|g_j|^2s_{jj}$. For comparison coefficients $d_j$ assume
$|c_j-d_j|\le a_j E/Q$ with $Q\ge1$. The
[error bound](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/SignAverages/GaussianBinaryErrors.lean)
for the sum at any fixed word is $(\sum_j a_j)E/Q$. For instance,
replacing $g_j$ by $h_j$ with $|g_j| \le A$, $|h_j| \le C$ and
$|g_j-h_j|\le R/Q$ costs at most $R(A+C)/Q$ for that term.

Suppose a fast Cauchy name $f$ has an observation $f_k$ at $k\ge3$
within $T/Q$ of the sum with coefficients $d_j$ at $w_*$. Then

$$
4\big((\sum_j a_j)E+T\big)\le Q
$$

suffices for [a reciprocal name](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/SignAverages/GaussianDiagonalErrors.lean).
The comparison costs at most $1/4$, and returning to $f_3$ costs
at most $2^{-k}+2^{-3}\le1/4$. Thus $|f_3|\ge1/2$.
[The name construction](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/SignAverages/GaussianBinaryReciprocal.lean)
proves that the resulting reciprocal is fast and its product with $f$
is equivalent to the constant one. Here $f$ can represent the squared
theta magnitude itself. This uses a single observation after selection
and requires no lower bound at the other words.

### How the ordinary vacuum suggests the table

Write $y_\gamma=V.\mathrm{vecAtPoint}(\gamma)$, $u_x=\rho(x)\mathrm{vac}$.
In the ordinary proof, apply
[`rho_swap`](../../grh/Lean/grh/src/Lib/Weil/Construction/VacuumProjections.lean)
to $\rho(y_\gamma)\rho(x)$ in the second slot of the inner product.
Then [unitarity and the vacuum coefficient](../../grh/Lean/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean)
give

$$
|\theta(u_x)|^2
 = \sum_\gamma\langle u_x,\rho(y_\gamma)u_x\rangle
 = \sum_\gamma \beta(y_\gamma,x)^2\,\mathrm{vacuumFn}(y_\gamma).
$$

Retain the origin exactly once, with weight one. List the other
retained points as $y_j$. On the support of the vacuum write
$Y_j=\mathrm{finCoord}(y_j)$ and $Z_j=\mathrm{realCoord}(y_j)$.
Thus $Y_j$ is integral. With $c_0=\mathrm{traceOneAdele}$ and
$\psi_0=\mathrm{selfDualAddChar}$, take

$$
x_i=\mathrm{finVec}((\overline{c_0}/2)Y_i),\qquad
s_{ij}=\beta(y_j,x_i)^2
      =\psi_0\big((c_0/2)Y_i^*Y_j\big).
$$

These formulas use the splitting in
[adelicSum](../../grh/Lean/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean)
and the definitions of
[finHeisenberg and semichar](../../grh/Lean/grh/src/Lib/Weil/Construction/FiniteMultiplier.lean).
The square of $s_{ij}$ is one since $c_0Y_i^*Y_j$ is integral and
$\psi_0$ is trivial there. On the diagonal $s_{jj}$ equals the finite
vacuum factor. The [real factor](../../grh/Lean/grh/src/Lib/Weil/Fock/Basic.lean)
is $\exp(-\|Z_j\|^2/2)$, so $g_j$ should approximate
$\exp(-\|Z_j\|^2/4)$. At $x=\sum_i w_i x_i$ the bicharacter gives
the product of signs in $D(w)$.

The finite-only choice leaves real coordinates unchanged but may
shift the finite support of mixed sums. There is a second choice if
preserving that support is preferable. Take the infinite component
of $V.\mathrm{vecAtPoint}((\overline{c_0}/2)\gamma_i)$ with zero finite
component. Its squared character is the inverse of $s_{ij}$ by
isotropy of rational points, hence the same sign. Controlling these
real shifts would then be necessary.

For any two data $p,q$, let $K(p,u)=\theta(p)\overline{\theta(u)}$.
After proving $K(u,u)\ne0$ one can recover the product

$$
\theta(p)\overline{\theta(q)}
=\frac{K(p,u)\overline{K(q,u)}}{K(u,u)}.
$$

This permits one common translate throughout a comparison of products,
without taking a square root or choosing a phase for $\theta(u)$.

## A fast name for the shell sum

The iPRA derivation
[`series_regular_closed`](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianShellExpansion.lean)
constructs a program for a series of weighted squared Gaussian samples.
Fix five primitive recursive terms. One gives the length of each shell.
The other four give a natural cap $A$, a Gaussian rational weight $w$
and two naturals $a,b$ for each entry. The parameters $N,d,c$ and the
table data are internal. Require $c,b\ge1$ and $|w|\le A$.

Set $R=c(2(N+d)+1)$. Only shells $r\ge R$ need the following estimates.

* The number of entries is at most $(2r+1)^N$.
* Each cap is at most $(2r+1)^d$.
* Each entry satisfies $r^2b\le ca$ or has weight zero. Thus a box may
  include points outside its shell if they have weight zero.

For $z$ the [reciprocal sampler](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianRationalDyadicDecay.lean)
for $\exp(-a/b)$, the program uses $w\overline z z$. Every sample of
$z$ has modulus at most one and at most $2^{-j}$ whenever $jb\le a$.
For a nonzero weight take $j=(2(N+d)+1)r$. One factor supplies all
the decay. The [box estimate](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianShellBudget.lean)
$(2r+1)^{N+d}2^r\le 2^j$ leaves at most $2^{-r}$ for the whole shell.

At precision $p$ the [series program](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianShellSeries.lean)
keeps $R+p+2$ shells. In comparing with any later observation, the
changed samples of the retained shells cost at most $2^{-p-1}$,
and the added shells cost at most $2^{-p-1}$. The latter estimate
uses a [finite geometric sum](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianDyadicTail.lean)
for the actual difference of the cutoffs.

### A reciprocal from observation three

The closed iPRA theorem
[`GaussianSignedShell.inverse_closed`](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianSignedShellInverse.lean)
combines the shell sum with the finite sign selection. The input now
consists of the lengths, the rational times and an arbitrary sign table
$B$. Supply $c\ge1$ and a threshold $R\ge c(2N+1)$ with $R$ as the first
component of the data. Require positive denominators everywhere. For $r\ge R$ require at most
$(2r+1)^N$ entries and $r^2b\le ca$ for each entry. In this version
the weights are signs of modulus one. Omit points off the support and
list the origin separately.

Write $m_r$ for the length of shell $r$, $L_r=\sum_{s<r}m_s$,
$K=R+5$ and $M=L_K$. At precision three the program uses the first
$K$ shells. Its [flat table](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianShellAmplitude.lean)
reads the amplitude of term $j$ of shell $r$ at exactly the same
precision and returns it at index $i=L_r+j$. The
[decoder](Lean/IPRADerivations/Foundations/VariableBlocks.lean)
finds the first block with $i<L_{r+1}$ and subtracts $L_r$. Empty
blocks do not affect the computation.

Select the word $w_*$ from those $M$ amplitudes and the first $M$
rows and columns of $B$. The [weight program](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianSignedShellTerms.lean)
uses $s_{ii}\prod_{\ell<M}s_{\ell i}^{(w_*)_\ell}$ at every radius
and precision, with the same $w_*$. The
[address](Lean/IPRADerivations/Foundations/VariableBlockTags.lean)
is $i=L_r+j$ for $r<K$ and $i=M+\operatorname{pair}(r,j)$ otherwise.
This keeps the finite table unchanged. Later addresses decode directly,
even when the support test allows arbitrarily long runs of empty shells.
The [sum identity](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/GaussianVariableBlocks.lean)
flattens these variable-length blocks in their original order.
Adding one for the origin at the original clock yields
[`exact_anchor`](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianSignedShellObservation.lean),
the equality of observation three with $D(w_*)$. Its real part is at
least one. The conclusion gives fast names for the series and its
reciprocal and proves that their product is equivalent to one.

### Varying observations of real times

The second closed derivation
[`GaussianNamedTimeShell.inverse_closed`](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianNamedTimeInverse.lean)
allows a time to be a fast name. A single primitive recursive program
$f$ reads an address $t$ supplied by the entry and returns a rational
observation at the requested precision. Give natural bounds $J\le U$
at each entry. Every observation must lie on the nonnegative real
axis, be at least $J$ and have modulus at most $2U$. Every shell
$r\ge R$ must have at most $(2r+1)^N$ terms with $J\ge(2N+1)r$.

For a requested exponential sample, the program reads the time at
the precision prescribed by the exponential evaluator. Its Taylor
degree is at least $U$. Comparing with the degree-$J$ sum at $J$
gives a [lower bound of $2^J$](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianNamedTimeLower.lean).
The [reciprocal sampler](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianNamedTimeDecay.lean)
therefore has modulus at most $2^{-J}$ at every precision. The theorem
`GaussianNamedTime.value` identifies it with the exponential of the
negated time. Only $U$ and $t$ enter the sampler. The lower bound $J$
is used in the proof.

The finite sign selection works for either sampler because it reads
the same amplitudes as the tested observation. Later calls may use
different rational times. The regularity proof compares those calls
with the word fixed.

### Bounds computed from the real time

The closed derivation
[`GaussianOrderedTimeShell.inverse_closed`](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianOrderedTimeInverse.lean)
dispenses with both bound tables. Store the threshold and rank in
$x=(R,(N,\ldots))$. Give the shell lengths, sign table and addresses
for a fast time name with nonnegative real observations. Only for
$r\ge R$ require the count bound above and the following inequality
on the **real value** of each time.

$$
T_{r,j}\ge (2N+1)r+1.
$$

The [program](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianOrderedTimeBudget.lean)
takes $J=0$ below the threshold and $J=(2N+1)r$ thereafter.
[Comparison with a constant](Lean/IPRADerivations/Analysis/Names/Order/GaussianNaturalSampleLower.lean)
eliminates the error attached to the constant, leaving at most
$2^{-p}$ at observation $p$. The extra unit in the inequality covers
even the first observation. Below the threshold the sign of the
sample suffices. The [radius](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianNamedTimeRadius.lean)
adds $J$ to the bound computed from the observation at precision zero.

### A rational test for the vacuum energy

The closed derivation
[`GaussianEnergyShell.inverse_closed`](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianEnergyInverse.lean)
now constructs the time $T=\|Z\|^2/4$ from a vector of fast complex
names. The dimension may vary across entries. Each coordinate must
be regular. The [energy program](Lean/IPRADerivations/Analysis/Names/FiniteOperations/Sums/Families/GaussianNamedEnergy.lean)
sums the squared moduli, and the [scaling theorem](Lean/IPRADerivations/Analysis/Names/FiniteOperations/Sums/Families/GaussianScaledEnergy.lean)
identifies division by four with ordinary multiplication by $1/4$.
Every observation is nonnegative.

Choose a natural $B\ge1$ and take $R\ge16B^2(2N+3)$. For each shell
$r\ge R$ keep the count bound $(2r+1)^N$. For **each entry** prove
that there exists a precision $k$ at which its coordinates fail the
following simultaneous test.

$$
\forall i<m,\qquad |Z_i(k)|\le r/B .
$$

Here $Z_i(k)$ is a rational observation and $k$ is common to the
coordinates of that entry. The sign selection and reciprocal programs
do not need $B$, the witness precision or a choice of coordinate.

To see why the test works, suppose that every coordinate at its own
squaring precision had modulus at most $r/(2B)$. Moving to precision
$k$ costs at most two per coordinate, and $r\ge4B$ puts all coordinates
inside the box. The [box argument](Lean/IPRADerivations/Analysis/Names/FiniteOperations/Sums/Families/GaussianEnergyBox.lean)
turns this contradiction into a rational lower bound on the sum,
using decidability only for the comparison of rational numbers.
The [threshold inequality](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianEnergyBudget.lean)
gives

$$
r^2\ge (2B)^2\cdot 4\big((2N+1)r+2\big).
$$

Thus even the time observation at precision zero is at least
$(2N+1)r+2$. Its [unit error allowance](Lean/IPRADerivations/Analysis/Names/Order/GaussianInitialObservationOrder.lean)
leaves the required real lower bound $(2N+1)r+1$.

### A sufficient test using just one polynomial

For a vector of regular coordinate names $Z$, the
[phase measurement theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/GaussianCyclotomicBox.lean)
gives a way to fail the test at precision zero. Write $m=\varphi(P)$.
Choose one polynomial $C$ with $m$ coefficients. At each primitive phase
sample $z_j$ use a linear form in $Z$ whose weights have sum of radii
at most $H$. Suppose an observation of that form is within two of
$C(z_j)$. The phase table must be late enough for separation. The
forms can use different clocks.

Let $L(P)$ be the [recovery factor](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/GaussianCyclotomicRecovery.lean),
the dimension $m$ times the certified entry bound of the inverse
Vandermonde matrix. Suppose a coefficient has modulus at least $r/A$
with $A\ge 1$. Choose $b>L(P)(H+1)A$ and take $r\ge 4b$.
Then the box test fails with **$B=2b$**.

Indeed, if every $|Z_i(0)|\le r/(2b)$, every observation of every
coordinate is bounded by $r/b$. The
[weighted estimate](Lean/IPRADerivations/Analysis/Names/FiniteOperations/Sums/Families/GaussianNamedLinearForm.lean)
bounds every $|C(z_j)|$ by $(H+1)r/b$, including the two units of
error. Applying the [left inverse](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianLinearRecovery.lean)
bounds the chosen coefficient by $L(P)(H+1)r/b<r/A$.

For a coefficient $a+Wc$ with signed integers $a,c$ and
$\max(|a|,|c|)=r$, the [quadratic estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/OrderBounds/GaussianQuadraticSeparation.lean)
allows $A=2(1+M)$ when $|W|\le M$ and $|W^2+d|\le 1/2$ for some
positive integer $d$. Multiplication by $a-Wc$ gives $a^2+dc^2$
up to an error of at most $r^2/2$. The theorem
`GaussianCyclotomicBox.signed_outside` combines these steps for rational
observations. It suffices to find one extremal coefficient for each
entry, so only the corresponding polynomial needs measurements.

### Using the quadratic Gauss sum in the shell test

For $d$ prime with $d\equiv7\pmod 8$, take $W$ to be the
[quadratic Gauss name](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumQuadraticGaussName.lean).
Each observation is a finite Gauss sum. The [signed coefficient
program](Lean/IPRADerivations/Analysis/Polynomials/Coefficients/NamedCoefficients/GaussianNamedQuadraticPolynomial.lean)
uses the same sample of $W$ for all powers. Bounding $|c_i|$ by $r$ for
every index suffices to prove regularity of the polynomial value names.

The [simultaneous observation theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/GaussianNamedCyclotomicMeasure.lean)
evaluates the same sampled polynomial at all primitive phases. The
coefficient precision depends on the polynomial and the common disk
bound, independently of the phase. Each identity of names with a
weighted sum therefore supplies the required comparison within two.

The [shell theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumQuadraticGaussBox.lean)
`vector_of_measurements` chooses a query late enough for both phase
separation and $|W^2+d|\le1/2$. It takes $M$ from the finite Gauss
bound and uses $b=1+L(P)(H+1)\,2(1+M)$. Below the cutoff only regularity
of the coordinates is needed. From the cutoff onward it suffices to
give one polynomial, a pair attaining $r$ in that polynomial, and
identities at its primitive phases with regular linear forms of total
weight radius at most $H$.

For a fixed inverse action we can compute $H$ by summing the radii
of all rows over all slots and phases. The theorem
`measurements_of_identities` proves that this one choice works for
every selected slot and every shell. It requires the regularity of
the rows and their identities with the corresponding evaluations.

### Measuring a coordinate after a rectangular matrix action

Write $X$ for the vector of input names, $G$ for a $K\times N$
matrix of names and $Z=GX$. The
[matrix program](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedMatrixAction.lean)
computes the $K$ output names and proves their regularity. Its inputs
are independent of the measuring rows.

To recover $X_k$, supply one regular row $h$ of length $K$ and prove
$\sum_{i<K} h_i G_{ij}=\delta_{kj}$ as an identity of names at each
$j<N$. The [recovery theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedRowRecovery.lean)
proves $X_k=hZ$ in iPRA. It uses the same rectangular table of
$(h_iG_{ij})X_j$ in both orders and the [coordinate projection](Lean/IPRADerivations/Analysis/Names/FiniteOperations/Sums/Families/GaussianNamedCoordinateProjection.lean)
on $X$. No hypothesis on the size of $X$ enters this identity.

The [measurement theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/GaussianCyclotomicMatrixMeasurement.lean)
applies this result at every primitive phase of the selected
polynomial. Its inputs separate the evaluation identities for $X$
from the inverse row identities for $G$. The
[shell specialization](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumQuadraticGaussMatrix.lean)
combines these with the Gauss name and a signed pair attaining the
shell radius. The resulting bound depends on the fixed measuring
family and dimensions, the phase order and the quadratic prime.

### From supported words to the signed Gaussian series

Set $m=\varphi(P)$ and $H=Lm$, where $L$ is the number of polynomial
slots. For $r>0$ the [shell enumeration](Lean/IPRADerivations/Combinatorics/SignedBoxShell.lean)
reads $2H$ digits in base $2r+1$. Each digit $a$ represents $a-r$.
A word must pass a support test and have a digit at distance $r$ from
the offset. Each retained word occurs at its rank. Conversely, each
index below the count selects such a word, and its rank is that index.
The count is at most $(2r+1)^{2H}$. There are no terms at radius zero
because the signed sum already includes the origin separately.

The [grid readout](Lean/IPRADerivations/Combinatorics/SignedBoxGrid.lean)
locates the extremal digit at a slot $j<L$ and a power $i<m$.
The two blocks give the coefficients of $A_j+B_jW$, with $W$ the
quadratic Gauss name. The [evaluation vector](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/GaussianCyclotomicVector.lean)
lists the primitive evaluations of each slot in order. These supply
the sample identities for the selected slot, including when the
leading coefficient vanishes.

The closed iPRA theorem
[`reciprocal_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumQuadraticGaussSeries.lean)
combines this enumeration with the matrix estimate. Given $P\ge1$,
a prime $d\equiv7\bmod8$, a regular matrix and a regular left inverse,
it proves the signed series invertible for arbitrary support and sign
programs. Its cutoff is computed from the inverse rows, dimensions,
$P$ and $d$.

### Computing the two-sided action one phase at a time

For the space of homomorphisms the ordinary Lean identity
[`Space.vecAtPoint_hom`](../../grh/Lean/grh/src/Lib/Weil/DualPair/WeilAction.lean)
uses $T^{-1}XS$. The [real coordinates](../../grh/Lean/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean)
and [value of the imaginary generator](../../grh/Lean/grh/src/New/Derivatives/Field/WeilData.lean)
give the common real multiplier $\sqrt{2\pi/\sqrt d}$. For numerator
matrices $X_j$ with a common denominator $D$, the target at phase $j$ is

$$
Z_j = c\,T_j^{-1} X_j S_j,\qquad c=\sqrt{2\pi/\sqrt d}/D.
$$

Use $R$ rows and $C$ columns, so $L=RC$. The
[flat index](Lean/IPRADerivations/Combinatorics/AxisIndex.lean)
of entry $(a,b)$ at phase $j$ is $(aC+b)m+j$. The
[three operations](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedTwoSidedAction.lean)
apply $c$ on singleton lines, $T_j^{-1}$ along columns and $S_j^{\mathsf{T}}$
along rows. The [lookup equalities](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedTwoSidedEntries.lean)
verify the phase and the input addresses for all three shapes.

[Coordinate projections](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/GaussianCyclotomicProjection.lean)
first give the escape estimate for the input array. At each step, a
[small output box](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedAxisBox.lean)
would bound every input line via its phase inverse. The sum of the inverse
row budgets over the phases provides a common bound. This gives the
closed iPRA theorem [`reciprocal_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTwoSidedSeries.lean)
from three families of matrix identities. Its specialization
`scaled_reciprocal` uses a single complex name with a certified lower
bound for the scalar. The [scalar matrix proof](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedScalarMatrix.lean)
constructs the reciprocal and supplies every singleton inverse row.

### The scale and the two inverse pairs

For arbitrary positive integers $N,D,d$, the
[scale program](Lean/IPRADerivations/Analysis/Gamma/HalfInteger/SquareRoots/GaussianNamedPiScale.lean)
computes
$$
c = ((N/D)N^{-1/2})\,(\sqrt{\pi}\,d^{-1/4}).
$$

Every sample is real and nonnegative. The closed derivation
`certified_closed` gives a regular name with an explicit lower bound
and identifies its square with $(N/D^2)(\pi\,d^{-1/2})$. Here $\pi$
comes from the independent arctangent quadrature. The
[fourth root](Lean/IPRADerivations/Analysis/Gamma/FunctionalEquations/Multiplication/Normalization/GaussianNamedQuarterPower.lean)
uses the product of $\exp(\log(1/d)/8)$ with its complex conjugate.
The [product rule](Lean/IPRADerivations/Analysis/Names/FiniteOperations/Products/Identities/GaussianNamedProductRoot.lean)
combines the square identities and the lower bounds.

Set $N=2$. Both matrix pairs can now use the same convention.
Supply $T_j^{-1}$ and $S_j^{-1}$ with recovery matrices $T_j$ and
$S_j$. The [transpose lemma](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedAxisDual.lean)
turns $S_jS_j^{-1}=I$ into $(S_j^{-1})^{\mathsf{T}} S_j^{\mathsf{T}}=I$
at each phase. The closed iPRA theorem
[`reciprocal_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumPiScaleSeries.lean)
therefore takes a positive denominator and the two phasewise inverse
pairs. Neither the scalar nor its inverse is a premise.

### The reciprocal at the original points

For the ordinary conductor $P=2^{u+1}3^{v+1}\cdot5\cdot7\cdot11$,
take $d=9239$ and $D=2P$. The closed iPRA theorem
[`TerminalVacuumOrdinary.reciprocal_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumOrdinary.lean)
quantifies over the number $L$ of entries, $u,v$ and an auxiliary
parameter. It proves invertibility of the series for any support test
and pairing given as primitive recursive terms. The
[unmoved series](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumUnmovedSeries.lean)
uses $L\varphi(P)$ coordinates, with the same multiplier
$\sqrt{2\pi/\sqrt d}/(2P)$ throughout. The
[coordinate formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedVectorScale.lean)
and [escape estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianNamedScaleEscape.lean)
remove both matrix hypotheses in this case.

The pairing takes two points, each encoded by its radius and full word.
The [decoder](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianSignedBoxPoints.lean)
recovers exactly those data at each occupied address and proves that
every row in the finite table represents a supported point.
The [weight formula](Lean/IPRADerivations/Analysis/Exponential/Estimates/Shells/GaussianSignedBoxPairing.lean)
evaluates the diagonal sign and the character selected by this finite
table on the actual word at every radius.

### Identifying the support and signs

The following calculation explains the arithmetic programs used
below. The iPRA derivations cover the integer tests, the binary
pairing and the reciprocal. The connection to the adelic support
and finite character is a separate open step.

In [ProductsSpan](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ProductsSpan.lean)
take the signed carrier $S$ and the padded space $T$. The latter is a
sum of [spaceW](../../grh/Lean/grh/src/New/UpperBound/Objects/Rows.lean)
and two definite blocks, one negated. The [signed, negated and summed
spaces](../../grh/Lean/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean)
and [standard spaces](../../grh/Lean/grh/src/Lib/Adelic/Unitary/Defs.lean)
have diagonal forms with signs and point matrices equal to the identity
at infinity. At finite places the diagonal entries are units, each
with norm $1$ or $-1$. Thus the original Hom coordinates of $\gamma$
are unchanged at infinity and multiplied by such units at finite places.
The [moved lattice](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean)
for $S.\mathrm{move}(g)$ and $T.\mathrm{move}(h)$ still uses
$h_\infty^{-1}\gamma g_\infty$ and needs a separate finite support analysis.

Write $P=q_1$, $W=\sqrt{-d}$, $\beta=(1+W)/2$, $t=(d+1)/4$,
$F=\mathbb Q(\zeta_P)$, $E=F(W)$, $O=\mathbb Z[\zeta_P]$ and
$\delta=\Phi_P'(\zeta_P)$. By [cyclotomic irreducibility](../../grh/Lean/grh/src/New/Reduction/Data/FieldsAndPlaces.lean)
and the [integral generators](../../grh/Lean/grh/src/New/Derivatives/Field/PrimeDecomposition.lean),
$\mathcal O_E=O\oplus O\beta$, with $\beta^2=\beta-t$ and $\delta\mid P$.

For each entry $\gamma$ the [vacuum support](../../grh/Lean/grh/src/Lib/Weil/Construction/WeilData.lean)
requires $\alpha^{-1}\gamma$ integral at all finite places. The
[field data](../../grh/Lean/grh/src/New/Derivatives/Field/WeilData.lean)
give $P\alpha$ integral. Set $k=u+v+3$ using the conductor parameters.
The iPRA theorem `conductor_dvd` gives $P\mid t^k$ for $t=2310$.
At primes dividing $\beta$,
$\alpha^{-1}=\delta$ and $\bar\beta=1-\beta$ is a unit, so $P\mid\beta^k$
locally. Elsewhere $\alpha^{-1}=1$ and $\beta$ is a unit. Hence the
condition is equivalent to integrality of both $\delta\gamma$ and
$\beta^k\gamma$. In particular write $P\gamma=a+b\beta$ with $a,b\in O$.
In the signed box take $D=2P$, $A=2a+b$, $B=b$ and recover $a$ from
$(A-B)/2$ after checking coefficient parity.

The [quadratic lift](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticRootLift.lean)
starts at $r_0=0$ and iterates $r_{j+1}=t+r_j^2$. Consecutive iterates
agree modulo $t^{j+1}$. For $r=r_k$ the theorem `root_at` gives
$r^2-r+t\equiv r^k\equiv0\bmod P$. In $\mathcal O_E/P$ we have
$\beta(\beta-1+r)=r(\beta-1+r)$, so $\beta^k$ kills $\beta-1+r$.
Conversely evaluation at $\beta=1-r$ sends $\beta^k$ to a unit since
$r$ is nilpotent. The two tests therefore reduce to

$$
\delta b\equiv0,\qquad a+(1-r)b\equiv0\pmod{PO}.
$$

Equivalently $\gamma=u+(r-\bar\beta)v/\delta$ uniquely, with
$u=(a+(1-r)b)/P$ and $v=\delta b/P$ in $O$.

For the [finite character](../../grh/Lean/grh/src/Lib/Weil/Construction/FiniteMultiplier.lean)
in $s_{ij}$ the factors $\alpha\bar\alpha$ cancel against the two finite
coordinates. The trace-one element is $\beta$ and $j_{\rm Weil}=-1/W$.
For supported entries $\gamma_i,\gamma_j$ the quantity
$\beta j_{\rm Weil}\bar\gamma_i\gamma_j$ lies in the codifferent by
self-duality, so its absolute trace is an integer. The
[finite character on field elements](../../grh/Lean/grh/src/Lib/Adelic/Adeles/AdditiveCharacter.lean)
at half this quantity is the sign of its trace parity. Each diagonal
unit contributes a norm $\pm1$, which preserves that parity.

Now $\operatorname{Tr}_{E/F}(\beta j_{\rm Weil}(u+v\beta))=-(u+v)$.
Applying this to the product and adding over all entries gives
$s_{ij}=(-1)^{B_{ij}}$, where

$$
B_{ij}\equiv
\sum_{\rm entries}
\frac{\operatorname{Tr}_{F/\mathbb Q}
 (\bar a_i(a_j+b_j)+t\bar b_i b_j)}{P^2}\pmod 2 .
$$

The bars inside this trace send $\zeta_P$ to $\zeta_P^{-1}$.
Each quotient is exact. The parity is taken after division.

### A test on the box coefficients

One can avoid computing the derivative $\delta$ in the two programs.
On the power basis of $O$, take the symmetric trace matrix
$R_{ij}=\operatorname{Tr}_{F/\mathbb Q}(\zeta_P^{j-i})$ for
$0\le i,j<\varphi(P)$. Its entries are
[Ramanujan sums](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/Trace.lean).
The trace dual of $O$ is $\delta^{-1}O$, so $\delta b\equiv0$
modulo $PO$ precisely when $Rb\equiv0$ modulo $P$. With
$\lambda=2r-1$ the two support tests on the original signed
coefficient columns become

$$
A\equiv\lambda B\pmod{2P},\qquad RB\equiv0\pmod P.
$$

The first congruence includes the parity check. Write
$\langle X,Y\rangle=X^{\mathsf T}R Y$ and compute

$$
N_{ij}=\langle A_i,A_j\rangle+\langle A_i,B_j\rangle
-\langle B_i,A_j\rangle+d\langle B_i,B_j\rangle.
$$

This is four times the trace numerator for one entry. Substituting
$A_i=\lambda B_i+2P U_i$ and likewise for $j$ gives the coefficient
$\lambda^2+d=4(r^2-r+t)$ on $\langle B_i,B_j\rangle$.
It is a multiple of $4P$, and the pairing supplies another factor $P$.
Each mixed coefficient is $2P(\lambda\pm1)$, again a multiple of
$4P$, and the pairing with either $B$ supplies $P$. The last term
has coefficient $4P^2$. Thus the bit for the whole matrix can be
computed by summing $N_{ij}$ over the entries, taking the nonnegative
remainder modulo $8P^2$ and dividing by $4P^2$. The implementation uses the
smaller binary calculation below.

### Computing the same bit with two binary vectors

For the ordinary conductor the sign calculation can use modulus $4P$
throughout the final digit extraction. Since $t$ is even, so is $r$,
and $2P\mid t^{k+1}$. The congruence for consecutive iterates therefore
gives $2P\mid r^2-r+t$. For each supported column put

$$
U=\frac{A-\lambda B}{2P},\qquad
Z=\frac{R(A-B)}{2P}=\frac{Ra}{P}.
$$

Both are integral by the two support tests. In the numerator
$\langle a_i,a_j+b_j\rangle+t\langle B_i,B_j\rangle$, substitute
$a_j+b_j=P U_j+r B_j$ and $a_i=P U_i+(r-1)B_i$. The result is

$$
P^2 Z_i^{\mathsf T} U_j
+Pr\langle U_i,B_j\rangle
+(r^2-r+t)\langle B_i,B_j\rangle .
$$

The last two terms are multiples of $2P^2$ because $P\mid R B_j$.
Consequently each entry contributes just $Z_i^{\mathsf T} U_j\bmod 2$.
In particular, for the character selected by the finite sign table one
can add the selected $Z_i$ vectors modulo two once and reuse the result
for every column $j$.

The iPRA lemma
[`SignedEuclidean.exact_digit`](Lean/IPRADerivations/DiophantineNumberTheory/SignedRemainders.lean)
justifies computing each binary coordinate by reducing the signed
numerator modulo $4P$ and dividing by $2P$, given exact divisibility.

### How the arithmetic proof is checked

The [signed slot decoder](Lean/IPRADerivations/Combinatorics/SignedBoxColumns.lean)
reads each coefficient from the same two blocks as the Gaussian
sampler. The [support program](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxSupport.lean)
applies both tests to each slot. For a signed vector, the
[divisibility test](Lean/IPRADerivations/Foundations/SignedRowDivisibility.lean)
checks that the sum of the nonnegative remainders is zero.
The [column proof](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTraceSupport.lean)
then recovers $A=2a+B$. It constructs $U$ by Euclidean division,
sets $a=(r-1)B+PU$ and uses $V=RB/P$ to
[compute the dual vector](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTraceDual.lean)
as $Z=(r-1)V+RU$.

The [trace matrix](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceKernel.lean)
is symmetric. The [expansion](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTracePairing.lean)
moves this matrix across a signed dot product and uses the exact
divisions just obtained. For any positive $m\mid t$ and $P\mid t^k$,
the [extra congruence](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticRootPrecision.lean)
gives $m\mid r$ and $Pm\mid r^2-r+t$. The
[quotient theorem](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTraceDigit.lean)
therefore factors out $P^2$ before reducing modulo $m$. It gives
the same digit as reducing the
[dot product of the natural digits](Lean/IPRADerivations/Foundations/SignedDotRemainder.lean)
of $Z_i$ and $U_j$.

With $m=2$ the theorem
[`TraceBox.trace_at`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPairing.lean)
identifies each summand of the exponent on two accepted words with
the corresponding trace digit. The program adds the digits and reduces
modulo two. It evaluates each pair separately. Precomputing a sum of
selected $Z_i$ vectors would be a further optimization.

The closed theorem
[`TerminalVacuumTracePrograms.inverse_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTracePrograms.lean)
quantifies only over $L,u,v$. It uses the explicit support and
exponent programs above, with $k=u+v+3$.

### Exact enumeration and evaluation of the sign table

Take two $L$ by $N$ blocks $A,B$ with $N=\varphi(P)$. Read them
in row-major order as a vector of $2LN$ integers. A pair of
naturals $(u,v)$ represents $u-v$, so the same vector has many
possible inputs. The
[admissibility condition](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxArrays.lean)
applies the two congruences to the original rows. It agrees with
the test on every word representing that vector.

The [radius](Lean/IPRADerivations/Foundations/SignedRadius.lean) $s$
is the largest absolute entry. For a nonzero vector, pack each pair
as the [digit](Lean/IPRADerivations/Combinatorics/SignedBoxPacking.lean)
$u+s-v$ in base $2s+1$. An index attaining the maximum gives a
[boundary witness](Lean/IPRADerivations/Combinatorics/SignedBoxBoundary.lean)
in one of the two blocks. Thus a nonzero admissible vector occurs at
the rank of its packed word. Conversely a boundary witness forces
the radius of every other representation to be at least as large.
Applying this in both directions gives the same radius, and then the
digits, word and rank are
[unique](Lean/IPRADerivations/Combinatorics/SignedBoxUnique.lean).
The origin is counted separately. An empty vector has radius zero.

The iPRA theorem
[`enumeration_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTraceAddresses.lean)
gives this correspondence at the ordinary conductor. The theorem
`decode` in the same file constructs a nonzero admissible array
from every selected address. Its canonical address is the one we
started with.

For a presentation $A=2a+b$, $B=b$, the identities
$a=(r-1)b+PU$ and $Rb=PV$ are
[sufficient for admission](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTraceSufficiency.lean).
The [recovery theorem](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTraceRecovery.lean)
identifies the computed integral pair with the given $a,b$.
Consequently the [character on the input arrays](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxCharacter.lean)
agrees with the pairing on the two words. The closed iPRA theorem
[`character_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTraceCharacter.lean)
evaluates the exponent at the actual table addresses used by the
ordinary series. Its hypotheses are admissibility, nonzero radius and
the two integral presentations, one for each array.

### Which lattice the series enumerates

The lattice test in iPRA can now be stated without the lifted root
$r$ or the radix encoding. In each slot it requires

$$
\beta^k(a+b\beta)\equiv 0\pmod P,\qquad
h^{\mathsf T}Ra\equiv h^{\mathsf T}Rb\equiv0\pmod P
\quad\text{for every } h\in\mathbb Z^N .
$$

The first congruence means that **both** coefficients vanish
modulo $P$ in the quadratic algebra with $\beta^2=\beta-t$.
The theorem [`kernel_closed`](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticGeneratorAnnihilation.lean)
proves that this is equivalent to $a+(1-r)b\equiv0\pmod P$.
Indeed, multiplication by $\beta$ sends $(a,b)$ to $(-tb,a+b)$.
It multiplies the value at $1-r$ by $1-r$, a unit modulo $P$
since $r$ is nilpotent. When the value vanishes modulo $P$,
each step multiplies the second coefficient by $r$ modulo $P$,
and $r^k$ vanishes.

[Unit vectors](Lean/IPRADerivations/Foundations/SignedDotProbes.lean)
recover each coordinate from the universal tests. Conversely,
coordinate divisibility suffices for every integral probe. Since
$a\equiv(r-1)b\pmod P$, the condition on $Rb$ implies the one on
$Ra$. This proves the [equivalence for all slots](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxDualSupport.lean)
with the two tests on $A=2a+b$ and $B=b$, including for even $P$.

At the ordinary conductor,
[`address_law_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTraceLattice.lean)
places each such nonzero array at its canonical address and proves
that every occurrence has this address. In the other direction,
[`point_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTracePoints.lean)
constructs $a,b$ from the selected word and proves the lattice
conditions. In the same file `table_on_points_closed` evaluates
the exponent on the two decoded points. Its only hypotheses are
that each rank is below the size of its shell.

### Reading the trace numerators from a single multiplication matrix

Let $F$ be monic of degree $m>0$. Write $\lambda(H)$ for the
coefficient of $X^{m-1}$ in the remainder of $H$ modulo $F$.
The iPRA theorem
[`trace_derivative_closed`](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/GaussianMonicTraceDerivative.lean)
computes the trace of multiplication by $XG$ in the power basis.

$$
\operatorname{Tr}(XG)=\lambda(GXF').
$$

The proof takes differences of successive diagonal entries and
sums them with linearly decreasing weights. This works directly on
the companion matrix, without choosing roots of $F$.

Now take $F=\Phi_P$, $m=\varphi(P)$ and $\delta=X\Phi'_P$.
This generator differs from the field derivative above by the unit
$X$, so both generate the same ideal.
The [integral cofactor identity](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicDifferent.lean)
gives $\delta C=P$ modulo $\Phi_P$. For $H=X^{P-m}G\delta$ the
closed theorem
[`moment_in_row_closed`](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTraceRow.lean)
identifies the original trace numerator at index $m-1-i$ with
$\lambda(X^iH)$ for every $0\le i<m$. Thus the reversed list of
numerators is the highest-degree row of multiplication by $H$.

### From the trace matrix to the cyclotomic different

The row test works over every positive modulus $D$, including composite
ones. For an integral monic $F$ write $f_b=[X^{m-1-b}]F$ and
$A_{b,j}=[X^{m-1-b}](X^jH\bmod F)$. The
[companion recurrence](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicActionDiagonal.lean)
gives

$$
A_{b+1,j}=A_{b,j+1}+f_b A_{0,j}.
$$

If the leading row vanishes modulo $D$, follow the diagonal
$(b,k-b)$ from $b=0$ to $b=k$. Every step adds a multiple of a
leading entry. Thus $A_{k,0}$ vanishes for every $k<m$.
Conversely, each column is obtained from the first by an integral
power of the companion matrix. The closed iPRA theorem
[`leading_criterion_closed`](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicLeadingResidues.lean)
proves both implications using just one bounded induction for the
recovery of each coefficient.

For $F=\Phi_P$, multiplying $H$ by $X^m$ gives $G\delta$ in the
quotient because $X^P=1$. Both [shifts preserve divisibility](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicShiftResidues.lean).
The [signed matrix action](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceKernelNumerator.lean)
computes the same numerators by periodicity and symmetry of the
Ramanujan sums. For $G=\sum_{i<m} b_i X^i$, the result is
[`trace_criterion_closed`](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTraceDifferent.lean),

$$
Rb\equiv0\pmod D\quad\Longleftrightarrow\quad
\delta G\in D\,\mathbb Z[X]/(\Phi_P).
$$

In particular, with $D=P$ the [slot tests](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxDifferent.lean)
are exactly $\beta^k(a+b\beta)=0$ and $\delta a=\delta b=0$
modulo $P$. At the [ordinary series addresses](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTraceDifferent.lean),
`different_address_closed` gives the unique address for each
nonzero array with those properties in the integral layout.
The converse `different_point_closed` proves them for the pair
decoded at every occupied address.

### The two roots and the signed trace quotient

Suppose $P\mid t^k$, and let $r$ be the lifted root. The
[split support theorem](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTraceSplit.lean)
holds for an arbitrary integer matrix. A column pair lies in the
lattice exactly when $a+rb$ lies in the dual and $a+(1-r)b$ vanishes
modulo $P$. In the reverse direction, subtract the images under the
matrix to get $(1-2r)Rb=0$ modulo $P$. Since $(2r)^k=0$ modulo $P$,
the finite geometric sum cancels $1-2r$. This also works at even $P$.

For the [Ramanujan matrix](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxBranches.lean)
the result for each slot is

$$
\delta(a+rb)\equiv0,\qquad a+(1-r)b\equiv0\pmod{PO}.
$$

The [ordinary conductor theorems](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTraceDifferent.lean)
`branch_address_closed` and `branch_point_closed` prove the same
enumeration and decoding laws in this form.

There is also an [exact division proof](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticTraceExact.lean)
for each slot of two supported arrays. Taking the auxiliary divisor
to be one in the expansion proves divisibility by $P^2$. Once the
division is exact, its signed quotient can be reduced modulo any
positive integer. In particular its digit modulo four is available
even though $4\nmid2310$. The [sum with odd weights](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPhase.lean)
has the same parity for all choices of signs. The theorem
[`signed_table_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTracePhase.lean)
proves exact division and identifies this parity with the exponent
in the actual table at any two occupied addresses.

These are arithmetic statements. The comparison with the finite
vacuum still needs to derive both local tests from integrality at
all finite places, justify the trace phase of the Heisenberg action
and account for the finite components of moved frames.

### The finite character average at a squared principal level

The [ordinary trace-character sum](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean)
in `sum_dataInner_traceChar_div_card` keeps the finite coordinates which are
integral and zero modulo the chosen ideal. We can compute the residue
test on **given integral lifts**. The new test does not need a list of
all elements of a quotient ring.

Write $\omega^2=a+b\omega$ and $\pi=c+d\omega$ with
$M=c^2+bcd-ad^2>0$. In the [quadratic order](Lean/IPRADerivations/Algebra/QuadraticPrincipalIdeal.lean)
a lift $y$ belongs to $(\pi)$ exactly when both coordinates of
$\bar\pi y$ vanish modulo $M$. In that case dividing the coordinates
by $M$ gives the quotient of $y$ by $\pi$. Adding $\pi w$ to a lift
preserves both remainders. The [column test](Lean/IPRADerivations/Algebra/QuadraticPrincipalRows.lean)
applies to any number of entries, including zero.

Suppose we have Bézout coefficients for $c,d$ and an inverse of
$\Delta=4a+b^2$ modulo $M$. Then $d$ is a unit modulo $M$ by squaring
the Bézout equation. The identity
$(2c+bd)^2=4M+\Delta d^2$ makes $2c+bd$ a unit as well. Write
$\pi^2=C+E\omega$, so $E=d(2c+bd)$. The
[computed inverse](Lean/IPRADerivations/Algebra/QuadraticPrimitive.lean) lifts from
$M$ to $D=M^2$ using $(1+Mq)(1-Mq)=1-M^2q^2$.

For $y=u+v\omega$ write $\overline{\pi^2}y=R+I\omega$. Only
[one residue](Lean/IPRADerivations/Algebra/QuadraticCyclicQuotient.lean) is needed since

$$
I=Cv-Eu,\qquad ER+(C+bE)I=Dv.
$$

If $I$ vanishes modulo $D$, so does $R$. For $N$ entries the
[normalized Fourier sum](Lean/IPRADerivations/Analysis/Trigonometry/Cyclic/FiniteFourier/SignedRowProjection.lean)
therefore has $D^N$ terms. The closed iPRA theorem
[`square_projection_closed`](Lean/IPRADerivations/Analysis/Trigonometry/Cyclic/FiniteFourier/QuadraticPrincipalProjection.lean)
bounds its distance from the zero-class indicator by $1/(D^N 2^t)$.
Applying the same construction to a difference of columns gives the
same error bound for the indicator of equality of classes.

This computes the arithmetic filter. To use it for the theta kernel
we still need to identify the matrix calculation below with the moved
frames and compare the weighted sums with all errors charged. Equality
of the indicators alone says nothing about the phase of an individual
Weil operator.

### From the selected primes to the Fourier test

In the [computed norm data](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Arithmetic/Finite/PrincipalLevelComputedNorm.lean)
the two primes $p_0<p_1$ come from a collision of reduced form keys.
Put $M=p_0p_1$. The order parameter here is variable. For twist $d$
write $T=(d+1)/4$ and use $\omega^2=\omega-T$. Thus $\Delta=-d$.
Take $\pi_M$ to be the conjugate of the computed norm witness, as
in [the definition of the chosen places](../../grh/Lean/grh/src/New/Derivatives/Field/ChosenPlaces.lean).
The [order calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Arithmetic/Finite/PrincipalLevelOrder.lean)
proves that its norm is $M$.

* A common divisor of the coordinates of $\pi_M$ has its square
  dividing $M$. Since the primes are distinct, the divisor must be one.
  The [Bézout computation](Lean/IPRADerivations/Algebra/QuadraticCoprime.lean)
  therefore supplies the first input to the cyclic test.
* Both primes have remainder one modulo the progression modulus $Q$,
  and $4d\mid Q$. Thus $M$ is coprime to $d$, supplying the second
  input, an inverse of $\Delta$ modulo $M$.

The [selected projection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Arithmetic/Finite/PrincipalLevelProjection.lean)
now needs only the norm data, the divisibility of $Q$ and the residue
condition on $d$. The closed iPRA theorem
[`level_projection_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexLevelProjection.lean)
derives all three from the hypotheses of the existing
[level prime selection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexTwistPrimes.lean).
The coordinate programs and their length are still arbitrary.
Identifying them with integral lifts of the moved finite components
remains open.

At these primes one can also remove the ordinary conductor
$P=2^{u+1}3^{v+1}\cdot5\cdot7\cdot11$. Indeed $P$ divides a power
of $2310$, which divides $18480$, which in turn divides $Q$.
The [residue lift](Lean/IPRADerivations/Algebra/QuadraticResidueLift.lean)
chooses $U,V$ with $PU+M^2 V=1$. For a quadratic numerator $y$ the
representative $Uy$ satisfies $P(Uy)\equiv y\pmod{\pi_M^2}$. Its
class vanishes exactly when that of $y$ does. Theorem
[`level_lift_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexLevelLift.lean)
proves this for every such numerator. It does not address integrality
at primes dividing $P$.

### Finite coordinates with arbitrary denominators

A change of frame can introduce a denominator even at a chosen prime.
The closed iPRA theorem
[`level_frame_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexLevelFrame.lean)
allows any $H>0$, including multiples of $M$. Put $\eta=\pi_M^2$,
$D=M^2$ and $K=HD$. Two integral $N\times L$ matrices $R,S$ act on
a signed column $c$ of length $L$. Write $Y=Rc+\omega Sc$. The target
bit is one exactly when every entry of $Y/H$ is integral and
divisible by $\eta$.

The [cleared test](Lean/IPRADerivations/Algebra/QuadraticFraction.lean)
uses both integer coordinates of each conjugate product. For one
entry $y$ it proves

$$
K\mid\bar\eta y
\quad\Longleftrightarrow\quad
H\mid y\ \text{ and }\ \eta\mid y/H.
$$

Indeed the left side gives the witness $w=\bar\eta y/K$ with
$y=H\eta w$. Conversely this equation implies $\bar\eta y=Kw$.
This explains why reducing the input modulo $D$ alone can lose
information. For instance when $H=D>1$, the numerators $0$ and $D$
agree modulo $D$ but yield the fractions $0$ and $1$.

The [matrix programs](Lean/IPRADerivations/Foundations/SignedActionCongruence.lean)
replace every entry of $R,S,c$ by its least nonnegative residue
modulo $K$. The [principal test](Lean/IPRADerivations/Algebra/QuadraticActionResidue.lean)
is unchanged. For the reduced inputs, [test integrality](Lean/IPRADerivations/Algebra/QuadraticFractionRows.lean)
before using the cyclic mean on the exact quotients. If integrality
fails, return zero. The [resulting mean](Lean/IPRADerivations/Analysis/Trigonometry/Cyclic/FiniteFourier/QuadraticFractionProjection.lean)
is within $1/(D^N 2^t)$ of the original indicator. The number of
characters is still $D^N$.

The second conclusion addresses the divisibility used in the
[separation estimate](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ProductsSpan.lean).
Given a successful test and an integral quadratic row $U$ with
$Pz\equiv UY\pmod K$, the [image theorem](Lean/IPRADerivations/Algebra/QuadraticPrincipalImage.lean)
computes $w$ with $Pz=H\eta w$. The congruence is required for
both integer coordinates, one output row at a time.

### Computing both tests for a cyclotomic coordinate

The closed iPRA theorem
[`level_split_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexLevelSplit.lean)
removes the row hypothesis for the following construction. It takes
a signed quadratic column $X$ of length $N=\varphi(P)$, where $P=k+1$,
and any $H>0$. The entries of $X$ are numerators in the power basis.
As above, $\eta=\pi_M^2$, $D=M^2$, $K=HD$ and $\beta^2=\beta-T$.

In the quotient by $\Phi_P(Z)$ let $J$ be multiplication by
$Z\Phi'_P(Z)$ and $C$ multiplication by its cofactor. The
[computed matrices](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicDifferentAction.lean)
are integral and satisfy $CJ=JC=P I$. A
[collision of powers](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticPowerCollision.lean)
$\beta^i\equiv\beta^j\bmod K$ with $i<j\le K^2$ gives
$m=K^2(j-i)>0$. Then $e=1-\beta^m$ is idempotent modulo $K$ and
$e\beta^i\equiv0\bmod K$. Compute

$$
Y=(1-e)X+eJX.
$$

Write $A(V)$ for $K\mid\bar\eta V$ entry by entry. The
[split criterion](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicSplitAction.lean)
is

$$
A(Y)\quad\Longleftrightarrow\quad A(JX)\ \land\
    \exists\ell\ge 0,\ A(\beta^\ell X).
$$

Indeed $A(Y)$ gives $A((1-e)X)$ and $A(eJX)$. Applying $J$ to the
first term gives the missing part of $JX$. Conversely, if any power
works, so does $\beta^m$. The exponent $m+\ell m$ is at least $\ell$
and $\beta^{m+\ell m}\equiv\beta^m\bmod K$. This
[saturation argument](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticPowerSaturation.lean)
gives one exponent for the whole column. Combining $\beta^m X$ with
$eJX$ recovers $Y$.

The [single mean](Lean/IPRADerivations/Analysis/Trigonometry/Cyclic/FiniteFourier/CyclotomicSplitProjection.lean)
on $Y/H$ keeps the $D^N$ characters and error bound $1/(D^N 2^t)$
above. On success, the [cofactor rows](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicDifferentInverse.lean)
give $A(PX)$, hence an explicit $w_i$ with $P X_i=H\eta w_i$ for every
$i<N$. This step needs no separate congruence witness for the row.

### The level mean at an occupied address

For the unmoved series we can identify the target of the finite
mean on the actual numerator array. Use $H=P$, suppose $P\mid T^\ell$
and $\gcd(P,D)=1$, and write $X$ for the $L$ slots of $\varphi(P)$
quadratic coefficients. Apply the mixed transformation above to each
slot, obtaining $Y$. The [array criterion](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxMixedColumn.lean)
in iPRA is

$$
PD\mid\bar\eta Y
\quad\Longleftrightarrow\quad
X\ \text{belongs to the trace lattice}\quad\land\quad D\mid\bar\eta X.
$$

Here both divisibility tests apply to every coefficient. The proof
uses three facts.

* The [coprime column lemma](Lean/IPRADerivations/Algebra/QuadraticCoprimeColumn.lean)
  splits the test of a transformed column $V$ into $P\mid V$ and
  $D\mid\bar\eta V$. The latter follows for every integral linear
  transformation from the level condition on $X$. Conversely,
  $PD\mid\bar\eta JX$ gives $PD\mid\bar\eta P X$ by the cofactor.
  Cancelling $P$ in this direction works even at a shared prime.
* The [uniform exponent](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticPowerConductor.lean)
  replaces the exponent from the collision by $\ell$ in the
  annihilation test modulo $P$. At the complementary root the
  generator is a unit, so vanishing after any number of steps
  suffices. The [signed action](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicDifferentColumn.lean)
  of $J$ gives exactly the polynomial remainder test in the original
  trace lattice.
* [Concatenating the slots](Lean/IPRADerivations/Algebra/QuadraticRowMajor.lean)
  preserves all the tests in both directions. This also covers $L=0$.
  The [single guarded mean](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxLevelMean.lean)
  uses $D^{L\varphi(P)}$ characters. On the lattice its error from
  the indicator of $D\mid\bar\eta X$ is at most
  $1/(D^{L\varphi(P)}2^j)$ at precision $j$.

For the [selected primes](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexLevelTrace.lean),
$18480\mid 2(d+1)$ gives $2310\mid T$ for $T=(d+1)/4$.
Thus $\ell=u+v+3$ works throughout the family. For $d=9239$ the
closed theorem [`filtered_point_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTraceLevel.lean)
sets the two source moduli to $18480$ and $1$, proves the source
conditions and takes the prime selection parameter at its cutoff.
The occupied-address guard gives lattice membership for the decoded
pair $a,b$. Hence this mean tests the original numerators $a+b\beta$
at the selected level. The same conclusion holds for any larger
selection parameter by `filtered_point`.

### The trace array after a rational change of frame

The closed iPRA theorem
[`ordinary_frame_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameMean.lean)
allows two signed matrices $R,S$ with $L\varphi(P)$ rows and $W$
columns, a signed input $c$ of length $W$, and any $H>0$. Write
$X=Rc+\beta Sc$ for the numerator at denominator $PH$. Use the mixed
transformation in each slot with modulus $K=PHD$ to obtain $Y$.
The [array theorem](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxFrame.lean)
gives

$$
K\mid\bar\eta Y
\quad\Longleftrightarrow\quad
H\mid X \quad\land\quad X/H\ \text{belongs to the trace lattice}
\quad\land\quad \eta\mid X/H.
$$

For each [slot](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxClearing.lean)
the cofactor first recovers $HD\mid\bar\eta X$ from the test on
$JX$. This forces exact division by $H$ and supplies the principal
level condition on $X/H$. The remaining test reduces to the previous
one at $PD$. The collision exponents at $PHD$ and $PD$ can differ.
The [scaling proof](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticPowerScaling.lean)
transfers a successful exponent in either direction, then uses
saturation at the target modulus. No inverse of $H$ is needed.

The [character mean](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxFrameMean.lean)
can use arbitrary representatives of $R,S,c$ modulo $K$. In particular
it can use their least nonnegative residues. It checks integrality of
the transformed array at $PH$ and approximates the indicator above
within $1/(D^{L\varphi(P)}2^j)$. The target refers to the original
data. When the conductor conditions on the quotient hold, the same
bound applies to the indicator of $HD\mid\bar\eta X$ alone.

### Computing from local matrices

The closed iPRA theorem
[`local_frame_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameMean.lean)
allows a different pair of matrices and a different input vector
at each rational prime $p\le K$. Here $K=PHD$ and the entries at $p$
are needed only modulo $K_p=p^{v_p(K)}$. For $K_p=1$ the test is
automatic.

For one integer coordinate with given residues $r_p$, the
[lift](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimePowerPatch.lean)
sums the two-modulus solutions

$$
a_p\equiv r_p\pmod{K_p},\qquad a_p\equiv0\pmod{K/K_p}.
$$

The sum is reduced modulo $K$. Every other summand vanishes
modulo $K_p$. The [comparison theorem](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimePowerComparison.lean)
shows that any matching global matrices and vector agree with
these representatives modulo $K$.

One can test support directly on the local data. For the
[reverse implication](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimePowerSplit.lean),
a successful power test at $K_p$ also succeeds at $K_p$ with the
return exponent computed at $K$. Indeed the return congruence
modulo $K$ descends to $K_p$. This gives one exponent valid at
all the primes. The [array proof](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxLocal.lean)
then checks the slots one prime at a time. The [character mean](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxLocalMean.lean)
uses the assembled representatives with the same error bound as
above. In particular the number of characters is still $D^{L\varphi(P)}$.

### Local tests for the character mean

The closed theorem
[`prime_frame_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameMean.lean)
gives the following disjunction for the selected ordinary level.
Either all the local tests pass and the mean is within
$1/(D^{L\varphi(P)}2^j)$ of one, or the tests fail and the mean
is within that distance of zero. The
[estimate](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPrimeMean.lean)
computes the mean on the assembled representatives. The tests use
only the original entries at each prime.

Fix a prime $p\le K$, put $a=v_p(K)$ and $Q=p^a$, and write the output
of one slot at $p$ as $X=f+\beta g$. All congruences below are
coefficientwise modulo $Q$ in the power basis of $\zeta_P$.

* For $p\nmid P$, the
  [cofactor identity](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicSplitCoprime.lean)
  lets us cancel $P$. The sole test is $\bar\eta X=0$.
* For $p\mid P$, the norm $D$ is a unit modulo $Q$ and $Q\mid T^a$.
  Write $r$ for the lifted root of $r^2-r+T=0$ with $r^a=0$ modulo $Q$.
  The [two tests](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicSplitBranches.lean)
  are
  $$
  J(f+rg)=0,\qquad f+(1-r)g=0,\qquad J=Z\Phi'_P(Z).
  $$
  In particular the different acts on just one evaluation. The
  matrix still uses $P$ even when $H$ contributes additional
  powers of $p$ to $Q$.

The [array theorem](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPrimeArray.lean)
proves this equivalence for every slot at every prime in the finite test.

### Computing the two-sided product

The ordinary Lean identity
[`Space.vecAtPoint_hom`](../../grh/Lean/grh/src/Lib/Weil/DualPair/WeilAction.lean)
writes the finite coordinate as $x_T^{-1}\gamma x_S$.
The iPRA theorem
[`moved_frame_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexMovedFrame.lean)
takes three local matrices for this product. Put $R=\varphi(P)$
and write $U,V$ for the target and source dimensions. The input
sizes in quadratic coefficients are

| Matrix | Size | Intended meaning after clearing denominators |
| --- | --- | --- |
| $A$ | $UR\times UR$ | Multiplication by the inverse target frame |
| $X$ | $UR\times VR$ | Multiplication by $P d\gamma$ |
| $B$ | $VR\times V$ | The columns of the source frame |

The [product](Lean/IPRADerivations/Algebra/QuadraticMatrixProduct.lean)
uses bounded sums in the quadratic order. The three dimensions
vary inside the proof. For $i<U$, $j<V$ and $k<R$, the
[entry](Lean/IPRADerivations/Algebra/QuadraticMatrixSlots.lean)
at offset $k$ of slot $iV+j$ is

$$
Y_{iR+k,j}=\sum_{a<UR} A_{iR+k,a}\sum_{b<VR}X_{a,b}B_{b,j}.
$$

Let $C$ clear both forward factors together, so that $H=C d$.
The [mean](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPrimeEntries.lean)
lifts only the final entries of $Y$. On support,
[`moved_quotient`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxMovedFrame.lean)
gives a single quotient $w$ per entry, satisfying
$Y_{iR+k,j}\equiv H\eta w\pmod{K_p}$ simultaneously for every
tested prime. The lifted entries have this factorization exactly.
[Further integral matrix products](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxMovedQuotient.lean)
on either side preserve it.

### A conditional bound on the input denominator

For a quadratic coefficient $v$ of $P d\gamma$, suppose that
at each prime there is a supplied integral row whose pairing with
the flattened local $Y$ is $C E v$ modulo $K_p$. Here $E$ is
intended to clear the inverse change of frame. The
[comparison](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimePowerImage.lean)
assembles the rows and entries separately. Their pairing is
$C E v$ modulo $K=P C d D$. Each lifted entry belongs to
$C d\eta$ times the quadratic order. The same holds for the
pairing and for any representative modulo $K$, since $D=\bar\eta\eta$.
[Cancelling $C$](Lean/IPRADerivations/Algebra/QuadraticImageRecovery.lean)
yields the exact equation $E v=d\eta w'$ with $w'$ computed from
$E v$. This [denominator bound](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxFrameDenominator.lean)
uses no coprimality of $d$ with the level or the frame denominators.
If the inverse identities hold uniformly with fixed positive $E$,
then every supported $\gamma$ lies in the lattice with denominator
$P E$, independently of $d$.

### One inverse test for a whole input space

The [basis version](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexFrameBasis.lean)
of the ordinary estimate uses the images of the input basis matrices
$X_t$ for $t<N$. At prime $p$ form the matrix $F_p$ of size
$UVR \times N$ by setting

$$
(F_p)_{(iV+j)R+k,t}=(A_p(X_{p,t}B_p))_{iR+k,j}.
$$

This is the entry formula in
[`frame_columns_at`](Lean/IPRADerivations/Algebra/QuadraticFrameColumns.lean).
The mean now uses the coefficients of $F_p v$ grouped into $UV$
blocks of width $R$. For instance, $v$ may list the quadratic
coefficients of $P d\gamma$. A single $v$ is used at every prime.
The frame parameters and $v$ are separate inputs.

To recover the coordinate $t$, give a row $r_p$ at each tested prime
and check the following $N$ congruences, independently of $v$.

$$
(r_p F_p)_s \equiv C E\,\delta_{t,s} \pmod{K_p}
\qquad (s<N).
$$

By [associativity](Lean/IPRADerivations/Algebra/QuadraticMatrixAssoc.lean)
and the [coordinate row calculation](Lean/IPRADerivations/Algebra/QuadraticMatrixSelector.lean),
$r_p (F_p v)\equiv C E v_t\pmod{K_p}$. The
[prime power argument](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimePowerBasis.lean)
permits different rows at different primes.
Consequently [`linear_denominator`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxFrameBasis.lean)
gives $E v_t=d\eta w'$ on support. The modulus still depends on $d$.
An [exact row identity](Lean/IPRADerivations/Algebra/QuadraticMatrixInverse.lean)
for all local parameters works for every $d$. For $F_p=C I$ the
proof constructs the coordinate row with $E=1$, so the
[diagonal case](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxBasisEstimate.lean)
needs no inverse hypothesis.

### Computing the operator from polynomial entries

The [ordinary theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexCyclotomicFrame.lean)
now takes the cleared polynomial coefficients of the inverse target
and the source. Write $S=\mathbb Z[\beta]$ with
$\beta^2=\beta-T$, and $R=\varphi(P)$. Use the basis
$1,Z,\ldots,Z^{R-1}$ of $S[Z]/(\Phi_P)$.
The proof constructs the $N=UVR$ basis matrices and both
regular representations from these data.

For $t=(uV+v)R+k$ the
[computed input](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBasisInput.lean)
is zero outside block $(u,v)$. Its entry at offset $(h,l)$
inside that block is

$$
[Z^h]\bigl(Z^{k+l}\bmod\Phi_P\bigr).
$$

The [power calculation](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicBasisAction.lean)
uses the companion orbit at $k+l$ without requiring $k+l<P$.
The [signed column formula](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicSignedColumn.lean)
shows how to multiply an arbitrary polynomial by $Z^l$ using
these coefficients. Thus for a column $w$ of weights the
[sum of the input matrices](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBasisRecovery.lean)
is exactly the regular matrix $X(w)$ obtained by reading consecutive
blocks of $R$ weights as polynomials.

The [target and source](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicMatrixBlocks.lean)
are computed from $U^2$ and $V^2$ local polynomials respectively.
The target uses full multiplication matrices. The source needs only
the first column in each block, which is the polynomial itself.
By [linearity](Lean/IPRADerivations/Algebra/QuadraticFrameLinear.lean),
[`evaluate`](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFrame.lean)
gives the exact identity

$$
(F_p w)_{(iV+j)R+k}=(A_p(X(w)B_p))_{iR+k,j}.
$$

On support, [`direct_quotient`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxCyclotomicFrame.lean)
therefore gives the common $C d\eta$ factor modulo $K_p$ for the
direct product itself. This part needs no inverse row.

### Recovering all coordinates from two polynomial products

The [closed ordinary theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexPolynomialFrames.lean)
constructs the inverse rows from two more polynomial matrices.
Let $A_p,B_p$ denote the forward polynomial frames themselves
and $H_p,D_p$ the proposed reverse frames. Write $\rho$ for the
full regular representation and $\iota_L$ for the $LR\times L$
matrix that embeds a constant vector in the power basis. Thus
$\rho(B_p)\iota_V$ is the source matrix used above.

At each tested prime the required products are

$$
\begin{aligned}
\rho(H_p)\rho(A_p)\iota_U &\equiv e\,\iota_U \pmod{K_p},\\
\rho(B_p)\rho(D_p)\iota_V &\equiv f\,\iota_V \pmod{K_p}.
\end{aligned}
$$

The signed scales satisfy $ef=CE$. The two tests have
$(U^2+V^2)R$ quadratic entries in total, compared with
$(UVR)^2$ entries to check the composite operator on all basis
vectors.

To see why constant columns suffice, multiplication by $Z^l$
takes $1$ to the $l$-th basis vector. It
[commutes with every regular block](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/QuadraticMonicIntertwining.lean).
The [expansion theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFullFrame.lean)
therefore recovers the entire rectangular matrix
$\rho(A_p) X_t \rho(B_p)$ from column $t$ of $F_p$.
The [same calculation modulo $K_p$](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPolynomialInverse.lean)
propagates the first identity to all target columns.

Let $G_p$ be the compact operator computed from $H_p,D_p$.
[Two-sided cancellation](Lean/IPRADerivations/Algebra/QuadraticFrameCancellation.lean)
gives $G_p F_p\equiv CE I_{UVR}\pmod{K_p}$.
[The proof](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFrameTests.lean)
works even when neither scale is invertible modulo $K_p$.
The [trace theorem](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPolynomialFrames.lean)
uses one pair of tests for every input coordinate. On support it
yields $E v_t=d\eta w_t$ with $w_t$ in the quadratic order, for
all $t<UVR$. For $v=P d\gamma$ this gives the fixed denominator
$PE$. The trace estimate remains independent of the reverse frames.

### Computing the reverse frames by conjugate transpose

The [ordinary Gram theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexGramFrame.lean)
now takes two cleared point matrices $X_p=Lx_T$ and $Y_p=H x_S$
and two sign masks. Each mask gives a diagonal matrix $J$ with
$J^2=I$. A zero selects the sign $-1$. The
[adjoint program](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicAdjoint.lean)
transposes the matrix, sends $\beta$ to $1-\beta$ and replaces each
$Z^j$ by the reduced power $Z^{P-j}$. The
[inverse power calculation](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicInversePower.lean)
also covers $j=0$.

The two required Gram identities at $K_p$ are

$$
\begin{aligned}
\rho(X_p)\rho(X_p^*)\iota_U &\equiv L^2\iota_U J_T \pmod{K_p},\\
\rho(Y_p)\rho(Y_p^*)\iota_V &\equiv H^2\iota_V J_S \pmod{K_p}.
\end{aligned}
$$

[Signing the columns](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicGramFrame.lean)
gives the previous tests for $H_p=X_p$, $A_p=X_p^*J_T$,
$B_p=Y_p$, $D_p=Y_p^*J_S$, with $e=L^2$, $f=H^2$ and $C=E=LH$.
Thus at $K=P(LH d M^2)$ the
[trace theorem](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxGramFrame.lean)
gives the estimate unconditionally and, under the Gram identities,
a common denominator $PLH$ for every supported input.

### Realizing the diagonal signs locally

For $T=2310$ the
[closed local theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumNegativeNorm.lean)
realizes every sign of either mask as a norm modulo $K_p$ in
$\mathbb Z[\beta,\omega]$ with $\beta^2=\beta-T$ and
$\omega^2=\omega-1$. Conjugation acts on both generators by
$u\mapsto 1-u$. The positive sign uses $1$. For the negative sign
the [program](Lean/IPRADerivations/DiophantineNumberTheory/BiquadraticNegativeNorm.lean)
uses two cases, writing $K_p=p^k$.

* If $p\mid T$, [iterate](Lean/IPRADerivations/DiophantineNumberTheory/SplitNegativeNorm.lean)
  $x\mapsto 2+Tx^2$ from zero for $k$ steps. Then $1-x\beta$
  has norm $1-x+Tx^2\equiv -1$, including at $p=2$.
* Otherwise $p$ is odd and $p\nmid 3$. A
  [weighted sum of squares](Lean/IPRADerivations/DiophantineNumberTheory/WeightedSquaresSeed.lean)
  gives $m=x^2+3y^2\equiv-1\pmod p$. The
  [lifting rule](Lean/IPRADerivations/DiophantineNumberTheory/OddPrimeNegativeNorm.lean)
  computes $r-r^2\equiv (m+1)/(4m)\pmod{p^k}$. Then
  $(1-2r)(x+y(2\omega-1))$ has norm $m(1-2r)^2\equiv-1$.

### Realizing the norm in the power basis

Write $P=6a$. For the ordinary conductor, $a=385\cdot 2^u 3^v$
and $R=\varphi(P)=480\cdot 2^u 3^v$. Thus $a$ is a basis index.
The [sixth-root theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicSixthRoot.lean)
proves both $1+Z^{2a}=Z^a$ and $Z^a+Z^{P-a}=1$ in the quotient,
one coefficient at a time. It works for every positive multiple of six.
Here is the argument. For $C_j=c_P(t+j)$ with arbitrary shift $t$,
the [short subgroup sums](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ShortSubgroups.lean)
give

$$
C_0+C_{2a}+C_{4a}=0,\qquad C_a+C_{4a}=0,\qquad C_{2a}+C_{5a}=0.
$$

Eliminate $C_{4a}$ to get $C_0+C_{2a}=C_a$, then $C_a+C_{5a}=C_0$.
The [trace matrix has full rank](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ReductionDiscriminant.lean).
Applying its [computed left inverse](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTraceAddition.lean)
to these identities recovers the same sums of the integral power columns.

For a prescribed sign $s$, let $A+B\omega$ be its local representative.
The [closed ordinary theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumSixthNorm.lean)
now proves that each coefficient of
$(A+BZ^a)(\bar A+\bar B Z^{P-a})$ modulo $K_p$ equals the
corresponding coefficient of $s$. It evaluates the
[four product terms](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicSixthNorm.lean)
at powers $0,a,P-a,P$. The result concerns individual diagonal entries.
It does not yet identify the matrices of translated points.

### Compatibility as the modulus grows

The [compatibility theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumNegativeNorm.lean)
`reduce_entries_closed` works at any positive multiple $N$ of $K$.
Fix the prime, mask, position and mask argument. The coefficients $A,B$
computed at $p^{v_p(N)}$ both reduce to the choices at $p^{v_p(K)}$.
This proves compatibility of the elements themselves, including when
the smaller precision is zero.

The [iteration lemma](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticRootCompatibility.lean)
says that if step $i$ preserves the residue modulo $t^i$, every later
step preserves it too. This applies directly to the
[split construction](Lean/IPRADerivations/DiophantineNumberTheory/SplitPrecision.lean).
In the [odd prime construction](Lean/IPRADerivations/DiophantineNumberTheory/BiquadraticPrecision.lean)
the parameter $t=(m+1)/(4m)$ depends on precision. The computed
inverses of $4m$ agree at the lower precision. Compare the first
$k$ iterations using this congruence and the later ones using
$p^k\mid t^k$.

This supplies compatible finite representatives for the norm condition
used by [`signedSpace`](../../grh/Lean/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean).

### Integral diagonal points

For the base points there is now a
[closed derivation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexDiagonalFrame.lean)
of the ordinary trace estimate together with the denominator bound
on support. Its parameters include two sign masks and the input array.
The construction supplies both matrices, their adjoints and the local
Gram tests. Both clearing factors are one.

Write $m=\varphi(P)$ and $a=P/6<m$. At a prime component of
$K=P d M^2$, write the representative of the sign $s_j$ as
$A_j+B_j Z^a$. The flattened column for the image of $1$ in block
$j$ is supported on $jm$ and $jm+a$. Its
[adjoint column](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBinomialAdjoint.lean)
has coefficients $\bar A_j+\bar B_j$ and $-\bar B_j$ at these same
addresses. To multiply by this column we therefore need just
[two columns](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBinomialColumns.lean)
of the regular representation. In block $j$ these represent
$A_j+B_j Z^a$ and $-B_j+(A_j+B_j)Z^a$.

The [product calculation](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBinomialGram.lean)
gives $s_j$ at $jm$ and zero elsewhere modulo $K_p$. This works for
every column. Applying it to both masks supplies the
[local Gram identities](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicDiagonalFrame.lean)
for the two ranks. The [trace theorem](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxDiagonalFrame.lean)
then gives the same denominator bound for every input coordinate
whenever the support test holds. This realizes the norm condition at
finite precision. It does not assert equality with the particular unit
chosen by classical choice in `signedSpace`.

### Right translations of the two points

For the finite part of [`Space.move`](../../grh/Lean/grh/src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean),
let $D$ be one of the signed diagonal points and $S$ its signature.
We have $D D^*=S$ at every required prime component.
For a translation cleared by $L$, the local test on its numerator
$X$ is $X X^*=L^2 I$. The [translated pair](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicMovedFrame.lean)
is $D X$ and $X^* D^* S$. Therefore

$$
(D X)(X^* D^* S)=L^2 D D^* S=L^2 I.
$$

The [composition proof](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicComposedFrame.lean)
is integral and also works at primes dividing $L$. The
[packing lemma](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPacking.lean)
uses commutation with the power shifts to recover each block from
its constant column. Hence the same [product](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFrameProduct.lean)
works in the polynomial input format of the trace programs.

For translations cleared by $L$ and $H$, the
[ordinary derivation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexTranslatedPoints.lean)
proves the trace estimate for the resulting forward operator. The
[denominator implication](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslatedPoints.lean)
on support now requires just the two unitary tests on the translations,
at the prime components of $P(LH)d M^2$. The inverse scale is $LH$.

### Local coordinates for the inverse multiplier

At a conductor prime $p$ let $Q=p^k$ be its part of the test modulus.
The [ordinary prime calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumOrdinaryBranches.lean)
identifies $p\mid P$ with $p\mid 2310$. The lifted root $r$ of
$X^2-X+2310$ vanishes modulo $p$, and $1-r$ is one there.
[Evaluation](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticEvaluationProduct.lean)
at either root preserves products modulo $Q$. Conjugation exchanges
the evaluations.

For the two input columns $f,g$ in the cyclotomic power basis put

$$
u=\Phi'_P(Z)(f+rg),\qquad v=f+(1-r)g,\qquad
b=\left(\sum_{i<k}(2r)^i\right)(v-u),\qquad a=u-rb.
$$

Here $r^k=0\bmod Q$. The [interpolation proof](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticReconstruction.lean)
gives $a+rb=u$ and $a+(1-r)b=v\bmod Q$ even for $p=2$.
The [local multiplier](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicLocalMultiplier.lean)
uses the actual formal derivative on the first branch, as in
[the formula for the inverse idele](../../grh/Lean/grh/src/New/Derivatives/Field/WeilData.lean).
The [shift argument](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFormalDifferent.lean)
uses $Z^P=1$ to prove that testing the two coordinates for zero
agrees with the earlier divisibility criterion involving $Z\Phi'_P(Z)$.
Away from $P$ the [test](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxLocalMultiplier.lean)
is the principal level condition. The closed iPRA theorem
[`local_translated_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexTranslatedPoints.lean)
uses these local tests for both the trace estimate and the conditional
bound on the input denominators.

### The trace in the binary character

The [ordinary character average](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean)
tests support after dividing by $\alpha$ and computes the phase with
the raw moved coordinates. For a common frame, the ordinary
[isometry identity](../../grh/Lean/grh/src/Lib/Adelic/Unitary/RationalPoints.lean)
suggests pulling that pairing back to the original signed form first.
This avoids any assumption that changing a unit on just one branch
preserves the phase.

Set $\delta=2\beta-1$ and $d=4T-1$. Then $\delta^2=-d$ and the
ordinary imaginary scalar $-1/\delta$ equals $\delta/d$.
For a symmetric integer matrix $R$ and columns $x=a+\beta b$ and
$y=c+\beta e$, the [Hermitian trace calculation](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticHermitianTrace.lean)
proves in iPRA that

$$
\operatorname{Tr}\big(\beta\delta\, x^* R y\big)
    = -d\big((Ra)^t c+(Ra)^t e+T b^t R e\big).
$$

For the Ramanujan matrix, sum the traces with the desired signs.
[`trace_digit`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxHermitianTrace.lean)
reads the negative of this sum divided by $dP^2$ at any positive
modulus when the slot numerators admit the exact divisions.
For $T=2310$ and $d=9239$ the closed iPRA proof
[`hermitian_table_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTracePhase.lean)
identifies the digit modulo two with the table bit at two occupied
addresses for every choice of odd weights.

### A common movement of the finite columns

Write $R$ for the Ramanujan matrix of size $\varphi(P)$ and
$R_w=\operatorname{diag}(w_j R)$ for odd signed weights $w_j$.
Stack all slots into the columns $X$ and $Y$. The
[block calculation](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticBlockNumerator.lean)
identifies the numerator of $X^* R_w Y$ with the signed sum of
the earlier slot numerators. This is an identity before division.

Let $U$ be the integral numerator matrix of a change of frame with
common denominator $C$ and let $G$ be the form on the target coordinates.
The [pullback calculation](Lean/IPRADerivations/Algebra/QuadraticPullback.lean)
moves $U$ from both arguments to the form. The
[modular version](Lean/IPRADerivations/Algebra/QuadraticPullbackMod.lean)
allows a single test on the entire matrix, even when the movement
mixes different slots. For a digit modulo $m$ it is enough to know

$$
U^* G U \equiv C^2 R_w \pmod {m(CP)^2}.
$$

Indeed, the [discriminant cancellation](Lean/IPRADerivations/DiophantineNumberTheory/QuadraticHermitianDigit.lean)
reduces the negative trace divided by $d$ to the sum of the two
coordinates. For $u\equiv Av\bmod ADm$, the
[signed digit lemma](Lean/IPRADerivations/DiophantineNumberTheory/SignedScaledDigits.lean)
gives the same quotient digit for $u$ at $AD$ and $v$ at $D$.
It also identifies the first remainder as $A$ times the second.
Here $A=C^2$ and $D=P^2$. No prime of $C$ needs to be inverted.

The [trace theorem](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxMovedDigit.lean)
uses exact division on the original slots alone. For $m=2$,
[`moved_table_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumMovedPhase.lean)
identifies the digit of the moved Hermitian trace with the table bit
for every pair of occupied addresses under the stated Gram test.

### Combining local tests at digit precision

Put $K=m(CP)^2$ and write $K_p$ for the full power of $p$ in $K$.
At each prime let $U_p$ be the cleared change of frame and $V_p$
its reverse. The two identities needed modulo $K_p$ are

$$
V_p U_p \equiv C^2 I,\qquad U_p^*G \equiv R_w V_p.
$$

The [inverse calculation](Lean/IPRADerivations/Algebra/QuadraticGramInverse.lean)
multiplies the second identity on the right by $U_p$ and uses the
first one. The [matrix construction](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticMatrixPatch.lean)
lifts the two integer coordinates of every entry of $U_p$ by the
Chinese remainder theorem. The output has the required Gram
congruence modulo $K$. The reverse operators can stay local.

For translation denominators $L,H$ take $C=LH$. The
[translated identity](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslatedDigit.lean)
obtains the first test from the two unitary tests and the diagonal
norms. For the ordinary conductor,
[`translated_table_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTranslatedPhase.lean)
specializes to $m=2$. Given occupied addresses, odd weights, the
unitary tests and the second identity, it computes the table bit
using the patched operator.

For weighted block forms the
[adjoint test](Lean/IPRADerivations/Algebra/QuadraticWeightedAdjoint.lean)
only requires products of individual blocks. Each
[operator entry](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicOperatorEntry.lean)
uses a product of two multiplication blocks. For a single
[power of the generator](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPowerAdjoint.lean)
the adjoint for the trace form is multiplication by the reciprocal
power. The [inverse columns](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicInversePairing.lean)
extend this calculation to arbitrary coefficients. The
[block theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRegularAdjoint.lean)
proves that reversing powers and conjugating coefficients gives
the adjoint for a whole multiplication block, with the two block
indices transposed.

### The signed adjoint for the actual frame formulas

For a signature mask $\sigma$, let $S=\operatorname{diag}(\sigma)$.
If $F=D X$ is a translated frame, the stored reverse frame is
$X^* D^* S$. The [product calculation](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFrameAdjoint.lean)
uses the repeated trace form to identify $X^* D^*$ with the adjoint
of $F$. The [column calculation](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicMovedColumns.lean)
puts the sign on each column. Since its square is one, the
[adjoint relation can be reversed](Lean/IPRADerivations/Algebra/QuadraticAdjointSymmetry.lean)
without cancelling any factor of the clearing denominator.

On input slot $(r,s)$ take $w_{rs}=\sigma_r\tau_s$ from the two masks.
The adjoint of the operator on this slot multiplies the two blocks
in reverse order. Their [commutation](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/QuadraticMonicPairCommutation.lean)
in the quotient by the same monic polynomial puts the factors in the
order used by the [reverse operator](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicOperatorAdjoint.lean).
With $G=\operatorname{diag}(R,\ldots,R)$ this proves the
[second identity](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxSignedAdjoint.lean)
at every prime. All $w_{rs}$ are [one modulo two](Lean/IPRADerivations/Algebra/QuadraticSignatureWeights.lean).
Thus [the ordinary bit calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumUnitaryPhase.lean)
requires only the two local unitary tests on the translations in
addition to occupancy.

### From the translated numerator to the binary phase

Write $W$ for the weighted trace numerator of the moved pair, put
$D=d(CP)^2$ with $d=9239$, and let $b$ be the ordinary table bit.
[Exact division](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxUnitaryDigit.lean)
gives $D\mid -W$ on occupied pairs. Consequently the digit above
determines the [entire residue](Lean/IPRADerivations/DiophantineNumberTheory/SignedBinaryPhase.lean),

$$
-W\bmod 2D = W\bmod 2D = D b,\qquad b<2.
$$

The turn is either zero or a half turn. At precision at least
`halfTurnClock (D*two) n₀`, the
[computed exponential](Lean/IPRADerivations/Analysis/Trigonometry/Cyclic/ExponentialRoots/BinaryPhase.lean)
for either residue differs from $(-1)^b$ by at most $2^{-n_0}$.
[`unitary_character_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumUnitaryCharacter.lean)
proves both residue identities and both error estimates in iPRA.

### One precision for the support and the character

Let $C=LH$ clear the two unitary translations. For a column with
denominator $Pd$ and a level generator of norm $M$, use

$$
S=P(CdM^2),\qquad J=2(CP)^2,\qquad K=2(CP)^2dM^2.
$$

Here $S$ is the support modulus and $J$ the modulus needed for
the binary digit. The ratios $K/S=2CP$ and $K/J=dM^2$ are
integers. Compute the diagonal and the translation matrices at
$K$ and keep their entries fixed. At $p\nmid K$ the tests are
[automatic modulo one](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFrameRestriction.lean).
At each prime dividing $K$, check the two cleared unitary
identities on the constant columns. The
[inverse and Gram identities](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxFrameRestriction.lean)
then descend to the required precisions. This gives
[the two estimates and the binary Gram identity](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxCommonLevel.lean)
without inverting any clearing factor.

For a local operator $F_p$ and a common input $w$, the two uses
of the Chinese remainder theorem agree coefficientwise,

$$
(\operatorname{CRT}_K F_p)w\equiv\operatorname{CRT}_S(F_pw)\pmod S.
$$

The [matrix proof](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticPatchedProduct.lean)
compares both sides at each prime power of $S$.
[The column theorem](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxCommonProduct.lean)
uses the product on the left in the character calculation and
the blocks on the right in the support estimate.

For the ordinary addresses $d=1$ and $K=2(CPM)^2$.
[`common_translation_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumCommonTranslation.lean)
applies both conclusions to the same pair of stacked columns.
The estimates apply to each column. Occupancy of the pair also
gives the two exact residues and the character error bounds.

### Encoding the two translations by bounded words

Fix $K>0$. A cleared $m$ by $m$ matrix has $m^2\varphi(P)$
quadratic coefficients. Each coefficient has the form $u+\beta v$.
Take the Chinese remainder of its two components over the prime
powers dividing $K$. The
[packing program](Lean/IPRADerivations/Algebra/QuadraticResiduePacking.lean)
assigns the digit $K(u\bmod K)+(v\bmod K)$ to that coefficient,
with the power index varying fastest. The resulting word satisfies

$$
0\le w < K^{2m^2\varphi(P)}.
$$

[Equality of words](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticClassPacking.lean)
is equivalent to agreement of the input matrices at every prime
power of $K$. Conversely,
[decoding and repacking](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxResidueDecoding.lean)
recovers every word in range, including the only word when $K=1$.

For the two translations take $m=U$ and $m=V$. The
[regular matrix](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/QuadraticMonicBlockMod.lean)
and [adjoint](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicAdjointMod.lean)
respect coefficientwise congruence. Thus the
[unitary tests](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxUnitaryResidues.lean)
depend only on these two words. Both readers ignore the prime
parameter, so we can [test once modulo $K$](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxResidueUnitary.lean)
on the constant columns,

$$
X X^*\equiv L^2 I_U,\qquad Y Y^*\equiv H^2 I_V \pmod K.
$$

[`translation_codes_closed`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslationCodes.lean)
supplies bounded words, agreement of all local coefficients and
equivalence of the tests in iPRA.
[`coded_translation_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTranslationCodes.lean)
uses the two fixed readers for both ordinary columns and their
binary character. The code bound counts residue tables for given
clearing factors. Several tables may represent the same double
coset, and an arbitrary solution of the congruences need not
come with a lift to a unitary matrix over the local field.

### Enumerating the admissible translations

For fixed $T,P,U,V,a,L,H,K$ let $D_m=K^{2m^2\varphi(P)}$.
[Scan the rectangle](Lean/IPRADerivations/Foundations/FilteredPairs.lean)
in order of $bD_V+c$, where $b<D_U$ and $c<D_V$. Retain a pair
when the [primitive recursive test](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslationBit.lean)
for both unitary identities is nonzero. These are precisely the
[full regular inverse identities](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslationRows.lean)
on the decoded matrices. A constant column is one of the columns
of the regular matrix, and the remaining columns follow by
multiplication by the powers of the generator.

[Rank and selection](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslationList.lean)
give inverse maps between retained pairs and the interval of
length $N=$ `translationCount`. The [scaled identities](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslationIdentity.lean)
$L I_U,H I_V$ supply a distinguished index and prove
$1\le N\le D_U D_V$. This includes $K=1$ and requires no division
by the clearing factors.

For any admissible prime-dependent family,
[`translation_quotient_closed`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslationQuotient.lean)
gives the unique index with the same two regular actions at every
prime power of $K$. In particular equality of the actions recovers
the stored coefficients by [reading the first column of each block](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTargetWord.lean).
At the ordinary working modulus,
[`listed_translation_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalVacuumTranslationList.lean)
uses any index below $N$ to obtain both column estimates and the
occupied-pair character formulas for its decoded representative.

### Bounding a refinement at principal level

Use a separate level $K$ here. Denominator factors in the working
modulus for character estimates would change the cost of counting.
The [maximal-level argument](../../grh/Lean/grh/src/New/UpperBound/Size/ClassCount.lean)
uses a short basis with Gram matrix $G$ and an approximation $X$
to the inverse change of basis. The integral matrices $G$ and
$R=GX$ determine the maximal-level class. A
[principal-level refinement](../../grh/Lean/grh/src/New/UpperBound/Size/Estimates.lean)
also records the reduction of a local invertible action.

Write $f=\varphi(P)$ and let $U$ be the matrix size. The following
sufficient conditions on a filtered list are expressed in iPRA.

* Each row carries two integral matrices $G,R$. Every signed
  component of every quadratic power-basis coefficient has absolute
  value at most $b$.
* Each row carries local regular actions $A_i,B_i$ with
  $A_iB_i=B_iA_i=I$ modulo each prime power of $K$.
* Two retained rows with identical $G,R$ and $B_i A_j\equiv I$
  at these prime powers have the same index.

For $c=2b+1$, [reduction modulo $c$](Lean/IPRADerivations/Algebra/QuadraticRectangleBound.lean)
recovers the signed components without ambiguity. The
[two matrices](Lean/IPRADerivations/Algebra/QuadraticRectanglePair.lean)
cost $4 f U^2$ base-$c$ digits. The [principal test](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPrincipalRefinement.lean)
is equivalent to $A_i\equiv A_j$. Hence the
[refinement costs](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTargetCount.lean)
only $2 f U^2$ base-$K$ digits. The
[filtered row count](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRefinedCount.lean)
is bounded by
$$
c^{4 f U^2} K^{2 f U^2}.
$$
[`residue_class_bound_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftResidueCount.lean)
bounds this count by $2^{X_0^{30}}$ when the corresponding sum of
binary lengths times the two exponents is at most $X_0^{30}$.

### Computing the quotient of a table with repeated rows

The [principal label](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPrincipalLabel.lean)
is a bounded key even for arbitrary input data. Keep the
[first retained occurrence](Lean/IPRADerivations/Foundations/FilteredRepresentatives.lean)
of each key. Its rank gives a [dense index](Lean/IPRADerivations/Foundations/FilteredRepresentativeIndex.lean).
The resulting [table quotient](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPrincipalQuotient.lean)
has at most $c^{4 f U^2} K^{2 f U^2}$ indices. This also covers an
empty table. The size bound concerns the distinct keys. The
identification of their fibres uses two hypotheses.

* For both $G$ and $R$, interleave the two signed coordinates of
  each of the $f$ coefficients of an entry to make a
  [column](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/QuadraticRowVector.lean)
  $v$. Use the tensor basis of the trace order, with the quadratic
  factor varying fastest. Require $v^\top H v\le b^2$ for each
  entry, where $H$ is the trace metric. The
  [dual bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/QuadraticTraceMetric.lean)
  gives $(H^{-1})_{jj}\le1$, so
  [each coordinate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalShortInteger.lean)
  satisfies $v_j^2\le v^\top H v$. This gives the
  [signed box](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTraceBox.lean)
  needed for injective encoding of the two integral matrices.
* Require $B_i A_i=I$ at every prime power of $K$. For each
  such modulus, multiplication acts on a finite set of
  [packed columns](Lean/IPRADerivations/Algebra/QuadraticResidueAction.lean).
  A [left inverse is a right inverse](Lean/IPRADerivations/Algebra/QuadraticInverseReverse.lean)
  on that set. Testing on the unit columns recovers the matrix
  identity, including at composite moduli.

Under these hypotheses every retained row has an index. Every
index selects a retained row having that index. Row $i$ has the
index of the selected row $j$ exactly when $G_i=G_j$, $R_i=R_j$
and $B_i A_j=I$ locally. The list may repeat rows and the input
length need not satisfy the class bound.

### Paying for the ordinary level

For twist $d$ put
$$
C=6(Pd)(fU)^2,\qquad b=2f C^3,\qquad c=2b+1 .
$$
This allows slack for passing from a bound on each conjugate to
an energy bound. At a [certified level](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLevelBits.lean)
the cofinal hypotheses imply $d\le X_0$, $f\le X_0^{12}$ and
$1\le K\le 2^{X_0^3}$ for the product of the three level primes.
The [two frame ranks](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftRankBound.lean)
and their sum fit $X_0^7$. With $U\le X_0^7$ the
[binary budget](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTraceBudget.lean)
follows from $P\le X_0^{25}$ and $b\le X_0^{208}$.

[`trace_classes_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTraceClasses.lean)
is the closed iPRA derivation with numerical and metric premises.
[`certified_classes`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftCertifiedClasses.lean)
discharges the size tests from the cofinal hypotheses and a rank
bound. [`moving_classes`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMovingClasses.lean)
supplies the metric of the moving trace order using
$d\equiv9239\pmod{18480}$. The closed derivation
`moving_frames_closed` applies to both ranks through the last
stage, with at most $2^{X_0^{30}}$ indices for each.

### Computing both arrays from one frame

The [closed ordinary bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftGramClasses.lean)
now accepts programs for a rational frame $Y_i$ and rational
columns $v_{ij}$, one for each $j<U$. The payload is $x$.
The row filter and local action parameters use
$z=\mathrm{gramArgs}(H,P,U,x)$. Write $h=2f$, $m=Uh$,
$W=I_U\otimes H$ and $G_i=Y_i^\dagger Y_i$, with adjoint
taken in $W$. On each retained row the
[frame hypotheses](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/QuadraticGramColumns.lean)
are
$$
\lVert Y_i\rVert_{\mathrm{HS},W}^2\le E=2UC^2,\qquad
G_i\in M_m(\mathbb Z),\qquad G_i v_{ij}\in\mathbb Z^m\quad(j<U).
$$

For each input column the program [computes an integral shift](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalResidueTrace.lean)
$z_{ij}$ placing $v_{ij}+z_{ij}$ in the unit cube. The
[translated image](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralTranslate.lean)
remains integral. At address $rU+j$ the two arrays store block
$r$ of $G_i e_{jh}$ and of $G_i(v_{ij}+z_{ij})$ respectively.
Put $w=\operatorname{tr}H=f^2(2+2(d+1)/4)$ by the
[trace calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingTraceWeight.lean).
The input vectors have energy at most $m\,Uw$. Applying the
[Hilbert–Schmidt estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalHilbertSchmidtVector.lean)
to $Y_i$ and then its adjoint bounds the energy of
[each output block](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalShortGramBlock.lean)
by $E^2m\,Uw$. The [radius inequality](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftEnergyRadius.lean)
shows this is at most $b^2$, including when $U=0$. Thus the
[computed arrays](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicGramTable.lean)
meet the two entrywise energy tests without increasing the budget.

For regular frames over the moving trace order,
[the index criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingGramIndex.lean)
recovers the entire Gram operator. The first basis element is
the unit, so a [regular block](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockRegularEquality.lean)
is determined by its first column. Under the frame and local left
inverse hypotheses, two retained rows have the same index exactly
when their full Gram operators agree, their translated images
agree for all $j<U$, and the local transition is principal.

### Choosing a reference row at maximal level

[`maximal_classes_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMaximalCover.lean)
bounds the number of maximal labels by $2^{X_0^{30}}$ under the
ordinary cofinal and rank hypotheses. This step uses no principal
level actions. For every retained row $i$ of a table satisfying
the finite tests, the [program](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicMaximalCover.lean)
selects a retained reference $j$ with the same index. It proves
factorizations in both directions using a single rational isometry
in each direction and integral local isometries at every prime.
Different labels may still represent the same double coset.

The [input](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalClassFrame.lean)
is a nonsingular regular frame $Y_i$ of the prescribed norm and a
finite list of regular local isometries $g_i(p)$. The program $Y$
reads $i,x$. The program $L$ reads $p$ and the pair of $i$ with
$u=\mathrm{payload}(U,h,D,x)$. The mask reads $i$ and
$\mathrm{gramArgs}(H,P,U,u)$. Here $D$ is a finite prime cutoff
independent of the label budget. At $p\le D$ require
$M_i(p)=g_i(p)^{-1}Y_i$ to be integral at $p$. Above $D$ the
program uses $g_i(p)=I$. The [two size tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFramePrimeTests.lean)
require $D$ to bound the successors of the codes of the frame
at the identity and its inverse. This suffices to make both
integral above $D$.

For each block $s<U$, [simultaneous approximation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSimultaneousApproximation.lean)
computes a rational column $v_{is}$ with
$M_i(p)^{-1}e_{sh}-v_{is}$ integral at each prime through $D$
and $v_{is}$ integral above $D$. Each correction is integral away
from its own prime. Since $G_i=M_i(p)^\dagger M_i(p)$ and the
[trace adjoint](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralStarAdjoint.lean)
preserves local integrality of regular blocks, both $G_i$ and
$G_i v_{is}$ are [globally integral](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameIntegrality.lean).
These supply the hypotheses of the two-array construction.

Equality of the maximal labels gives $G_i=G_j$ and equal images
of the translated columns. Cancel the nonsingular Gram operator
to get equal translated columns. Consequently
$(M_i(p)^{-1}-M_j(p)^{-1})e_{sh}$ is integral at $p$. Multiplying
by $M_j(p)$ and adding $e_{sh}$ gives integrality of the unit
columns of $k_p=M_j(p)M_i(p)^{-1}$. The [integral multiplication table](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralUnitColumns.lean)
extends this to every entry. The [factorization at all primes](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGlobalClassFactor.lean)
is
$$
g_i(p)=(Y_iY_j^{-1})g_j(p)k_p .
$$
The same construction with the rows exchanged supplies the
reverse transition. The raw matrices $M_i(p)$ themselves need
not be invertible over the local order.

### Principal transitions from the same frame table

[`principal_classes_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLevelCover.lean)
uses the ordinary cofinal and rank assumptions and the certified
three-prime level $K$. Its concluding [formula](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingLevelCover.lean)
bounds the number of labels by $2^{X_0^{30}}$. For a supplied
table passing the same short-frame tests, each retained row has
a [retained representative](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicLevelCover.lean)
of its refined index. The factorization above holds in both
directions with the additional congruences
$$
M_j(p)M_i(p)^{-1}\equiv I\pmod {p^{v_p(K)}}\quad(p\le K).
$$
The only matrix inputs are $Y$ and $L$ from the maximal case.
The level and the support cutoff $D$ may be ordered either way.

For two rows of the same maximal index the selected
[reference row](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicMaximalReference.lean)
$r$ is the same. Put $A_i(p)=M_r(p)M_i(p)^{-1}$. Then
$A_i=A_j(M_jM_i^{-1})$. Both $A_j$ and its inverse are locally
integral, so [the congruence above](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransitionLevel.lean)
is equivalent to $A_i\equiv A_j$ at that precision. This argument
does not require a supplied action or an integral inverse of $M_i$.

For each $s<U$, [patch](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLevelApproximation.lean)
the family $A_i(p)e_{sh}/K$ through $K$ and multiply by $K$.
The resulting column is globally integral and agrees with the
original unit column at the required precision. Its
[base-$K$ code](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLevelColumn.lean)
detects agreement at all prime powers dividing $K$. The
[regular representation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitColumnCongruence.lean)
extends this test to the entire matrix. The
[packed word](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLevelWord.lean)
has $hU^2$ digits where $h=2f$, with a single possible word at
$K=1$. The [combined index](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicLevelQuotient.lean)
agrees exactly for equal maximal labels with principal transition.
The number of indices is at most
$$
(2b+1)^{4fU^2} K^{2fU^2}.
$$

### Comparing representatives by rational isometries

[`comparison_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLevelComparison.lean)
reduces principal equivalence of retained rows to principal
equivalence on the bounded list of representatives. For a pair
of local points $g_t,g_u$ consider one rational regular isometry
$\gamma$. The [test](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFiniteTransport.lean)
requires
$$
Z_p=g_t(p)^{-1}\gamma g_u(p)
$$
to be integral everywhere and congruent to $I$ modulo $p^{v_p(K)}$
for $p\le K$. For integrality it suffices to check primes through
$D+1+\mathrm{code}(\gamma)$. Beyond this bound both points are
the identity and every denominator stored in $\gamma$ is smaller
than $p$.

[`equivalentAt`](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportEquivalence.lean)
asserts existence of such a witness. This is an equivalence
relation on isometric points in a trace basis. Composition
multiplies the local changes. For symmetry, the
[inverse is integral](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceIsometryInverse.lean)
by the trace adjoint, including at primes dividing the trace
discriminant. The [frame quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLevelWitness.lean)
$Y_iY_j^{-1}$ witnesses equivalence whenever the factorization
above holds with principal right factor $k_p$, since then
$Z_p=k_p^{-1}$. Hence [replacing both points](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTransportWitness.lean)
by their chosen representatives preserves equivalence in both
directions. This still permits equivalent points at distinct indices.

Every witness has a [common denominator](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportDenominator.lean)
$Q(t,u)$ determined by the points alone. Multiply the clearing
factors of $g_t(p)$ and $g_u(p)^{-1}$ over the support. Then
$Q(t,u)\gamma$ is integral at every prime by
$\gamma=g_t(p)Z_p g_u(p)^{-1}$, hence has integer entries.
**Finite search and exact principal classes.** Put $m=Uh$ and
$w=\operatorname{tr}(H)$ for the single trace block. The
[repeated metric](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRepeatedMetric.lean)
has trace $Uw$ and retains the dual coordinate bound. Each column
of $Q\gamma$ has [energy](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsometryEnergy.lean)
at most $Q^2 Uw$, hence at most $(QUw)^2$. Thus
[every cleared entry](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsometryBox.lean)
lies between $-QUw$ and $QUw$. A centered digit per entry gives
$$
(2QUw+1)^{m^2}
$$
[trials](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportBox.lean).
Decoding may change the matrix code and hence the cutoff for
checking integrality. [Invariance](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportCongruence.lean)
follows by extending the original check to every prime and
restricting to the new cutoff. The [least successful trial](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportSearch.lean)
decides the existential relation and returns a witness on success.

The [finite quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointQuotient.lean)
ranks the least representatives on the list of isometric points.
Applying this to the [points selected by the cover](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicLevelPoints.lean)
gives [indices on the original rows](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPointQuotient.lean).
At the certified level, [`point_quotient_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPointQuotient.lean)
bounds their number by $2^{X^{30}}$. Every index below the count
selects a retained row with that index. Given the frame table,
two retained rows receive equal indices exactly when they are
principal-equivalent. This enumerates the principal classes
represented in the table.

**Levels defined by row conditions.** For a list of triples
$(p,r,J)$, impose at each prime in the list the condition
$$
J Z_p \equiv J \pmod p,\qquad J\in M_{r,m}(\mathbf Z_{(p)}).
$$
An identity matrix tests the full change. A row selector tests
just the specified rows. The [stabilizer](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRowStabilizer.lean)
is closed under products and integral inverses. If all the
primes divide $K>0$, [every principal change](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRowMarks.lean)
satisfies all the conditions. Hence the principal cover still
suffices when some of its classes merge.

The [bounded comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLevelTests.lean)
requires a single rational isometry for the entire list. The
same search and quotient now work at either level.
[`marked_quotient_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPointQuotient.lean)
gives the same bound for the exact classes of the supplied
points under these row conditions.

**The three selected primes.** Write $p<q$ for the first
two primes and $N$ for the additional prime. In the moving
trace basis let $A$ be multiplication by the
[quadratic generator](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLevelFactors.lean)
of norm $pq$. For the [additional generator](../../grh/Lean/grh/src/New/Reduction/Data/Existence.lean)
compute [two squares](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLevelGaussian.lean)
$x^2+y^2=N$ and use $C=xI+yJ$, where
[$J$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingImaginary.lean)
represents the imaginary unit. The
[conjugate multiplication matrices](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftFactorMatrices.lean)
$B,D$ satisfy $AB=BA=pqI$ and $CD=DC=NI$.

Write $A_U=I_U\otimes A$, $B_U=I_U\otimes B$ and let $R$ select
the final block row. For a single rational isometry let $Z_\ell$
be its change between the two local points at $\ell$. Require
integrality at every prime. The three row tests use $B_U$ at
$p,q$ and $DR$ at $N$. By
[local divisibility](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLevelNorm.lean)
they are equivalent to
$$
Z_p-I=A_U Y_p,\qquad Z_q-I=A_U Y_q,\qquad RZ_N-R=C Y_N,
$$
with $Y_\ell$ integral at $\ell$. For example, $B_U(Z_p-I)$
vanishes modulo $p$ exactly when $B_U(Z_p-I)/(pq)$ is integral
at $p$, since $q$ is a unit there. This formula also
[forces the quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRegularDivisor.lean)
to have blocks in the regular representation.

For positive rank in the certified range,
[`selected_quotient_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftFactorQuotient.lean)
gives at most $2^{X^{30}}$ classes and a representative for every
index. On a valid frame table, two retained points have equal
indices exactly when there is such an isometry with these
[three factorizations](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOrderTransport.lean).
The certificate determines all three row tests.

**Prime ideals in the moving order.** At each of the three primes
the progression condition makes the dual scale a unit. The
[order and reduction certificates](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLevelReduction.lean)
give a reduced residue algebra. In particular, if $T^2=0$ modulo
the prime, then $T=0$ there.

Let $P$ be any [prime ideal above a rational prime](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeIdealAbove.lean)
$\ell$, encoded by a full lattice stable under multiplication by
the order. Require $\ell\cdot1\in P$, $1\notin P$, and cancellation
modulo $P$ by every element outside $P$. For a locally integral
entry, apply its regular block to the algebra unit. Take an
[integral lift](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralResidueLift.lean)
of that coordinate column modulo $\ell$. Test whether the lift
belongs to $P$. This is independent of the lift since the ideal
contains $\ell$.

For example, at $p$ the condition is that every entry of $Z_p-I$
belongs to every such $P$ containing $\pi_M$. Divisibility by
$\pi_M$ implies this by [reducing the local quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealResidueAction.lean).
For the converse, let $x$ be one entry and
$z=\bar\pi_M x\bmod p$. Suppose $z\ne0$. Among the nonzero
multiples of $z$, choose $T$ with
[minimum multiplication kernel index](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeKernelFormula.lean).
Then $P=\{y:Ty=0\bmod p\}$ is prime. It contains $\pi_M$ since
$\pi_M\bar\pi_M=pq$. If $x$ vanishes at $P$, then $Tx=0$, hence
$Tz=0$ and $T^2=0$. This contradicts the choice of $T$. Thus
[$z=0$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeSeparation.lean),
which is exactly the matrix test above.

Use [`selected_quotient_closed`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftFactorQuotient.lean) with `test := .primeIdeals` to read
equality of indices as the existence of one rational isometry
whose changes are integral at all rational primes and satisfy
the following [ideal conditions](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPrimeRows.lean).

| Rational prime | Prime ideals tested | Entries required to vanish |
|---|---|---|
| $p,q$ | All above that prime containing $\pi_M$ | Every entry of $Z_\ell-I$ |
| $N$ | All above $N$ containing $\pi_N$ | Last row of $Z_N-I$ |

The same bounded computation gives the indices under both
descriptions. The ideal quantifiers occur in its correctness
statement. The algorithm uses the three fixed row tests.

The list of primes can also be dropped from the comparison itself.
If $AB=kI$ and $\ell$ does not divide $k$, then $B/k$ is integral
at $\ell$. A prime ideal above $\ell$ containing $A$ would contain
the unit by [applying this inverse](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPrimeSupport.lean).
Thus any prime ideal containing $\pi_M$ lies above a divisor of
$pq$, and one containing $\pi_N$ lies above $N$.
[The resulting quotient theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftIdealSupport.lean)
uses precisely the same indices and tests the two generators
over **every rational prime**. It accepts either the residue tests
or the localization tests below. The same isometry works throughout.

### Localizing at prime ideals

For a column $X$ of rational coordinates in an order $A$ and a
prime ideal $K$ over $p$, test whether there is a $b\in A$ outside
$K$ with $bX\in A$. The
[localization theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalization.lean)
identifies integrality at $p$ with this test for every $K$ above $p$.
In the forward direction a
[scalar denominator](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalizedDenominator.lean)
congruent to one modulo $p$ works for all $K$.

Conversely, start with a power of $p$ clearing the denominators
at $p$. Suppose $p^{i+1}X$ is integral there and has nonzero residue
$Z$. Choose a nonzero multiple of $Z$ with prime annihilator $K$.
Since $bX$ is integral, $b$ kills $Z$ and hence this multiple.
That forces $b\in K$, contradicting the test at $K$.
Thus the residue vanishes and we can
[remove a factor of $p$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalScaleDescent.lean).
Bounded induction reduces the exponent to zero. This argument
also applies to residue algebras with nilpotents.

Requiring $bX\in K$ gives the corresponding
[ideal membership test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalizedPrime.lean).
For an integral column at $p$, cancellation outside $K$ shows
that the result agrees with testing any integral lift of its residue.
Apply the two tests to the images of the unit under the blocks
of a matrix to recover [integrality](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalizedBlocks.lean)
and the [level conditions](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalizedEntries.lean).

For two finitely supported isometric points, apply the
[integrality test to the change of basis](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLocalizedChange.lean)
induced by a rational isometry. At the marked primes, apply the
[ideal test to the prescribed entries](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLocalizedRows.lean).
The [class comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLocalizedTransport.lean)
keeps the existential quantifier over the isometry outside all
the local conditions. The denominators may vary with the prime
ideal and the entry.

### Comparing the moving order with its maximal enlargement

Write $G/C$ for the basis of the
[computed maximal order](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaximalOrder.lean)
in the original basis. One direction is immediate from the lattice
inclusion. The columns of $CI$ lie in the lattice generated by $G$,
so [$CG^{-1}$ is integral](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderInverse.lean).

For the other direction let $T$ be a regular multiplier at $\ell$
whose reduction is nilpotent. Assume that for every regular $Z$,
local integrality of $TZ$ and $TZ^2$ implies local integrality
of $Z$. Here regular means multiplication by an element of the
algebra in the given basis. The scalar $T=\ell I$ has this property
when the [residue algebra is reduced](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalReducedRadical.lean).
A [ramified tensor certificate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTensorMaximality.lean)
can supply a different $T$.

Suppose a regular multiplier $Y$ preserves a full lattice with
integral basis matrix $B$. Then $Y^j=BX^jB^{-1}$ for an integral
matrix $X$. A [single power](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntertwinerClearing.lean)
$T^i$ clears the denominators for every $j$, since only $B^{-1}$
contributes a loss. For [bounded induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRadicalPowerDescent.lean)
it suffices to keep $j\le 2^i$. Given the bound at $i+1$, set
$Z=T^iY^j$. The previous bounds at $j$ and $2j$ make $TZ$ and
$TZ^2$ integral, so $Z$ is integral. Descending to $i=0$ proves
integrality of $Y$. In particular, if $xI\subseteq\ell I$ for a
full ideal $I$, applying the result to multiplication by $x/\ell$
gives the [local maximality test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRadicalMaximality.lean)
for the original order.

Apply the same argument to multiplication by each basis element
of the enlargement and evaluate at the unit. This proves
[local integrality of $G/C$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderLocal.lean)
even when $\ell$ divides $C$. At the
[three selected primes](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftOverorder.lean)
the moving order supplies all the required hypotheses. Both
[changes of basis](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderEquivalence.lean)
preserve integrality of well-formed rectangular matrices of coordinates.

### A radical test using a smaller residue algebra

Suppose $ST=\ell I$ with $S$ and $T$ regular. Suppose there are
integral matrices $P,J,D$ with $S\equiv SJP$ modulo $\ell$ and
$DSJ=I$. Thus $C=SJ$ gives coordinates on the image of $S$ after
reduction. For a regular integral matrix $Z$, put $W=PZJ$.
Commutation with $S$ gives $ZC\equiv CW$. Consequently
[$SZ^2\equiv 0$ implies $W^2\equiv 0$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSplitResidueImage.lean).

Suppose each basis multiplication $B$ of a smaller algebra admits
a regular lift $R$ with $PR=BP$ and $RJ=JB$. Then $W$ commutes with
every $B$, so [$W$ acts by multiplication](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCompressedRegular.lean).
If the smaller algebra is reduced modulo $\ell$, we get $W\equiv 0$
and hence $SZ\equiv 0$.

To [test the radical condition](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCompressedRadical.lean)
take $Z=TY$ with $Y$ regular and both $TY$ and $TY^2$ integral.
Then $SZ^2=\ell TY^2$, so $SZ=\ell Y$ vanishes modulo $\ell$.
This gives local integrality of $Y$. The
[splitting is preserved by tensor products](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTensorSplitImage.lean),
including the case where either factor is the identity.

### Ramification in a tower of trace orders

At a conductor prime $\ell$ the
[cyclotomic factorization](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceConductorFactor.lean)
gives $ST=\ell I$, with $T$ nilpotent modulo $\ell$. The image
of $S$ modulo $\ell$ is generated by $S e_0$. A unit entry in
this column supplies the row $D$ needed to recover the coordinate.
This gives a [rank one reduction](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceCompressedFactor.lean)
of the ramified factor.

For the quadratic order $w^2-w+c=0$ with $4c-1=\ell$ prime,
take $S$ to be multiplication by $1-2w$ and $T=-S$. Then
$ST=\ell I$. For the first row $L$ of $S$ and the projection
$E$ onto the second coordinate, the
[exact identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticDifferent.lean)
$I-e_0 L=TE$ gives $S-S e_0 L=\ell E$. Also $S_{00}=1$.
This supplies the [quadratic reduction](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticRamification.lean)
at its discriminant prime.

For a tensor product with one ramified factor, retain the trace
order of the remaining factors. Its trace pairing must be
nonsingular modulo $\ell$. The
[basis multiplications lift](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTensorBaseActions.lean)
when the ramified factor is
[on either side](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSliceTower.lean).
Adjoining further factors with nonsingular trace pairing
[preserves the lifts](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTensorActionLift.lean)
and [nilpotence](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceBlockPrime.lean).
Thus we can apply the radical test at the
[final rank of the tower](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceSliceFactors.lean)
without permuting the tensor factors.

### Removing the exceptional primes

Suppose every prime dividing the scale of an integral dual frame
divides $M$. The [support calculation](Lean/IPRADerivations/AnalyticNumberTheory/Primes/Elementary/PrimeDivisorSupport.lean)
only records which primes can occur, so it applies to powers
without increasing $M$. At primes outside $M$ the
[residue algebra is reduced](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceOrderReduction.lean).
This proves [local integrality](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderOutside.lean)
of the change of basis from the enlarged order to the given order
at all these primes. The inverse is already integral.

Write $M=RN$ where every prime dividing $R$ equals $p$.
Checking integrality at $p$ now gives integrality away from $N$.
Thus one test [removes a whole prime power](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderIntegral.lean).
When $N=1$ the finite denominator test proves that both
change of basis matrices have integer entries.

For the ordinary family with $d$ prime and
$d\equiv9239\pmod{18480}$, the [support of the scale](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingReduction.lean)
divides a power of $18480d$. The same argument now compares the
two orders [outside this support](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftOverorder.lean).
Since $18480=2^4\cdot3\cdot5\cdot7\cdot11$, it suffices to check
[six primes](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftExceptional.lean).
For each one, take the corresponding factor of the trace order
and extend its radical test through the other factors. The
[global comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMovingIntegral.lean)
proves that both change of basis matrices have integral entries,
including at ramified primes.

### Short integer vectors and orthogonal projection

A finite bound on the number of classes does not by itself bound
the search for representatives. One ingredient for a bounded search
is a short vector in a lattice whose metric may have large entries.
Let $G$ be a positive definite rational form of rank $m>0$ with
$C G^{-1}$ integral for a positive integer $C$. The construction
[`short_vector`](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRoundedFactor.lean)
produces a nonzero integral column $v$ with
$$v^\top Gv\le 4mC.$$

Write $G=L^\top D L$ with positive integer diagonal weights $w_i$.
Multiply the rows of $L$ by $\lfloor\sqrt{w_i}\rfloor$ to obtain $T$.
[Comparison on the diagonal](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRoundedDiagonal.lean)
gives $T^\top T\le G\le 4T^\top T$ as quadratic forms. The
[determinant bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalDualDeterminant.lean)
$\det(T)^2\le\det(G)\le C^m$ uses integrality of $C G^{-1}$.
After clearing $T$ by $b>0$, the
[lattice bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalShortFactor.lean)
gives $v$ with $\lVert bTv\rVert_\infty^2\le b^2C$.
Summing over the $m$ entries and using the upper comparison
proves the claim.

Project orthogonally off $v$ and write the projection as $QR$,
where $R$ has integer entries and $RQ=I$. The
[inverse identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalProjectionDual.lean)
$$(Q^\top GQ)^{-1}=R G^{-1} R^\top$$
preserves the same $C$. The
[rank reduction](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalProjectedLattice.lean)
gives rank $m-1$ even for nonprimitive $v$. It also identifies the
error after projection with the error measured by the smaller form.

### A covering bound for rational lattices

The [closed covering theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCovering.lean)
gives a primitive recursive integer column $z$ for every rational
target $x$. For the same $G,m,C$ as above, and also at rank zero,
$$(x-z)^\top G(x-z)\le 2m(m+1)C.$$
The computation uses $G,m,x$. The proof uses $C$ to bound its error.

In the [downward pass](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCoveringDescent.lean)
send $G$ to $Q^\top GQ$ and $x$ to $Rx$. At rank zero return the
empty column. For the return step let $S$ be the integral section of
$R$ used to construct $Q$ by projection. If $z'$ is the result at the
lower rank, put $y=x-Sz'$ and compute
$$z=Sz'+v\left\lfloor\frac{v^\top Gy}{v^\top Gv}\right\rfloor.$$
The [orthogonal component](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalProjectionError.lean)
of the error has exactly the squared length already obtained at
the lower rank. The [signed floor](Lean/IPRADerivations/Analysis/RationalArithmetic/Grids/RationalIntegerFloor.lean)
has squared error at most one. Thus the
[component along $v$](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRoundedLift.lean)
adds at most $4jC$ at rank $j$. The
[sum of the bounds](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCoveringStep.lean)
is $2m(m+1)C$. The two passes use the existing
[primitive recursion with a changing parameter](Lean/IPRADerivations/Foundations/DemandRecursion.lean).

### One lattice for all the local conditions

Take a family of rational bases $g_p$ equal to the identity for
$p>D$. Choose a positive integer $a$ clearing the inverses through
$D$. [Patch the matrices](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointLattice.lean)
$g_p/a$ through $D+a$ to obtain $Z$ such that $g_p/a-Z$ is
integral at $p$. Above this cutoff the same assertion follows
because $g_p=I$, $p>a$ and the patch is integral there.

The columns of $[aI\mid aZ]$ belong to the lattice of $g_p$
at every prime. Conversely $g_p=aI(g_p/a-Z)+aZ$. Extracting
a [basis $B$ of the column lattice](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLatticePresentation.lean)
therefore makes both $g_p^{-1}B$ and $B^{-1}g_p$ integral at $p$.

Now suppose $g_p$ preserves a trace metric $W$ and an integral
dual witness supplies $C W^{-1}$ integral. Put $G=B^\top WB$.
For each $p$ we have
$$C G^{-1}=(B^{-1}g_p)(C W^{-1})(B^{-1}g_p)^\top.$$
The [inverse bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointDual.lean)
follows by testing the entries at all primes. Apply the
[covering construction](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointCovering.lean)
to $B^{-1}x$ in the metric $G$. Its output $z$ gives a single
column $Bz$ in all the prescribed local lattices with
$\lVert x-Bz\rVert_W^2\le 2m(m+1)C$.

### Invertibility from the covering estimate

For a matrix $Y$ and an isometry $A$ of a positive definite form,
$Yx=0$ gives $\|(Y-\lambda A)x\|^2=\lambda^2\|x\|^2$.
Consequently $\|Y-\lambda A\|_{\mathrm{HS}}^2<\lambda^2$
[implies invertibility](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalNearIsometry.lean).
This estimate only needs a bound on the error.

Suppose $1\le U\le m$, $UC\ge 5$ and $\lambda=mUC$.
If the squared error from $\lambda I$ is at most the sum
$E=2Um(m+1)C$ of $U$ covering bounds, then $E<\lambda^2$ and
$$\|Y\|_{\mathrm{HS}}^2\le 2(m\lambda^2+E)\le 4Um^4C^2.$$
At $m=2fU$ the last term is at most $2U(6C(fU)^2)^2$.
Thus the [norm estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCoveringRadius.lean)
fits the existing trace budget with $C=Pd$.

### A short frame with an integral Gram operator

Take $W=I_U\otimes H$, where $H$ is a trace metric in a basis
of size $h$ starting with the unit. Let $m=Uh$. For any regular
matrix $A$ of this size,
$$\|A\|_{\mathrm{HS},W}^2=\sum_{j<U}\|A e_{jh}\|_W^2.$$
Indeed each [diagonal block](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockTraceDiagonal.lean)
of $A^\dagger A$ acts by multiplication. Its trace is the
[trace pairing at the unit](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTraceUnitEnergy.lean),
giving the [sum over unit columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalUnitColumnEnergy.lean).

Approximate $\lambda e_{jh}$ in the common lattice for each
$j<U$. Split each answer into blocks of height $h$ and use the
[corresponding multiplication matrices](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFillUnitColumns.lean)
to obtain $Y$. The unit columns of $g_p^{-1}Y$ are integral at
$p$, hence so is the [whole product](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRegularProductColumns.lean).
This [local membership](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFillUnitFrames.lean)
holds before proving invertibility.

Applying the [trace identity to the error](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFrameError.lean)
$Y-\lambda I$ gives the [required bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointUnitFrame.lean)
$2Um(m+1)C$. For $U\ge 1$ and $UC\ge 5$ this proves invertibility
at $\lambda=mUC$. The [closed frame theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointShortFrame.lean)
also proves integrality of $Y^\dagger Y$ by testing it at every
prime. The norm bound is independent of the point. The codes of
the frame and its inverse may still depend on it. The
[ordinary specialization](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingShortFrame.lean)
uses the dual frame of the moving order and gives exactly the
energy bound used in the principal cover.

### Bounding the list without bounding its last address

For a fixed arithmetic comparison $R(i,j,x)$, keep a row $i$ if
it matches itself and no earlier row matches it. Let $c(N,x)$
count the retained rows below $N$. This count increases weakly
with $N$ because the comparison does not depend on $N$. Suppose
the valid rows in each prefix have labels below $K$ and equal
labels imply a match. Then [the retained rows inject into the labels](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverLength.lean),
so $c(N,x)\le K$. The labels can change with $N$.

We need a derivation of a quantifier-free test $P(x)$ from one
of a directed family of bounds on $x$. Assume that in every
generated model satisfying all the bounds there is a named $K$
bounding $c(N,x)$ for every $N$. For this proof obligation
[we may adjoin a cutoff](Lean/IPRADerivations/Foundations/GeneratedModels/RankCut.lean)
$b$ and assume $c(N,x)\le c(b,x)$ for every $N$, even if $N$
depends on $b$. The pair $(x,b)$ generates the new model.

Indeed, compactness leaves one query $f(b,x)$ to check against
$b$. In the original model, start with $b_0=0$ and set
$b_{i+1}=f(b_i,x)$. The bound at $b_{K+1}$ gives
[a step without an increase](Lean/IPRADerivations/Foundations/RankWindow.lean)
in the count. Substituting its starting address for $b$ gives
$P(x)$, which is independent of that address. This argument
requires no primitive recursive bound on the position of the
last retained row.

Under the [cover laws](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverRange.lean),
the [stabilized prefix](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverStable.lean)
has a primitive recursive index for every self-matching row.
With symmetry on those rows, two such indices coincide exactly
when the inputs match. The [reduction to this case](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverMaximum.lean)
requires the count bound at the original input and the cover
laws at the projected input. Applying it to the double cosets
requires a fixed comparison and the bound for every prefix.

### Comparing points in a growing list

Give each row its own support bound $d$ and point decoder. A
[bounded isometry test](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsometricPointTest.lean)
defines the [active rows](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsometricRows.lean)
independently of how far the list has been read. Compute the
[short frame in even dimension](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEvenPointFrame.lean)
at the original support. For a prefix of length $N$, take the
[maximum](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointFamily.lean)
over its rows of the support and the two bounds for testing the
frame and its inverse. [Extend by the identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPaddedPoints.lean)
to this common cutoff, keeping the computed frames fixed.

To compare rows $i,j$, [use just $d_i+d_j$](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointPair.lean).
The class relation [depends only on the matrices at primes](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointExtensionality.lean).
Thus [searching for a rational isometry](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointPairTest.lean)
at the pair’s cutoff gives the same answer as testing the two
points in any prefix containing them. Invalid rows never match.
This yields a [fixed ternary program](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointRelation.lean)
$R(i,j,x)$, where $x$ supplies the common data.

[Exact labels for each table](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointLabels.lean)
therefore suffice to [bound the count and verify the cover laws](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverLabels.lean)
used above. Only the comparison has to agree across tables.

### One cutoff for every stage

The number of stages may be nonstandard in a generated model.
Use the [sum of the counts](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverTotal.lean)
$c_t(b,x)$ over all stages $t<T(x)$ as the monotone count.
If each count is at most $K$, the sum is at most $T(x)K$.
At a maximum $b$ of the sum, any increase in a single count at
$i$ would force a [strict increase in the sum](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverTotalBounds.lean)
at $b+i$. Thus a [single cutoff suffices](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverSimultaneous.lean)
for every stage. Both the stage and the raw row may depend on
this cutoff.

When each stage has exact labels on every prefix and the label
bounds are given by one program of $t$ and $x$, take their finite
maximum for $K$. The [lookup theorem](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverFamily.lean)
returns a representative for every active row of the chosen stage
and identifies matching with equality of the resulting indices.

### Ordinary class labels at every prefix

Apply the [frame table construction](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPaddedTable.lean)
to the [moving trace order](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingPointTable.lean).
Use the principal cover to bound the number of labels and pass to the
exact quotient at the chosen level. Its [index program](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicExactLabel.lean)
gives [labels below $2^{X^{30}}$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingLabelPair.lean)
whose equality on active rows detects exactly the chosen relation.

The [parameters of the trace order](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingPrograms.lean)
can depend on the input. With the numerical bounds and inclusion of
the principal level, [every prefix count](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingLabels.lean)
is bounded by the same $2^{X^{30}}$. At [varying stages](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingFamily.lean)
this gives the family of labelings required for simultaneous lookup.
The argument covers all active rows of the supplied decoder. Its
geometric interpretation remains to be established.

### All ranks at the selected level

Use the tag $i<X^7$ for rank $U=i+1$. The selected primes,
the two norm generators and their complementary matrices are
independent of $i$. The [two norm identities](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingRankPrograms.lean)
give the principal-level inclusion at every such rank. The test
at the third prime still concerns only the last block of rows.

The rank program reads the pair $(i,y)$, where $y$ is the
original input. [Evaluation at a projected input](Lean/IPRADerivations/Foundations/GeneratedModels/Projection.lean)
allows the original estimates to be used at the value of $y$
without assuming that this value generates the model. Hence
[the tag can depend on the common cutoff](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingRankBounds.lean).
The [selected level theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftRankFamily.lean)
supplies these bounds from the certified level and the ordinary
source and cutoff hypotheses.

### Looking up finite-support points

Use a row index which pairs $D$ with a sequence of $D+1$
matrix codes. Read the matrix at $p$ for $p\le D$ and the
identity beyond $D$. Every point supplied by a program with
support through $D$ can be [tabulated in this format](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointCodes.lean).
The [comparison of two codes](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCodedComparison.lean)
agrees with the original rational transport test. In particular,
writing the same point with a larger support need not preserve
its code.

In a [stabilized list](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalClassLookup.lean)
the index of each valid input is in range even when its code is
larger than the list cutoff. For the [moving order](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingLookup.lean)
and the prescribed level, equality of these indices is equivalent
to the existence of one rational isometry satisfying the transport
conditions on the original two points.

### Reading class representatives along a lift

At stage $j$, choose the list at rank $U_j$ by the tag $U_j-1$.
The [rank calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingRankTuples.lean)
proves $1 \le U_j \le X^7$ and recovers the rank from this tag
for the two frames and their direct sum. Use the [actual list
length](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingClassSizes.lean)
$r_j$ as the radix. The [identity point](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointIdentity.lean)
is supported through zero, so every complete list is nonempty.
For $m$ stages the [number of tuples](Lean/IPRADerivations/Foundations/GeneratedModels/TupleBounds.lean)
therefore satisfies

$$1 \le \prod_{j<m} r_j \le (2^{X^{30}})^m.$$

The [binary programs](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverReaders.lean)
read a representative and its index from the same packed input.
At each stage of a valid tuple, [reading the index back](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverDigits.lean)
returns the digit. A raw point belongs to the same class exactly when
its index agrees with that digit. The [transport witness](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointTransport.lean)
then gives a single rational matrix whose changes of basis are integral
and satisfy the selected marks on the original points. The two support
bounds may differ. These are statements about choosing representatives.
Invariance of the weighted sum under that choice still requires proof.

### Trivial stabilizers at the ordinary marked level

Let $g$ be the local frame at a prime, $m=Uh$ the regular dimension
and $G$ the repeated trace metric. Suppose $\gamma$ fixes the point.
Write $Z=g^{-1}\gamma g$. The two full marks at $p$ and $q$
give a [regular integral quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMarkedQuotient.lean)
$W$ with $Z-I=AW$, where $A$ is the repeated principal factor.
Use the same [quotient formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFactorQuotient.lean)
$W=(B/(pq))(Z-I)$ at every prime. Away from $pq$ the denominator
is a unit. This argument allows the third prime to coincide with
either of the first two.

The [trace adjoint](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNormAdjoint.lean)
of $A$ is $B$ and $BA=pqI$. The [local norm identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitaryLocalFactor.lean)
applied to $(\gamma-I)g=gAW$ gives

$$\frac{\lVert\gamma-I\rVert_G^2}{pq}=\operatorname{tr}(W^\dagger W).$$

Both $W$ and its trace adjoint are integral in the regular order
at this prime. Thus the [global quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalStabilizerNorm.lean)
is integral at every prime. The [squared distance](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalUnitaryDistance.lean)
is at most $4m$, while the [progression modulus](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftNormGap.lean)
gives $4m\le X^{22}<pq$ for $U\le X^7$.
The [only possible quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalUnitaryGap.lean)
is zero, so $\gamma=I$.

A [trivial stabilizer](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMarkedStabilizer.lean)
means that two transports between the same points agree as rational matrices.
This gives the [composition law](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportCompositionLaw.lean)
$W(i,j)W(j,k)=W(i,k)$ for the computed transports. Use a common
support for the multiplication, then restrict to the support used by
the direct search on $i,k$. At the
[selected level](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftStabilizer.lean)
this removes the stabilizer multiplicity for rational points.
The action of a transport on the summand still has to be computed.

### From a class tuple to the sample tests

The [transport program](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointWitness.lean)
takes the two raw indices and the input used by the comparison.
Its [composition law at a computed rank](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftRankWitness.lean)
uses the freeness data at the original input. The rank tag and
the raw indices can use the enlarged generator.

Take the common parameter to be that generator. An observation
also carries a translate, a support index, the diagram data,
price scales and a packet. [Reading the parameter](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTupleInput.lean)
from the last slot preserves the tuple count and each adjacent
pair of digits by the [change of parameter laws](Lean/IPRADerivations/Foundations/TupleParameter.lean).
The [observations](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftObservationTests.lean)
then require one common class bound and one kernel test at each
translate and support index. The [packet conditions](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftRowTests.lean)
on coefficients and mass and the [label conditions](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLabelTests.lean)
on sources and auxiliary columns remain separate.

For the [settled price](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftFrameObservation.lean)
the number of lifts is exactly the near rank. Use the class lists
for either frame or their direct sum. Under the simultaneous cover
and rank bounds, the sample condition on either side is equivalent
to the individual tests above with the common class bound discharged.
This substitution specifies the radix field. It leaves the packet
and matrix programs and their estimates to be supplied.

### A representative with one prescribed component

Choose a rational prime ℓ and a row of the class table.
[Multiply on the left](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointTranslate.lean)
by the inverse γ of the component at ℓ. Keep the product up to a
cutoff covering the old support, ℓ, the principal modulus and the
code of γ. Put the identity beyond that cutoff. The
[local change](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGaugeChange.lean)
is the identity through the cutoff and γ at larger primes. There γ
is integral by the code bound. This proves the
[principal condition](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTranslateTransport.lean)
and gives a [successful comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGaugeTransport.lean)
with the original row, even when its code has unused entries.

The new row retains the [same index](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGaugeLookup.lean)
in a stable list. At a free level the
[search returns γ up to matrix equality](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalGaugeWitness.lean).
At a [computed rank of the lift](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftRankGauge.lean)
the support uses the product of the three level primes, while the
comparison keeps the original trace scale. One can therefore take
the component at ℓ to be the identity for a calculation at this
prime. Calculations at other primes must use the translated row or
account for the change of representative.

Each code admits a [single positive denominator](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointClearing.lean)
for its regular matrices at every prime. Multiples work as well.
The coefficient calculation still has to express the cleared blocks
in the basis used by the translation index and verify the conjugate
products there.

### Testing additional rows after one search

Only the two full marks enter the
[quotient of the displacement](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMarkedQuotient.lean)
and the [stabilizer proof](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalMarkedStabilizer.lean).
The third slot of the [two-prime test](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTwoFullMarks.lean)
repeats the first condition. The principal modulus remains the product
of the two primes. The [unique matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTransportCompositionLaw.lean)
for this coarser comparison is therefore the only possible matrix for
any refinement. For a further array of rows at any prime, the
[refined test](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalAdditionalRows.lean)
passes exactly when the two-prime test passes and the computed local
change fixes those rows.

The [ordinary application](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftFullMarks.lean)
retains the class bound at the coarser level and recovers the
intermediate comparison by testing the final block. The
[target](../../grh/Lean/grh/src/New/UpperBound/Objects/RowChain.lean)
also requires identity at the chosen places. At the twist places
it uses block upper triangular reductions and a character on their
diagonal blocks. Those conditions still require their own tests.

### Reading quadratic coordinates in a power basis

For a regular action with the quadratic factor last, each pair of
coordinates is the first column of a
[two by two matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticAction.lean).
The [block product](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticBlockProduct.lean)
respects rectangular multiplication. The
[reader](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticGridReader.lean)
takes the even columns of the expanded matrix. Commutation with the
companion determines the odd columns. A
[change on the other factor](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticBasisChange.lean)
preserves this property. After clearing denominators one can therefore
read the coefficients as signed integers before reducing at any prime.

For the leading factors, [tensor products](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCyclicReflection.lean)
preserve the identities that conjugation fixes the initial column and
reverses the shift. Multiplying an inverse column by its corresponding
[power matrix](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPowerMatrixComparison.lean)
gives the initial column. This determines the
[transport of the inverse columns](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicInverseTransport.lean)
from the forward transport, including when the inverse exponent lies
outside the chosen basis.

### From unit columns to modular inverse tests

A [single scale](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticClearing.lean)
clears all local blocks after the outer basis change. It is the
product of the two basis denominators and the denominator for the
finite support. Each [unit column](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticPointColumns.lean)
gives the entire [regular action](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicTargetGrid.lean).
Commutation with the power generator supplies columns at even indices.
Commutation with the quadratic companion supplies their partners.

For the inverse, [exchange the block indices](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticInverseBlocks.lean)
and apply the involution on both sides. On the unit column the
involution on the right fixes the unit. The one on the left computes
the [adjoint coefficients](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicAdjointColumn.lean).
Thus both matrices use the original reader. With clearing factor c, the
[product](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalQuadraticBasisMatrix.lean)
is c² times the identity. The [column tests](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicGridInverse.lean)
keep this factor on the diagonal. They require only a positive modulus,
including at primes dividing c.

### Computing the translation index from two ordinary points

The [binary, ternary and three prime factors](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryCyclotomicGenerator.lean)
give a specific generator and unit. The columns obtained by applying
its successive powers to the unit form a nonsingular matrix from
ascending powers to the tensor basis. For this comparison the
[generators at splitting primes](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBasePeriod.lean)
suffice. The [two regular actions](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryCyclotomicActions.lean)
keep the quadratic coordinate last. In ascending powers the
[involution](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryCyclotomicBasisChange.lean)
reverses powers and conjugates the adjacent quadratic coefficients.

At each prime the [reader and its adjoint](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBasisGrid.lean)
represent an inverse pair with their common clearing. For the
[two points](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPointFactors.lean)
put the target first and the source second. The two clearings can
differ. The [computed index](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxPointQuotient.lean)
is in range and recovers the regular actions at every prime power
of the working modulus.

For the [ordinary application](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryCyclotomicPointFactors.lean)
the discriminant parameter d has residue 9239 modulo 18480 and the
quadratic coefficient is (d+1)/4. These results identify an entry
of the translation list for a given pair of points. The weighted
packet identity still has to relate the resulting family of actions
to the sum over intermediate classes.

### Evaluating a translation at the selected discriminant

Use the [same two principal primes](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingTranslationLevel.lean)
as in the rank programs. Write M for their product, P for the conductor
and C for the product of the two clearing factors. The working modulus
is $2(CPM)^2$. It controls the support calculation and retains the
trace bit after division by the squared denominator.

For [two occupied addresses](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingTracePoints.lean)
the pairing table gives the exact bit b. With $D=d(CP)^2$ the
[positive and negative trace remainders](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxBinaryCharacter.lean)
modulo $2D$ both equal $Db$. At sufficient precision the two root
samples approximate the sign $(-1)^b$. The bit is independent of
which [listed translation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingTranslation.lean)
is used.

The [ordinary query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMovingTranslation.lean)
now supplies both calculations for [a pair of points and its computed entry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingTranslationInput.lean).
The support tests are obtained separately. Comparing the translated
columns also requires the row selectors to agree on the two inputs.

### Replacing the action by the indexed entry

For a mask that reads only [the row and the rank](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicDiagonalMod.lean),
the selected signs agree automatically. For a program with access to the
whole input the [operator comparison](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxOperatorCongruence.lean)
asks for equality of its mask values. On every prime power the two
[regular matrices](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxMovedCongruence.lean)
give congruent [two-sided actions](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicOperatorMod.lean).
Patch these at the working modulus and [compare their output columns](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticPatchedColumns.lean)
at the smaller support modulus $PCM^2$.

For an arbitrary column the [support tests](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxLocalComparison.lean)
are equivalent. Thus the [finite Fourier mean](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxTranslatedEstimate.lean)
of the representative estimates the original indicator with the
original error bound. For occupied pairs both [signed root samples](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceBoxBinarySamples.lean)
agree exactly at every precision. Equality of the two Fourier means
is unnecessary for these estimates.

The [computed entry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingRepresentativeList.lean)
depends on the two points and the arithmetic level. Both shell
addresses and both observation precisions remain free. In the
[projected query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRepresentative.lean)
the level can depend on the cutoff alone while the two points
can use the simultaneous class lists.

### Reading the two points of a lift step

For a tuple of length $m$, the [packed edge](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverEdges.lean)
at $j<m$ carries the two digits at $j$ and $j+1$. The current digit
selects the source. Each [retained row](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalClassEntries.lean)
passes its own comparison, so its code decodes to an isometric point
at the [tagged rank](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingRankEntries.lean).
This direction does not require stabilization.

The [target](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingEdgePoints.lean)
uses the successor digit if $j+1<m$. At $j+1=m$ that digit is
padding. The decoder uses a separately supplied point of the final
rank, as required by the [border restriction](../../grh/Lean/grh/src/New/Reduction/ThetaKernelExpansion.lean).

Adding [generator and observation data](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftLabelIndices.lean)
preserves the count, starting digit and packed edge. Thus the
[indexed translation comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryEdgeObservation.lean)
applies to the argument of the two matrix programs on every
in-range tuple. It requires validity of the supplied final point.
The numerical estimates for the matrix entries and their propagation
through the lift remain separate steps.

### Constructing the last point from a row class

The outer row index $i$ ranges over the [list at the last row rank](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingRowEntry.lean),
independently of the tuple. For a positive prefix the [size of the range](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBorderEdge.lean)
is positive and at most the common class bound. Write $A$ for that
representative, $r$ for the auxiliary rank and $m$ for the number of
steps. For any two isometric points $T,S$ of rank $r$, the final point is

$$
\operatorname{diag}\big(A\,\operatorname{diag}(TS,I_{5rm}),1\big).
$$

The [inner block](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingFirstBlock.lean)
uses the order of multiplication in the
[projector sum](../../grh/Lean/grh/src/New/Reduction/ThetaKernelExpansion.lean).
The [outer block](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingLastBorder.lean)
uses the equality of the final lift rank with the final row rank plus one.
Both formulas hold at every prime. The [product](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointProduct.lean)
extends each factor by the identity outside its own support.
The [extension](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointBorder.lean)
uses [orthogonal sums of regular isometries](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalIsometryDirectSum.lean).

The [observation comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryBorderObservation.lean)
now applies with this final point. To represent the
[first-block lift](../../grh/Lean/grh/src/New/UpperBound/Objects/RowChain.lean),
construct integral isometries $T,S$ with the prescribed reductions
at the chosen places and trivial reductions at the twist places.

### Two Cayley factors at every chosen place

Let $A$ be an invertible residue matrix of size $r$, lifted entrywise
to the rationals. Correcting an inverse modulo $p$ gives a rational
inverse integral at $p$. At either [principal prime](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftNormGap.lean)
we have $p>2r+1$. The [eigenvalue bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalEigenvalueCount.lean)
for $-A$ and $-I$ leaves a [scalar unit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalScalarUnit.lean)
$u$ such that both $A+uI$ and $uI+I$ are invertible modulo $p$.

For $Z=(B-D)(B+D)^{-1}$ the [quotient calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalCayleyQuotient.lean)
gives $(I+Z)(I-Z)^{-1}=BD^{-1}$. Apply it to $(A,uI)$ and
$(uI,I)$. The [two transforms](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLocalCayleyPair.lean)
multiply to $A$ even if $A+I$ is singular. Their
[product after reduction](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCayleyLift.lean)
recovers the input matrix code. The [tuple reader](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCayleyFactors.lean)
converts rows to the column order of the packed matrices.

For the [ordinary query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCayleyFactors.lean)
this applies to each place of every element of the
[orbit group](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMatrixOrbit.lean).
The matrices here live in the individual residue coordinates.
We lift these parameters one place at a time.

### An exact isometry for a single residue component

Write $S$ for a matrix in the regular representation, integral at $p$,
with $S^2\equiv S$ and $SS^\dagger\equiv0$ modulo $p$. For a small
regular parameter $X$, put $M=X\otimes S$. The
[patch](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalProjectorPatch.lean)
$I+(A-I)\otimes S$ takes inverse pairs to inverse pairs modulo $p$.
Apply it to $I\pm X$ and their inverses, then correct the two inverses
[over the rationals](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalProjectorCayley.lean).

The [adjoint calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalOrthogonalKron.lean)
gives $MM^\dagger\equiv0$. Thus $I\pm(M-M^\dagger)$ agrees modulo
$p$ with $(I\pm M)(I\mp M^\dagger)$. Both factors are local units
by [regularity of the adjoint](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalUnitAdjoints.lean).
After [correcting the inverses](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSplitCayley.lean)
again, the [Cayley transform](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCayleyKronSlot.lean)
of the skew difference is an exact isometry of the full rational trace
space, integral at $p$.

The [norm projectors](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNormProjector.lean)
separate the two conjugate factors using the inverse trace modulo the
norm. [Multiplying projectors](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSlotProduct.lean)
restricts this separation to one place. If $LS^\dagger\equiv0$, then
$W=I\otimes L$ [reads the skew parameter](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSlotSkew.lean)
as $X$ when $LS\equiv L$ and as zero when $LS\equiv0$.
[Passing through the inverse](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntertwiningAt.lean)
gives the [two actions](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSlotAction.lean)
of the isometry, the small transform and the identity respectively.
Once the two isometries at each prime are known, the
[two-prime program](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPointTwoPrimes.lean)
already gives the two points for the
[translated observation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTwoPrimes.lean)
and reads back each supplied matrix.

### One trace isometry per tuple

At a place with projector $S_i$, [multiply the two lifted factors](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSlotLift.lean)
in the order of the local factorization. On each selected row the
product acts by $A_i$, even if $I+A_i$ is singular modulo $p$.
Form the [ordered product](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSlotTable.lean)
over the entire tuple. It remains an [integral isometry at the prime](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLocalIsometryProduct.lean).

If $L S_i\equiv[i=j]L$ and $L S_i^\dagger\equiv0$ for every $i$,
the product before $j$ fixes $W=I\otimes L$. At $j$ we can multiply
this congruence by $A_j$ because $A_j$ is integral at $p$. The
[remaining factors](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOneFactorReading.lean)
again fix $W$. Thus the [same isometry](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSlotTableAction.lean)
$B$ satisfies $WB\equiv A_jW$ for every such row. For a
[tuple of invertible matrices](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueSlots.lean)
the reduction of $A_j$ recovers the requested column code.

Given projector families at the two principal primes, the
[ordinary query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySlotLifts.lean)
now assigns a point to each group element and a translated observation
to each pair.

### The projector families at the principal primes

For each selected prime $p$, the [progression modulus](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingLevelSplit.lean)
gives $p-1=hM$ with $h\geq1$ for the full conductor $M$.
Write $f=\varphi(M)$. The
[cyclic generator](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingSlotSelectors.lean)
supplies normalized rows $H_j$ for the $f$ unit labels. The
[selector](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiSlotSelector.lean)
$D_i$ is the complement of the shifted power at label $i$, tensored
with the identity on the two quadratic coordinates.

Let $P,Q$ be the matrices for the quadratic generator and its conjugate.
Then $PQ=QP=kI$, where $k$ is the product of the two principal primes.
[Extension of the order](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingTraceSum.lean)
preserves the scalar sum $P+Q=tI$. The
[trace inverse](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTraceUnit.lean)
$u$ modulo $k$ gives projectors $S_i=D_i(uQ)$ at either prime. For
every integral quadratic row $K$, set $L_j=(H_j\otimes K)Q$. Since
$L_jP\equiv0$, the [conjugate calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNormSelection.lean)
and the [label test](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiNormRead.lean)
give $L_j S_i\equiv[i=j]L_j$ and $L_j S_i^\dagger\equiv0$.
This works with either coordinate row, without choosing a quadratic root.

The [terminal certificate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSlotFamilies.lean)
supplies these families at the same two primes used by the group.
The [query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySlotFamilies.lean)
therefore constructs the auxiliary point from the group index alone,
and the translated observation from the row and the two group indices.

### The tuple action on the translated first block

The [uniform tests](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiNormTests.lean)
bind the label and the integral row in iPRA. This lets us use
[different quadratic rows](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySlotTests.lean)
at the two primes after substituting the query parameter.
At each prime write $B_g$ for the [actual component](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySlotReads.lean)
of the point of group index $g$. If $W_m=I_m\otimes L_j$, then
$W_m B_g\equiv A_{g,j}W_m$ modulo the prime. Here $A_{g,j}$ reduces
to the column code of the requested tuple entry.

For two indices $g,l$, let $v$ be their product in this order.
[Multiplication of the codes](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTupleLiftProduct.lean)
gives $W_m B_g B_l\equiv A_{v,j}W_m$. Adjoin $r$ identity coordinates
to the tuple action and the corresponding identity on the order
coordinates to the product. The [rectangular direct sum](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderReading.lean)
then gives the following action of the [translated first block](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySlotProduct.lean)
$V$ at the same two primes.

$$
 W_{m+r}V\equiv\operatorname{diag}(A_{v,j},I_r) W_{m+r}.
$$

The [square table of unit rows](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiSquareLookup.lean)
has an exact inverse integral at this prime. The
[tensor row test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTensorRowLookup.lean)
therefore compares actions from all the individual rows.

### Multiplication at the three marks

Let $B_g,B_l$ be the two auxiliary matrices at a principal prime and
let $B_v$ represent the product index. We can now
[remove the row tests](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiNormComparison.lean)
in the comparison between $B_g B_l$ and $B_v$. Take the two
coordinate rows for $K$ and all the unit labels. These are the rows
of the [square table tensored with an identity](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiTensorLookup.lean).
Move $Q$ from the tests onto each matrix and apply the
[repeated left inverse](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalReadRowLookup.lean).
Writing $F=I_m\otimes Q$, the [query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFactorAgreement.lean)
therefore gives
$$
 F B_g B_l \equiv F B_v .
$$

Since $B_v^{-1}$ is integral at the prime and commutes with $F$,
the [change of frame](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFactorStabilizer.lean)
$B_v^{-1}B_g B_l$ fixes the marked rows modulo the prime. This
applies at [both principal primes](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFactorStabilizer.lean).
The [field prime](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryDefectSupport.lean)
is strictly larger than either of them. Both points are the identity
there, so any final array of rows is fixed.

Thus at auxiliary rank the identity matrix
[sends the pointwise product to its assigned representative](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProductSend.lean)
for the three marks. At row index zero the [rank tag](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProductLevel.lean)
lies in the range of the class cover, and the mark program there
gives exactly these rows with the final array from the extra norm factor.

### Class indices of products at the auxiliary rank

The [product point](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProductPoint.lean)
is valid at the same rank as the assigned point. The
[rank comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingRankLookup.lean)
accepts these two codes by the transport above. In particular,
[the class index of the product](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProductClass.lean)
equals the class index read from the product of the finite group labels.

This equality holds for every search cutoff. For any candidate,
symmetry and transitivity on a prefix containing all three codes show
that the candidate matches one target exactly when it matches the
other. The [two searches](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverAgreement.lean)
therefore agree, even if both run out of candidates. Exhaustiveness
is still needed to read the result as a representative.

### Class indices at the final lift

Fix a valid last row with matrix $W$ and let $v$ be the product of
the two labels $g,l$. At each prime the computation compares
$$
 \operatorname{diag}\!\bigl(W\operatorname{diag}(B_v,I),I\bigr)
 \quad\text{and}\quad
 \operatorname{diag}\!\bigl(W\operatorname{diag}(B_gB_l,I),I\bigr).
$$
The [product program](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTwoPrimeProducts.lean)
pairs $B_v$ with the identity so that both products use the same
cutoff. This preserves the change of frame. The
[common left factor cancels](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCancelCommonFrame.lean),
and [adjoining identity blocks](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalBorderTransport.lean)
preserves the two principal congruences. The change at the field
prime remains the identity, so the final row test is valid even
though its array depends on the enlarged rank.

The [nested point code](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryDoubleBorder.lean)
is exactly the entry supplied to the observation. Its
[transport](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftTransport.lean)
is valid at the last lift tag. Consequently the two entries have
[the same matching candidates and lookup index](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftClass.lean)
for every search cutoff. This reduces the dependence on two group
inputs to their product for each fixed last row. It leaves open
the distribution of classes as the row and product vary.

### Reindexing the sum over the first factor

In the [projector sum](../../grh/Lean/grh/src/New/Reduction/ThetaKernelExpansion.lean)
the second label $s$ is fixed and the first label $t$ varies. Let $c(t,s)$
be the [lookup index](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftBody.lean)
at a fixed last row, and let $c_0(v)$ use the identity as the second point.
The [right translation](Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankRightTranslation.lean)
$t\mapsto ts$ permutes the group ranks. Since
[$c(t,s)=c_0(ts)$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRightTranslation.lean),
each index has the same number of occurrences for every $s$.

For a rational weight program $W$ the [weighted equality](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryWeightedProducts.lean)
at any parameter $a$ reads
$$
 \sum_t W(t,c(t,s),a)=\sum_v W(vs^{-1},c_0(v),a).
$$
The [inverse permutation](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalPermutationWeights.lean)
retains the original argument of the projector coefficient. These
identities at arbitrary cutoffs apply to weights factoring
through the displayed inputs. Identifying the actual kernel and
its dependence on representatives remains a separate step.

### Multiplicity at one last row

Take a list covering every lift with the identity in the second slot.
Fix the last row $j$. For
$c_0$ as above, let $S_j$ be its image and $h_j$ the number of inputs
giving the index at rank zero. The [lookup theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftRange.lean)
puts every index in the last lift list and proves that the representative
at that index matches the point.

If $c_0(t)=c_0(u)$, coverage supplies a transport between the two
points. After multiplying both on the right, the same transport still
works. The [new change of basis](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalCommonRightFrame.lean)
is the old one conjugated by the twice extended multiplier. At the
two principal primes the multiplier is integral and respects the mark.
It is the identity at the third prime. Hence
[$c_0(ts)=c_0(us)$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRightIndices.lean).
Right translation by $t^{-1}u$ therefore gives a
[bijection of fibers](Lean/IPRADerivations/Combinatorics/WeightedTests/MatrixRankFibers.lean)
at $t$ and $u$.

For the finite group $G$ of simultaneous ranks the
[counting identities](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftMultiplicity.lean)
are
$$
  |G|=h_j |S_j|,\qquad
  \#\{t\in G:c(t,s)=a\}=h_j\,\mathbf{1}_{S_j}(a).
$$
Both factors are positive. This does not assert that every class is
attained, that $h_j$ is independent of $j$, or that a projector weight
is constant on a fiber.

### Two last rows with a common lift index

Suppose $c_{j,0}(i)=c_{r,0}(l)$ for two last rows $j,r$ under this
coverage assumption. Their representatives may have different support bounds.
The [pair comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPairRight.lean)
pads each point with identities up to the joint bound. Thus
[common right multiplication](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftAgreement.lean)
gives $c_{j,0}(ik)=c_{r,0}(lk)$ for every $k$. As $k$ runs over the
group, both inputs run over the group exactly once. It follows that
[the counts agree at every index](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftOrbit.lean).
In particular the images of two rows are disjoint or equal, and
$h_j=h_r$ in the latter case.

Write $\delta=li^{-1}$. With any fixed second factor $s$,
$c_j(t,s)=c_r(\delta t,s)$. The [weighted formula](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftSymmetry.lean)
for a rational weight program is
$$
  \sum_v W(v,c_r(v,s),a)=\sum_t W(\delta t,c_j(t,s),a).
$$
The first argument of $W$ changes. Dropping this translation would
require an additional invariance property.

### Applying the marked projector to class values

Let $N$ be the order of the simultaneous group. The
[two primary tensor seeds](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryKernel.lean)
determine one [coefficient program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMarkedCoefficients.lean)
$\alpha$ independent of the choice of regular witness. Put
$P(s,v)=\alpha(s^{-1}v)$. For a table of rational class observations
$W$ and an additional parameter $a$, write $A_j(v,k)=W(c_{j,0}(v),k,a)$.
The [projection formula](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryClassProjection.lean) is
$$
   (P A_j)(s,k)=\sum_t \alpha(t)\,W(c_j(t,s),k,a).
$$
Indeed, [substitution of $v=ts$](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCentralProjection.lean)
uses $\alpha(s^{-1}ts)=\alpha(t)$. The matrix is symmetric and
idempotent. Both lifted radical sums
[annihilate the projected table](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProjectedCancellation.lean)
at every width from $1$ to $d-1$. These identities hold at every lookup cutoff.

Under the same coverage assumption, $c_{j,0}(i)=c_{r,0}(l)$ implies
[$(P A_j)(i,k)=(P A_r)(l,k)$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProjectedIndex.lean).
The [kernel comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelOrbit.lean)
uses invariance of the relative rank under simultaneous left translation.
This works even for a coefficient without conjugation invariance.

The projection formula uses $\alpha$ before the factor $N$. The marked
construction leaves the other slots unrestricted. Identifying its use in
the determinant argument still requires checking the conditions imposed
on all slots by the [source projector](../../grh/Lean/grh/src/New/UpperBound/Objects/LabelsAndIndexTypes.lean)
or proving the needed estimates for the marked construction directly.

### Scaled coefficients in the packet table

The marked kernel supplies the group column of the
[restricted packet](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalCoefficientColumn.lean).
For a symmetric idempotent $P$, the projection of a coordinate vector
has squared norm at most one, so
[each entry has absolute value at most one](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectionEntry.lean).
Reading row zero gives
[$|N\alpha(t)|\le N$](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelCoefficientBound.lean).
The [constant input](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalConstantTarget.lean)
stores the positive denominator and the integral numerator at each
embedding. Dividing at the label recovers $N\alpha(t)$ exactly.

The [table constructor](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalCoefficientTable.lean)
uses this column both with response lists and support weights in the
selected prefix and with direct matrices in the auxiliary suffix.
The [selected coefficient test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCoefficientMetric.lean)
is therefore discharged for every class and embedding.

For a shared list of translation weights $S$, the
[sum of absolute coordinates](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalCoefficientSupport.lean)
at label $i$ is independent of the class, the selected column and the
response matrices. The [row theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPacketRows.lean)
uses one bound on that sum at $i$, together with each translated response
test. The polynomial construction below supplies the mixed trace checks.
The choice of weights and response polynomials satisfying the
remaining estimates is open.

### Entries of the reference matrix from class observations

Fix a list $L$ of group inputs and class data $A_j$ for every source
column $j$. At row $h$ use the
[common lift program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftGrid.lean)
with the right factor $s=L[j]$. The
[response table](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryResponseLists.lean)
at $(h,j)$ stores the list $t\mapsto A_j[c_h(t,s)]$.
It [copies an entire row](Lean/IPRADerivations/Foundations/LabelRows.lean)
for each label, including repeated labels.

For embedding $i$ and coordinate $l$, let $V(v)$ denote the
[observation at class $v$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalClassResponses.lean).
In the selected prefix, $A_j[v]$ is a matrix. Multiply the value in
column $l$ of each support row by its weight in $S_{hj}$, then sum over
the support. In the auxiliary suffix, $A_j[v]$ is one row and $V(v)$
is the value of its entry at $l$. All values use the same embedding.

The [reference entry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPacketProjection.lean)
at class row $h$, coordinate $l$ and column $j$ has the two rational
coordinates of
$$
  \sum_t V(c_h(t,s))\, N\alpha(t)
    = N\sum_t \alpha(t)\, V(c_h(t,s)).
$$
The [coordinate calculation](Lean/IPRADerivations/Analysis/RationalArithmetic/Embeddings/RationalGaussianWeightedSum.lean)
moves the common scale outside both sums. For a valid group input,
each inner sum is the corresponding entry of the marked projection
at $s$. Given coverage of the identity lifts, the same program and parameter
give equal scaled sums whenever two rows reach the same lift class.
This proves the finite expansion for the constructed table
with arbitrary input observations. It leaves the choice and estimates
of those observations open.

### Precision for the marked coefficients

The [trace of the translated projector](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelCoefficientInteger.lean)
is $N\alpha(t)$ because each diagonal entry is $\alpha(t)$.
Translation is an integral permutation commuting with the projector.
Its trace on the image is integral, so the stored coefficient has
denominator one and absolute numerator at most $N$.

For an integer weight $a$, the sampled mixed moment is $a$ times
the corresponding pure moment. If the pure sample is within $1/E$
of its rounded value, $|a|D\le E$ and $D>2$, then
[rounding the mixed sample](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/IntegerHankelConstantTrace.lean)
recovers exactly $a$ times the rounded pure sample. Its error is
at most $1/D$. For a [rational constant](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalConstantSource.lean)
the stored denominator is separate, and $a$ is the numerator.

Thus $ND\le E$ and an image bound $H\ge N$ suffice for
[every marked coefficient](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMarkedSource.lean)
given the pure generator estimate at precision $E$ and $D>2$.
With the same coverage and valid column shifts, every translated
observation comes from the original list of lift classes.
The [joint source test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryClassSources.lean)
therefore requires the remaining input checks only on the common
support list and the original observations, before copying them.
This reduction applies to observations supplied on classes.
The [last point of the source chain](../../grh/Lean/grh/src/New/UpperBound/Objects/LiftChains.lean)
is the actual translated point. To apply the reduction there, justify
the transport to the representative or retain the full translated
response in the [general packet test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalPacketSources.lean).

### A uniform bound for auxiliary columns

Write $G$ for the group order and $N$ for the number of coordinates
before filling. At every embedding the [direct entry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDirectBound.lean)
is a sum of $G$ products. The common image bound $H$ on both
factors gives the entry bound $GH^2$ without using the translation
support. Each row of the filling matrix has $N$ entries of modulus
at most $K$. The resulting bound per filled entry is $NKGH^2$.

With $b$ rows in each of $c$ blocks, the
[stacked squared column norm](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianStackedBound.lean)
is at most
$$
  bc\,(NKGH^2)^2.
$$
One [numerical comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDirectGram.lean)
therefore covers the auxiliary suffix at every embedding. For columns
supported on just one block, the
[one-block estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisShortUpper.lean)
can avoid the factor $c$ when the required correspondence holds.

### Observing an actual translated point

The [translated source checks](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalTranslatedSources.lean)
allow a response for each row, column and group element. They
place no invariance requirement on the final point. If the $X$
support weights have a separate image bound $B\le H$, then
[their total coordinate mass](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalCoefficientMass.lean)
is at most $2XB$. A bound $2XB\le 2^Y$ suffices at every embedding
for the allotted mass with logarithmic parameter $Y$.
The [same generator samples](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalCoefficientPrecision.lean)
at precision $E\ge GD$ supply both the stronger pure estimate
and the generator check at $D$. For the auxiliary columns the
[short allowance check](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDirectHeight.lean)
uses the scale times the binary length of the squared norm bound above.

The [path matrix](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalClassPaths.lean)
for a single translate is the filling matrix times the transpose
of that response evaluated at the embedding. This is an equality of
the matrix codes. The [observation test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalTranslatedTests.lean)
can use this formula while the jet and branching programs still have
access to the entire packet.

Use [one rational matrix](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSingleJet.lean)
at each step for both the recurrence and its growth estimate.
Their difference is identically zero. This discharges the local
error bounds and leaves the [quoted growth comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSingleRate.lean)
only on the vector reaching each step. The
[response theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalSingleResponse.lean)
reads the tuple count at the original parameter and uses the
positivity of the rate denominators. The initial energy bound,
growth, branching and final approximation with its error allowance
remain to be proved for concrete matrix programs.

### Rank loss from repeated columns

For a rational matrix $W$ with $k$ columns, suppose every column
comes with $N$ distinct positions in $W$ where its value is repeated.
Then $N\operatorname{rank}(W)\le k$. The
[selected columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSelectedColumnSeparation.lean)
have a left inverse, so the positions attached to different selected
columns are disjoint. Mapping a selected position and a copy number to
their column index gives the
[bounded injection](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFreeColumnRank.lean).
This argument also works for a free action on the column indices
that preserves their values. Applying the bound to a subspace of
unwanted translates still requires the specific copying maps and a
count of their distinct images.

### Matrix tests and the initial column

A [Gram inequality](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOperatorEnergy.lean)
$A^\top G A\le q H$ pulls back along any incoming matrix $V$.
For the [realification of a Gaussian matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianOperatorEnergy.lean)
with identity metrics, taking traces and cancelling the factor of two
gives $\|AV\|^2\le q\|V\|^2$. The
[response test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftOperator.lean)
uses this estimate at each jet and also for the restriction applied to
the sum of the last vectors. The initial test runs over the possible
first digits. Bounds for the concrete matrices and comparison with the
filled final response are still required.

The initial vector can carry the cost of the integral source.
If its squared norm has logarithmic bound $C/D$, add $C$ once
to the diagram numerator before choosing the column rate. At the
scale $J$ the [initial allowance](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftCredit.lean)
becomes $J x^{68}+\lfloor JC/D\rfloor$. The first term covers the rounding
loss. The floor inequality in the other direction recovers the original
diagram sum for the jets. The
[cyclic column estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftCyclicInput.lean)
uses this conversion with the thirteen units already assigned to the
source. Applying it to a particular starting vector requires comparison
with the corresponding column of the short integral frame.

### The two ordinary translated tables

With $X$ the cutoff and $G$ the order of the simultaneous matrix
group, the [computed size bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProjectionSize.lean)
gives $G\le 2^{X^{25}}$. The number $c$ of final row classes is at
most $2^{X^{30}}$, hence $cG^4\le 2^{X^{31}}\le 2^{X^{99}}$.
These are the original group and list used by the
[packet construction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTranslatedTable.lean).
The [one-sided observation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySideLabels.lean)
reads the tuple labels from those same lists. For a single rational
jet at each step, [the two positivity checks](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySingleJet.lean)
need only nonempty lists at rank zero and along the tuple.
The [joint sample](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTranslatedSamples.lean)
requires one generator estimate at the stronger precision. Its gap
parameter makes the working precision strictly greater than two.

Each contiguous block of a rational source column inherits the
[column bound after Gaussian embedding](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalEmbeddedColumnEnergy.lean).
Given the two observations with a paid price, choose the covolume
allowance from the selected column rate and the projection cost.
The [norm theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftObservedNorms.lean)
then yields the generator Hankel rank and the norm bounds for the
Gram determinant and the two unit multipliers. Full rank of the
corrected multiplication matrix is a separate requirement.

The determinant comparison also admits constraints on the unmarked
slots. For a stable ambient matrix $A$ and stable idempotent mark $C$,
the local complement $I-C$ has the same product with $A$ and $A-C$.
The [tensor test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTensorComplementTest.lean)
therefore annihilates the difference of the two tensor powers.
The [two-prime comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMarkedDeterminant.lean)
allows independent ambient matrices at the two primes, shared between
the two actions. The trace test uses the original marked packet and the
rank of the new span. It remains to construct suitable ambient spaces,
prove their ranks and verify the trace comparison.

### Initial vectors in repeated class lists

Let $Y$ have $Lcb$ rows, with $c$ initial classes, $L$ copies of
each class and $b$ coordinates per copy. A
[column segment](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftStartColumn.lean)
of length $b$ is embedded into the Gaussian coordinates of the jet.
For class $g<c$ and copy $u<L$, its
[row offset](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftReadoutSegment.lean)
is $(Lg+u)b$. The entire segment lies inside the column.
The [observation decoder](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftColumnAddress.lean)
applies a selection rule to the output index $j$, allowing several
translated columns to use the same source. The initial digit selects
both $g$ and $u$. The [source program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftClassSource.lean)
therefore inherits the column cap independently of the observation's
support index. Identifying the initial width, the correct selections
and the coordinate embedding remains necessary for the application.

### Removing a family of translates

For a tuple group of order $m$ and rational function $c$, form the
[table](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleOrbitTable.lean)
$O_{i,(x,y)}=c(x^{-1}iy)$. Suppose $r$ distinct right periods $h$
and $s$ distinct conjugations by $n$ preserve $c$.
The [change of variables](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleOrbitMotion.lean)
$(x,y)\mapsto(xn,yhn)$ gives the
[same column](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleOrbitStabilizer.lean)
at $rs$ [distinct positions](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleOrbitPositions.lean).
Hence the [span projector](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleOrbitRank.lean)
$P$ satisfies $rs\,\mathrm{rank}(P)\le m^2$.
The [complement](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleOrbitComplement.lean)
$A=I-P$ is stable under both translations, and
$mrs\le rs\,\mathrm{rank}(A)+m^2$. For a subgroup indicator the subgroup
supplies the right periods and its normalizer supplies conjugations.
To use this bound for a particular family of forbidden averages one
still needs the two enumerations, their sizes and the required relations
with the marked columns.

### Passing from frame coordinates to a full operator

Suppose $F$ and $G$ are rational input and output frames,
$F^\top F$ is nonsingular and $q\ge0$. For a rational matrix $T$
satisfying $T^\top(G^\top G)T\le q F^\top F$, the
[rational extension](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOperatorExtension.lean)
sets
\[
 A=GT(F^\top F)^{-1}F^\top .
\]
Then $AF=GT$ and $A^\top A\le qI$. The orthogonal projection
onto the columns of $F$ controls the norm of the coordinate map.
The [Gaussian extension](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianOperatorExtension.lean)
uses the same rational reader on real and imaginary coordinates.
It gives exact table equality on the input frame and the required
squared gain for arbitrary inputs to the jet. The estimate for $T$
in the intrinsic metrics must still be proved.

### Which column starts a selected lift

The [greedy selector](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGreedyColumnSelection.lean)
finds the stage at which a given column was added. Reading the
recorded absorption index at that stage gives a source slot, even if
later stages appended no columns. For the
[orbit witness](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexColumnAddress.lean)
this recovers the translation and slot from the output column index.
With the unit lists, [factoring the candidate pool](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexPoolSource.lean)
identifies its input as a particular column of the whole family of
scalar differences. A spanning result for the pivots alone would
only give a linear combination.

The [entire readout](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisAllColumns.lean)
is integral and obeys the squared cap $4^f\,\mathrm{sourceBound}$,
which [increases with the parameters](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisSourceComparison.lean)
at fixed place count $f$ and positive upper base.
For an initial width equal to the retained filling count, the
[initial vector](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftAllColumns.lean)
uses that same cap for any valid class and scalar residue.
Matching the first tuple digit to a class and residue, and proving
the formula for its image through the actual jet matrices, remain
separate steps.

### Operator bounds for quadrature sums

For $A_i$ of size $m$ by $k$, suppose $A_i^\top G A_i\le R r_i^2 H$
with $R,r_i\ge 0$ and $\sum_i r_i\le K$. The
[quadratic form inequality](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMetricTriangle.lean)
adds two radii using Cauchy–Schwarz, so the common factor $R$
can remain outside the square.
The [sum bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMetricSumBound.lean)
gives $(\sum_i A_i)^\top G(\sum_i A_i)\le RK^2H$ for a positive
definite output metric and a positive semidefinite input metric.
There is also a [weighted square matrix version](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedOperatorBound.lean).
Realification of the
[Gaussian sum](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixSum.lean)
gives the same sum of the rectangular real matrices. Thus the
[squared operator gain](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixSumGain.lean)
is at most $RK^2$ with identity metrics, independently of the
number of coordinates. Applying this to a particular quadrature
requires a local bound for each sample and an estimate of the
sum of its radii including the common quadrature weight.

### The size of the integral branching coefficient

Write $f$ for the place count, $n$ for the final rank and $r$ for
the auxiliary rank. The [tall part of the diagram](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchBoxes.lean)
contains at most $L=f n^2(2r^8)$ boxes. At the cofinal parameters,
the three factors are at most $x^{12}$, $x^{13}$ and $x^{41}$.
The [self power estimate](Lean/IPRADerivations/Foundations/DyadicSelfPower.lean)
therefore gives $((L^L)^3)^2\le 2^{x^{68}}$.
The [restriction estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchCost.lean)
includes this cost in the logarithmic allowance for the last map.
The operator estimate for the integral branching matrix and the
signed scalar contribution from the exceptional prime are still required.

**Counting row labels in a diagonal minor.** Each retained filling
selects distinct rows in each column. For a chosen prefix of each column,
let μᵢ count occurrences of row i and λᵢ count prefixes reaching the i-th
row when packed from the top. The [decoded incidence matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingOccupancy.lean)
has total occupancy equal to the sum of the prefix heights and satisfies
∏ μᵢ! ≤ ∏ λᵢ!. The [binary matrix estimate](Lean/IPRADerivations/Combinatorics/OccupancyMajorization.lean)
bounds the sum of the excesses above each positive threshold, and
[truncating the factorials](Lean/IPRADerivations/Combinatorics/FactorialMajorization.lean)
turns those bounds into a product comparison. This needs no ordering of
the columns or of the multiplicities.

**Gram matrices and diagonal weights.** The [adjoint identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingAdjoint.lean)
expresses the full Gram matrix on the retained list by applying the filling
operator to the individual Gram matrices. For natural row weights sᵢ
and E selected cells, the [monomial estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingMonomial.lean)
gives E! ∏ sᵢ^μᵢ ≤ (∏ λᵢ!) (∑ sᵢ)^E, uniformly in the retained
index. The [underlying multinomial inequality](Lean/IPRADerivations/Combinatorics/Multinomial/MonomialBound.lean)
allows independent parameters for the weights and the filling.

**Paying for the input and the period.** The [selected source vector](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSelectedRate.lean)
uses the recorded short column. Its size, height and box count must fit
the cofinal rank, conductor times twist, and initial excess. Charging the
[cyclic input](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftCharged.lean)
once costs thirteen of the twenty units already reserved. Increasing
the period by δ = 32 E ⌈F/x⁶⌉ at every box adds exactly [the number
of boxes times δ](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPeriod.lean).
The [adjusted price](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftAdjusted.lean)
uses at most four more units while x⁶ δ ≥ 32 EF. The
[translated table theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTranslatedLift.lean)
uses the cyclic input price and still requires the matrix and approximation
tests on both sides.

**A matrix estimate on the signed grid.** At every node let A/B be
a [nonnegative scalar radius](Lean/IPRADerivations/Analysis/Integration/Gaussian/Bounds/GaussianMatrixRows.lean)
under the radial majorant. If the squared gain of that node's matrix
is at most R(A/B)² for the same R ≥ 0 throughout, the
[normalized quadrature](Lean/IPRADerivations/Analysis/Integration/Gaussian/Bounds/GaussianMatrixObservation.lean)
has squared gain at most R(H^J + 2⁻ᵏ)². The
[rectangular sum estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixSumRadius.lean)
retains the common density and mesh factor, including a possible
zero value. The local estimate for the filling action is given below.
Identifying the computed matrix with the intended jet remains open.

**A rational rotation on two columns.** Let p be the real part of
their inner product and h the difference of their squared lengths.
The [computed rotation](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalJacobiRotation.lean)
uses the rational circle parameter p/(4h) for p² ≤ h² with p ≠ 0,
and the pair (3/5, ±4/5) otherwise. For |p| > 1/Q, the
[two-column step](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianJacobiGain.lean)
preserves the sum of squared lengths, leaves all other columns unchanged,
reduces |p| by at least half and increases the sum of fourth powers
by more than 1/Q². The [scalar ring](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalScalarRing.lean)
is a quotient by provable rational equality. Its ring calculations
therefore give derivations in the original iPRA context.

**Rational diagonal entries.** On diagonal inputs the
[filling operator](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingDiagonal.lean)
is diagonal. Its i-th entry multiplies the entries selected by the
decoded filling at i. The [rational monomial estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteProducts/Estimates/RationalMonomialBound.lean)
clears a common denominator for all row weights. Applied to the
[occupancies of that filling](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRationalMonomial.lean),
it gives E! ∏ rᵢ^μᵢ ≤ (∏ λᵢ!) T^E whenever the rᵢ are nonnegative
and sum to at most T. This applies in particular to squared Gaussian
moduli at arbitrary rational arguments.

**Choosing the real or imaginary pivot.** When the imaginary part has
larger square, [multiply one column by i](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianJacobiPhase.lean).
The real rotation then sees the larger component. A
[two-term change of a sum](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTwoColumnSum.lean)
gives the [whole-matrix estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianJacobiPotential.lean).
The total squared norm is fixed, while each selected off-diagonal
Gram entry with squared modulus above 2/Q² yields an increase greater
than 1/Q² in the sum of squares of the diagonal entries.

**A finite Jacobi procedure.** Write S for the total squared norm
and Φ for the initial sum of squared diagonal entries of the Gram
matrix. The [iteration budget](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianJacobiBound.lean)
is ⌊Q²(S² − Φ)⌋ + 1. Each active step spends more than 1/Q² of the
remaining difference. Once the search finds no pivot the state
stays fixed. The [computed representative](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianJacobiDiagonal.lean)
therefore has the same S and every off-diagonal Gram entry has
squared modulus at most 2/Q². The output includes a trace of all
the intervening steps.

**From groups of columns to monomials.** Assign each column to a
group and use the same row weights within that group. The
[grouped product](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteProducts/GaussianGroupedProduct.lean)
splits a diagonal entry into one factor per group. For each factor
take the column's full height within the group and zero outside it.
The [prefix formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingGroupedProduct.lean)
then uses the actual occupancies of the chosen rows as exponents.
This gives [factorial bounds for the group](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingPrefixBound.lean)
both for squared moduli and for nonnegative real weights embedded as
Gaussian rationals.

**Removing the error at finite precision.** The
[Jacobi representative](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianJacobiGram.lean)
retains every row Gram entry. Its column Gram matrix has the
column energies on the diagonal and small off-diagonal entries.
For nearby inputs, [determinant sensitivity](Lean/IPRADerivations/Analysis/Polynomials/RootFinding/Characteristic/GaussianSensitivityOrder.lean)
and the [product estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteProducts/Estimates/GaussianRationalProductVariation.lean)
give an explicit bound on the change in each
[filling entry](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingVariation.lean).
To remove an additive error of the form (C/Q)H from a
[matrix inequality](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalLoewnerPrecision.lean),
first fix the test vector. Then choose Q large enough that the
weighted error is smaller than the least possible positive difference
between the [two rational values](Lean/IPRADerivations/Analysis/RationalArithmetic/OrderBounds/RationalErrorRemoval.lean)
at that vector. This step uses no limit operation.

**Returning to the original operator.** A nonnegative bound on
the squared gain also holds for the [transpose](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowGramGain.lean).
Consequently, equal [row Gram matrices](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRowGramGain.lean)
give the same bounds, even if the two matrices have different numbers
of columns. The [filling action](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRowGram.lean)
respects row Gram matrices. This lets us work with the
[Jacobi representatives](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingJacobi.lean)
without constructing the product of all the rotations. At dimension m,
entry errors at most P/Q increase the
[quadratic form bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixEntryComparison.lean)
by at most (1 + 2mP)/Q, via the
[Hilbert–Schmidt estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalHilbertSchmidtLoewner.lean).

**Uniform exponential estimates.** For degree D ≤ K, an observation
of the exponential sum through K gives a
[cleared power bound](Lean/IPRADerivations/Analysis/Exponential/PositiveAxis/FiniteEstimates/GaussianMonomialExponentialBound.lean)
with factor D!. The [mass estimate](Lean/IPRADerivations/Analysis/Exponential/PositiveAxis/FiniteEstimates/GaussianMonomialMassBound.lean)
uses one observation at 2LR/H for all admissible rows. The two
estimates need only the finite exponential and multinomial libraries.

**An exact operator estimate from scalar tests.** For each group
take one Jacobi representative and form the list of its column
energies, padded with zeros. The [diagonal comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingEnergyOrder.lean)
only requires an upper bound R ≥ 0 on the product selected by each
retained filling. The [original total energy](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingCap.lean)
controls all entries uniformly in the precision Q. Thus the
[entrywise error](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingGramApproximation.lean)
contributes at most C/Q for a single C. The
[exact gain theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingComparison.lean)
then gives squared gain at most R. In a [single group](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingGroupEnergy.lean)
the scalar factor is nonnegative and is bounded by F T^D / D!,
where T bounds the original input energy, D counts the selected cells
and F is the product of the row factorials.

**The grouped filling estimate.** Let the j-th input matrix have
total squared entry norm at most Tⱼ. If its columns account for Dⱼ
cells and the product of its row factorials is Fⱼ, the
[squared gain of the whole operator](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingGain.lean)
is at most ∏ⱼ (Fⱼ Tⱼ^Dⱼ / Dⱼ!). The hypotheses concern the
original inputs and the assignment of columns to groups. The
[product estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteProducts/Estimates/RationalFactorialMonomial.lean)
bounds this by (∏ⱼ Fⱼ) (∑ⱼ Tⱼ)^D / D! with
[D equal to the number of diagram cells](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingGroupSize.lean).
The [resulting weight](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingEnergyWeight.lean)
retains all factorials without a factor for the number of fillings.

**One finite exponential for the operator.** Suppose the sum of
the group energies is at most X/Q and choose a positive scale C/Z.
A [finite exponential observation](Lean/IPRADerivations/Analysis/Exponential/PositiveAxis/FiniteEstimates/RationalPowerExponentialBound.lean)
through degree K ≥ D at any argument at least XZ/(QC) bounds the
[whole factorial weight](Lean/IPRADerivations/Analysis/Exponential/PositiveAxis/FiniteEstimates/RationalFactorialExponentialBound.lean).
If the observation is bounded by P/B, the
[filling operator](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingExponential.lean)
has squared gain at most (∏ⱼ Fⱼ) (C/Z)^D P/B. This estimate applies
to the actual finite partial sum, so a single scalar bound suffices
for all input vectors.

**Finite normalization of the matrix.** Write Sₖ for the exponential
series through degree K. For x ≥ 0 the [finite product comparison](Lean/IPRADerivations/Analysis/Exponential/PositiveAxis/FiniteEstimates/GaussianExponentialSumBound.lean)
gives Sₖ(2x) ≤ Sₖ(x)². The [exact fraction](Lean/IPRADerivations/Analysis/Exponential/PositiveAxis/NamedValues/GaussianFiniteExponentialLower.lean)
for Sₖ(x) is at least one. If twice x dominates the scaled mass,
multiplying by (a/b)/Sₖ(x) therefore leaves the
[squared gain](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingNormalized.lean)
bounded by the row factorial coefficient times the degree scale
and (a/b)². For H = 2(L+1) take x = LR/(HQ) and use a
[lower dyadic cut](Lean/IPRADerivations/Analysis/Euler/Integration/Decay/GaussianEulerDecayLowerCut.lean)
of exp(−R/(HQ)) for a/b. The
[product of the two exact decay names](Lean/IPRADerivations/Analysis/Euler/Integration/Decay/GaussianRadialSplit.lean)
is equivalent to exp(−R/(2Q)).

**The source test for a translated table.** A positive source width
forces both the class count and the repetition count to be positive.
[Reducing the two selectors](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadIndexSourceCodes.lean)
modulo these counts handles every initial digit and preserves
selectors already in range. The initial width is the source width.
All later widths are unchanged. The
[framed table test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySelectedStart.lean)
uses the selected column bound at the adjusted price. The
[paired lift](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTranslatedLift.lean)
accepts any price satisfying the payment condition. Both tables
still need bounds on their step matrices, projection and response
approximation.

**One degree for gain and accuracy.** For a list of square matrices
of varying dimensions, [concatenating the entries](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingCoordinates.lean)
preserves total squared mass. A mass at most (T/U)(S/Q) suffices
for the [radial gain estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRadial.lean)
at scale (1 + 1/L)T/U. Use the larger of the diagram degree and the
[finite reciprocal cutoff](Lean/IPRADerivations/Analysis/Euler/Integration/Decay/GaussianFiniteExponentialReciprocal.lean).
At this degree the [same scalar multiplier](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingDampingRate.lean)
approximates exp(−S/(2Q)) to 2⁻ᵖ, with the usual additional
allowance for evaluating the target name. The two rational factors
each use [two extra precision bits](Lean/IPRADerivations/Analysis/Euler/Integration/Decay/GaussianEulerProductCut.lean).

**From the signed points to a weighted matrix.** An in-range
[right inverse](Lean/IPRADerivations/Combinatorics/WeightedTests/PermutationInverse.lean)
suffices for the permutation of the complex coordinates. After
conjugation and scaling by v/B, [splitting into group matrices](Lean/IPRADerivations/Analysis/Integration/Gaussian/Fillings/GaussianFillingCoordinateEnergy.lean)
preserves the squared radius times |v/B|². If |v/B|² ≤ T/U, the
[local tests](Lean/IPRADerivations/Analysis/Integration/Gaussian/Fillings/GaussianFillingNodeGrid.lean)
hold at every word. With J complex coordinates, H = 2(L+1), diagram
degree e and row factorial product F, the [normalized sum](Lean/IPRADerivations/Analysis/Integration/Gaussian/Fillings/GaussianFillingGridBound.lean)
has squared gain at most F ((T/U)(1+1/L))ᵉ (Hᴶ + 2⁻ᵏ)².
A [varying complex coefficient](Lean/IPRADerivations/Analysis/Integration/Gaussian/Fillings/GaussianFillingWeightedGrid.lean)
of squared modulus at most P/Q adds a single factor P/Q. The theorem
returns the numerator and denominator separately.

The [edge price](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftOperatorPrice.lean)
allows the diagram term divided by its denominator plus 2W⁵⁰.
A logarithmic estimate at this price suffices for the matrix inequality
in the translated response. It remains to identify the coefficient and
map with the intended translated jet, handle its changing ranks, and
pay for the factorials and the other factors at that price.

**Independence of the Gaussian estimates.** The signed integration
lemmas use the [two Gamma identities](Lean/IPRADerivations/Analysis/Gamma/HalfInteger/SquareRoots/GaussianGammaHalfSqrtPiSquare.lean)
for Γ(½) and Γ(½)². They need no theta transformation or character
data. The native square and π at observation p differ by at most
2 · 2⁻ᵖ.

**One quoted edge.** The [profile calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateDiagramProfile.lean)
checks the factorial product and the degree in the signed grid
formula against the [three classes of places](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateDiagramEdge.lean)
at that lift. Take r = x⁶. The [logarithm of (r+1)/r](Lean/IPRADerivations/Analysis/Logarithm/PositiveAxis/Bounds/RationalLogarithmPowerOffset.lean)
is at most 1/r, so this correction uses [one of the 32 rounded units](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftGridPrice.lean)
per box. The [coordinate count](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingCoordinateCount.lean)
and the [rank bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftGridRoom.lean)
pay for the factorial rounding and the normalized mass with x⁵⁰.
The coefficient's squared modulus has another x⁵⁰.

The [resulting quote](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftGridObservation.lean)
applies directly to a weighted square filling matrix with these
profiles, a bound on the conjugating scalar and a priced uniform
bound on the coefficients. It leaves the construction of those
inputs, the change of rank and the identification with the translated
jet. The [grid parameters](Lean/IPRADerivations/Analysis/Integration/Gaussian/Bounds/GaussianMatrixObservation.lean)
are shared by the scalar and matrix observations.

**Computing the columns.** The [row programs](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateDiagramShape.lean)
are nonincreasing on the source rank and bounded by 2xb. Use that
many slots per place. [Transposition in a rectangle](Lean/IPRADerivations/Combinatorics/OccupancyTranspose.lean)
constructs the column heights and recovers the desired row lengths,
including empty rows and columns. [Three blocks of places](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateDiagramBlocks.lean)
then give the prescribed profiles. Increasing the ambient dimension
to the target rank [preserves the factorial product](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRowFactorStable.lean)
because the extra rows all have length zero.

The [square edge matrix](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftGridDiagram.lean)
now has a computed diagram, assignment and group dimensions. Its
quoted gain still requires a finite permutation, a bound on the
conjugating scalar and a uniform bound on the coefficients at the
signed nodes, including the two logarithmic estimates.

**Embedding the old fillings.** When each block acquires B full
columns, [extend each filling](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingExtension.lean)
by using the initial increasing selector on those columns. Shift
the old selectors by B. Only empty columns can fall outside the
rectangle. Two distinct source fillings differ at an entry in a
nonempty column, so their extensions still differ. The product of
identity minors is therefore the Kronecker delta on the **source**
indices, regardless of the order used by the target enumeration.

The [Gram matrix of this embedding](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingEmbedding.lean)
is the identity. Multiplying a square action on the right by this
embedding preserves its upper gain bound. The [rectangular product](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingEmbeddedAction.lean)
can also be read off by evaluating the action on the extended
fillings directly. Both statements allow B = 0 and growing ambient
dimension, as needed for the first lift.

**Restricting before summing.** The same embedding works at every
signed word. A [weighted matrix sum](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixSumRight.lean)
commutes with this fixed right factor. The common normalization
then gives equality of the two [rectangular samples](Lean/IPRADerivations/Analysis/Integration/Gaussian/Fillings/GaussianFillingRestrictedGrid.lean)
as table codes. This lets the gain argument use the square action
while the entry calculation uses only the extended source fillings.
The grid still has the square number of coordinates per place.

**Reading dimensions and budgeting the samples.** The
[dimension program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftDiagramProgram.lean)
reads the row data shared by the three blocks and adds their counts.
At level j it uses the previous shape (index j minus one, truncated
at zero) in the current dimension. A [permutation of the places](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBlockPermutation.lean)
carries entire square blocks and leaves each matrix entry at the
same row and column within the new block.

For the [complex coefficient](Lean/IPRADerivations/Analysis/Integration/Gaussian/Bounds/GaussianGridWeightCap.lean),
a pointwise modulus at most $3^K+1$ with $K\le 4x^{49}$ suffices
for both tests when $x\ge 18$. The extra unit allows an absolute
sampling error. The argument uses the dyadic cap $2^{1+8x^{49}}$,
whose square is at most $2^{x^{50}}$. Proving the modulus bound
for the actual translated vacuum remains open.

**One transition program.** At level zero take the initial diagram
in the original dimension and add no columns. At a positive level
the input equals the preceding output and the row increment
[prepends full columns](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRateDiagramIncrement.lean).
In both cases the [computed embedding](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftEdgeCoordinates.lean)
has identity Gram matrix. The [transition](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftGridTransition.lean)
therefore has the same quoted gain bound as the square operator.

The [signed sample program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSampleProgram.lean)
reads the diagram data from the very observation used for the
price. For each edge a control program supplies the sampling
parameters. The [matrix estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftProgramQuote.lean)
uses the width and matrix functions of the lift program itself.
This gives the first inequality in the operator test whenever the
control readout and local grid tests hold.

The first field of the grid parameter is the scalar numerator.
The second can hold both place tables and the block width. The
[place tests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPlaceCoordinates.lean)
take a permutation on the places, a scalar bound with its logarithmic
estimate and a bound on every sample. Write $N$ for the target rank,
$q$ for the conductor and $C$ for the constant in the vacuum estimate.
Keeping the bound on the square of the number of lifts gives
$N^2\le x^{12}$. Since $q\le x^{12}$ too, $C\le x$ gives
$C(qN^2+1)^2\le4x^{49}$, within the preceding allowance.

It remains to realize these controls at the conjugated data, prove
the pointwise vacuum estimate and compare the rectangular sample
with the translated response. In particular the extra coordinates
in the square grid still need to be integrated out.

**Computing the scalar.** At precision $k$ advance the π and
center samples by $k$ beyond their respective starting indices. Write
$p_i/q_i$ for the resulting sample of π and $c/G$ for the signed
center with $G=2^j$ at the new center index $j$. Let $I$ be the
principal product, $D$ the discriminant input and $E$ twice the
place count. The [one-box estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftScalarPeriod.lean)
bounds the logarithm of $U/Y$ for $U=(I q_i)^E D$ and $Y=(2p_i)^E$.

Choose a [rational radius](Lean/IPRADerivations/Analysis/Logarithm/PositiveAxis/Bounds/RationalWeightedRadius.lean)
$a/b$ using the reciprocal exponential ceiling at exponent $2E$.
The [two bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftScalarQuote.lean)
for $Z=(a/b)^{2E}Y/U$ give

$$
E(G+c)-4\le G\log Z\le E(G+c).
$$

Combining the upper estimate with the cost of $U/Y$ cancels the
period factor. The [rounding calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftScalarBudget.lean)
uses at most four of the 31 reserved units. Multiplying by a
[normalized rational direction](Lean/IPRADerivations/Analysis/RationalArithmetic/Directions/GaussianRationalPolarSample.lean)
preserves the squared radius exactly, for every input.

The [program bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftComputedScalar.lean)
uses this scalar. It [composes](Lean/IPRADerivations/Foundations/PermutationComposition.lean)
the change from diagram order to increasing residue order with
[multiplication by a unit](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/UnitLabelPermutation.lean).
One valid residue index determines both the unit and its inverse.
What remains here is to identify the
direction and radius with the conjugated scalar to the required
accuracy and prove the pointwise vacuum bound.

**Matching the place order.** Start from the
[increasing list of reduced residues](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/PrimitiveResidues.lean).
[Separate](Lean/IPRADerivations/Foundations/FilteredPermutation.lean)
the units congruent to one modulo the base modulus. Keeping that
[prefix fixed](Lean/IPRADerivations/Foundations/PermutationPrefix.lean),
[split the remainder](Lean/IPRADerivations/Foundations/FilteredThreeGroups.lean)
by membership in the selected list. The construction also works
when a group is empty. Both directions of the resulting
[permutation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/GroupedResidues.lean)
are now computed.

The [first count](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ClassOneRank.lean)
uses the conductor factorization. Every selected place is in the
class of minus one, so the [second count](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSelectedRank.lean)
is exactly the length of the distinct list. The
[index tests](Lean/IPRADerivations/Foundations/FilteredGroupTests.lean)
recover the [two masks](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPlaceOrder.lean)
on the resulting unit label.

For each diagram position the [row program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftOrderedRows.lean)
therefore uses exactly the order and weight in the original
increasing tables. The [row identity and conjugate label](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftOrderBlocks.lean)
distinguish the two indices. The row length uses the original
residue. The grid input uses its product with the chosen unit,
reduced modulo the conductor. The lift program now computes
both tables from the input data and that unit index.

**Computing the controls.** The [reader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftControlProgram.lean)
can recover every unary term at the initial query, which the
observation stores with its trace data. The edge gives the current
level. Together these supply the radius, the place tables, the
block size and the sample allowance with $C=x$. Reduce the chosen
conjugate index modulo the positive number of places.

The [norm test](Lean/IPRADerivations/Analysis/RationalArithmetic/Distances/GaussianRationalCut.lean)
returns zero outside the allowed disk. When all samples pass,
[congruence of finite matrix sums](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianMatrixSumCongruence.lean)
gives [equality of the entire grid sample](Lean/IPRADerivations/Analysis/Integration/Gaussian/Bounds/GaussianGridWeightCut.lean).
The resulting [matrix bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftControlGain.lean)
holds for every path, direction and sample program at the indicated
clocks. This is the bound for the full initial diagram. The source
restriction below reduces its initial width to one.
In particular, using the equality for the intended vacuum samples
requires their pointwise estimate.

**Unused columns.** The [embedded selectors](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingEmbeddedColumns.lean)
all lie below the source dimension. At a fixed grid step, agreement
on those columns after the permutation therefore fixes the
[rectangular polynomial matrix](Lean/IPRADerivations/Analysis/Integration/Gaussian/Fillings/GaussianFillingActiveColumns.lean).
The full node also agrees if the total energies agree. Integrating
the Gaussian factor over the unused coordinates remains necessary.

**Starting with one column.** For a diagram that fits, fill each column
with its initial segment. The [resulting vector](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSeed.lean)
has norm one. [Precomposition on the first edge](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianInitialRestriction.lean)
therefore preserves the matrix bound. The
[initial column reader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSeed.lean) and
[edge estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSeedGain.lean) give the
[chain bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSeedTail.lean) from width one.
Combine it with the [selected source digit](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySampledStart.lean).
The [ordinary query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFramedStart.lean) has this width by the
empty diagram calculation, even after changing the trace data.
Its supply guard gives the required sampling clocks.

**Last projection.** [Extend increasing fillings](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranch.lean)
by appending the last label in selected columns.
The [lower diagram](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchDiagram.lean) drops a box
from every full column and lets the mask choose for shorter columns.
This gives an [isometry at the last rank](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchDiagram.lean).
Use its [scaled adjoint](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianScaledAdjoint.lean) with a
[rational scalar](Lean/IPRADerivations/Analysis/RationalArithmetic/Directions/GaussianRationalPolarRoot.lean). At a target squared
modulus at most one, the deficit at positive precision $H$ is at most $3/H$.
The [reciprocal power estimate](Lean/IPRADerivations/Analysis/Logarithm/PositiveAxis/Bounds/RationalReciprocalPower.lean) allows
the exponent of the [divisor](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchPrice.lean) to truncate
to zero. The [output estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchAdjoint.lean) applies
whenever the scalar denominator covers that divisor.

The [projection reader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchReader.lean) realizes this
matrix in the [last observation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchOperator.lean) when
the row count agrees with the lower diagram width. This proves
the norm estimate. Identifying the scalar and action on
the required subspace in the [branching construction](../../grh/Lean/grh/src/New/UpperBound/Objects/Columns.lean)
and bounding the resulting response error remain open.

**Error budget.** For a nonempty list of paths the
[response allowance](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPaymentFloor.lean) is at least $1/Q$, where $Q$ is
the product of the input and output rate denominators. On $r$
rows, [precision $(r+1)Q$](Lean/IPRADerivations/Analysis/RationalArithmetic/Norms/GaussianBounds/GaussianSquaredToleranceBudget.lean) keeps the sum of the squared
tolerances within that allowance. The [same precision](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftResponseBudget.lean)
works for every packet, translate and support index. The
[final test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftProjectedEnd.lean) therefore needs the row count to match,
the divisor to be covered, and each entry of the filled column
to lie within $1/((r+1)Q)$ of the corresponding sampled entry.
The identity code gives nonemptiness of each frame list at every positive prefix.

**Choosing the mask.** With rows counted from zero, write $F(i)$
for the length of row $i$ before restriction. The row of length
$G(i)$ after restriction contains all columns reaching the next
row and those kept at height $i+1$. Thus
$G(i)=F(i+1)+K(i+1)$, with $K$ from
[the ordinary weights](../../grh/Lean/grh/src/New/UpperBound/Objects/Weights.lean).
The reduced half-gap [fits in both kinds of blocks](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchWidths.lean).
The [quotient calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchKept.lean) locates the jumps at heights
$k,k+(5r+1),k+2(5r+1),\ldots$. In particular,
$F(i+1)\le G(i)\le F(i)$ [at each place](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchInterlacing.lean).

[Transposition](Lean/IPRADerivations/Combinatorics/OccupancyInterlacing.lean) now changes each height by zero or one.
A bit comparing the two heights
[recovers the whole lower diagram](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingInterlacing.lean), so
[the mask and its output width](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchMask.lean) can be computed at the
query. This checks the shape. The
[integral branching map](../../grh/Lean/grh/src/Lib/GLn/Branching/IntegralMap.lean)
acts on a Weyl subspace. We now project the adjoint onto
the span of the target flags and scale by the denominator
computed below on the trimmed diagram. For the separate scalar factor,
[the exponent comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchNormalization.lean) gives $u\le d$ and hence
$N^d=N^{d-u}N^u$ with the coded degree $d$ and allowance $u$.

**Exact normalization in the ordinary query.** The allowance
[is even](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchParity.lean). Put $v=u/2$ and take a Gaussian integer
$p=A\pm i B$ with $A^2+B^2=N$, using the two-square witnesses
for the certified prime. The [power normalization](Lean/IPRADerivations/Analysis/RationalArithmetic/Powers/GaussianLevelScalar.lean)
computes $N^v p^d/N^d$. Its
[squared modulus](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchScalar.lean) is exactly $1/N^{d-u}$.
Consequently [both signs meet the projection bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchExactGain.lean).

The ordinary response theorem now sets the trace row count to
the computed lower width. It uses the chosen mask, the target
projection, the trimmed denominator and this Gaussian scalar. The
dimension equality and denominator inequality are derived internally. For the prescribed source and
nonempty frame lists, the remaining estimate in that theorem is
the entrywise comparison. Applying it to the intended kernel
still requires the correct sign at each embedding, the integral
branching identity, and the estimate for the sampled chain.

**Projection onto a generated subspace.** The
[projection from a pivot frame](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadProjectionOnto.lean)
is orthogonal even for dependent generators or rank zero. Its
[action on generating columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianFrameGenerators.lean)
and [invariance under permutations](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianFrameAction.lean)
are now in the general linear algebra library.
[Left projection](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianProjectionGain.lean)
does not increase the squared gain. For a matrix $U$ with
$U^*U=I$, a projection $P$ onto a given column span, an integer
$c$ with $c^2\le C$, and $|z|^2=1/Y$, the
[scaled estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianProjectionScale.lean)
bounds $zcPU^*$ by the rounded budget for $C/Y$ in squared gain.
The bound works for either sign. It does not identify the
generated subspace or prove integrality of this map.

**The subspace generated by flags.** Give each place its own
[matrix of labels](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingLabels.lean).
All columns at that place use the same labels. For every increasing
filling, form the product of its minors. Encode the monomials using
a [common radix](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRadix.lean)
and pad the rows to the same length. Write $B$ for the resulting
[coefficient matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingCoefficientSpan.lean)
and $P$ for the orthogonal projection onto its column span.

The [evaluation formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagValues.lean)
writes every flag vector as $B$ times a column of monomials. For the
converse, evaluate the labels at the [Kronecker powers](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingPowerCurve.lean)
of one scalar. Interpolation gives a
[precise characterization](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagMinimal.lean).
The projection fixes every flag vector, and any matrix $Q$ fixing
all these vectors satisfies $QP=P$. The
[grouped action](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingLabelUpdate.lean)
changes only the assignment. Both the action and its adjoint
therefore preserve the span. Hence $P$
[commutes with the action](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagCommute.lean)
on the original diagram.

For a minor with the added row last, write the columns as
$(v_j,a_j)$ for $0\le j\le m$. Put $w_j=a_0v_j-a_jv_0$ for $j>0$.
[Triangular elimination](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/GaussianColumnElimination.lean)
and [last-row expansion](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/GaussianDroppedMinor.lean)
give $a_0^m\det A=(-1)^m a_0\det[w_1,\ldots,w_m]$, including
$a_0=0$ and $m=0$. This is the local determinant identity for a
shortened column.

**The projected column.** Consider one place, with input columns
$(v_j,a_j)$ and pivot $a_0$. Use $v_0,w_1,\ldots,w_{m-1}$ as
the columns of the smaller matrix $T$. For a column of upper
height $H$ and lower height $h$, the
[minor calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchTransform.lean)
has two cases.

| Height | Columns of $T$ used | Multiplier |
| --- | --- | --- |
| $H=h$ | $0,\ldots,h-1$ | $1$ |
| $H=h+1$ | $1,\ldots,h$ | $(-1)^h a_0$ |

Multiply each original minor by $a_0^{\max(H-1,0)}$ before applying
this table. The [room condition](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchRoom.lean)
ensures the selected columns exist. An empty selection gives the
unit determinant. Let $C(X)$ be the product of the clearing powers
over all columns and places, and $J(X)$ the product of the multipliers.
[Multiplying the identities](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchProduct.lean)
gives the same two scalars for every coordinate.

Write $E$ for the embedding of lower fillings into upper fillings,
$V(X)$ for the upper flag vector, $P$ for the
[projection used at the target](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchFlag.lean)
and $S$ for the [unit vector](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchSeed.lean)
specified by the table. The [adjoint](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchAdjoint.lean)
reads exactly the extended fillings. Elimination uses the same
matrix for all columns at a given place, so $P$
[commutes with the lower action](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchGroup.lean)
$\rho(T)$. For the signed restriction $R=zcPE^*$ we obtain the
[cleared identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchColumn.lean)

$$ C(X) R V(X) = J(X) \rho(T) (zcPS). $$

This holds even when a pivot vanishes. In that case the identity
alone need not determine $R V(X)$.

The [hook product](Lean/IPRADerivations/Combinatorics/HookProduct.lean) of the trimmed diagram is one
candidate for $c$. Its [squared cost](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchHook.lean)
fits the budget, and [successive row differences](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchHookProfile.lean)
give its multiplicities. The restriction uses the multiplier from
the [Fock pairing](../../grh/Lean/grh/src/Lib/GLn/SchurModule/WeylKernel.lean)
on the trimmed diagram. The argument below proves the required
denominator and cost bounds directly. Equality of the two candidate
multipliers remains open here and is unnecessary for these bounds.

**Integral coordinates from a weighted Gram matrix.** Let $B$
be the [integer coefficient table](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagIntegral.lean)
of the labelled flag vectors and let $P$ project onto their span.
For an integer weight matrix $D$, set $U=B D B^*$. Suppose $U$
commutes with every grouped action and scales the initial vector
by $a$. Then $U P=aP$ by the
[orbit argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagScalar.lean).
Since $B^* P=B^*$, the
[coordinate formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagLattice.lean)
is $a P X=B(D B^* X)$, with integral coordinates for integral $X$.
This applies in particular to an
[integral seed](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSeedIntegral.lean).

For a diagram with $t$ boxes, take the diagonal weight
$D_{\alpha}=\prod_i \alpha_i!$ and the complementary multinomial
weight $K_{\alpha}=t!/D_{\alpha}$ on degree $t$.
The [support calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagSupport.lean)
and the [weight identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFlagWeights.lean)
give $K D B^*=t! B^*$ even with extra zero columns.
The [multinomial theorem](Lean/IPRADerivations/Analysis/Polynomials/Evaluation/GaussianMultinomialExpansion.lean)
expands a power of a sum using the same addresses.
A [matrix criterion](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianReproducingKernel.lean)
reduces commutation to an identity of evaluation matrices.

**Commutation on the power grid.** Take $m$ large enough for
every polynomial and the entire radix block. For $0\le j<m$
use the labels $x_j=(j^{b^i})_{i<N}$ with radix $b=t+2$.
The [original matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianVandermondeSolve.lean)
$W=(j^e)_{e,j<m}$ has a computed right inverse.
Let $Z_A$ consist of the monomials of the transformed labels $A x_j$.
The [action on the grid](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingGridAction.lean)
gives $\rho(A)B W=B Z_A$. The
[weighted pairing](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianMultinomialPairing.lean)
only uses the first radix block and evaluates to
$\langle x_i,A x_j\rangle^t$.
Moving $A$ across the
[label pairing](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingLabelAdjoint.lean)
therefore proves $W^* K Z_A=Z_{A^*}^* K W$.

Solving $W R=D B^*$ and multiplying the last identity by $R^*$
and $R$ gives the [commutation result](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFockCommute.lean)
after cancelling $t!$.

**An integer eigenvalue on the initial filling.** The
[geometric diagonal](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingGeometricDiagonal.lean)
uses $2^i$ in row $i$ of each group. Its action on each filling
is multiplication by $2^s$, where $s$ is the sum of the selected
row indices. Among increasing fillings the initial one is the
[unique minimizer](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSelectorMinimum.lean).
The [seed calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSeedIndex.lean)
finds its index $j$ by bounded search. The
[simple eigenvalue argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSeedAxis.lean)
forces the commuting Gram operator to preserve this coordinate line.
Reading the image of the seed at $j$ gives an
[integer scalar](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFockScalar.lean)
$a$. Thus the
[coordinate theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFockLattice.lean)
computes integral coordinates for $a P X$ for every integral $X$,
assuming the diagram is valid, its column heights fit, the labelled
groups have the assigned dimensions and the column selectors are
initial.

**A positive denominator with an explicit size bound.** Write $j$
for the initial index, $t$ for the number of boxes and $B$ for
the padded table. The [multiplier](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFockNorm.lean)
is the natural number
$$a=\sum_{|\alpha|=t}\left(\prod_i\alpha_i!\right)|B_{j,\alpha}|^2.$$
At the [identity matrices](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSeedNonzero.lean)
the initial polynomial evaluates to one. Its coefficients are
supported on the degree $t$ addresses, so at least one summand
is positive. The [row estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingCoefficientNorm.lean)
and the [factorial estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianFactorialNormBound.lean)
give
$$1\le a\le t!\left(\sum_\alpha |B_{j,\alpha}|\right)^2\le (t^t)^3.$$
This includes the empty diagram. The
[denominator theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingProjectionDenominator.lean)
discards the padding and computes an integral $Y$ such that
$a P X=B_0 Y$ for the original table $B_0$ and any integral $X$.

**Removing one common row.** Let $D$ have one more available
row than $A$ in each slot, with enough room for the heights of $D$
even in the lower dimensions. Every positive column of $D$ loses
one box in $A$. Let $J$ append the new last basis vector in
each such column. For initial column selectors and the same
group labels, the [insertion identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRowInsertion.lean)
is $P_D J = J P_A$.

* For the adjoint inclusion, elimination expresses the pullback
  of an upper sample as a scalar multiple of a lower sample
  when the clearing product is nonzero. Every
  [pivot on the power curve](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchPivot.lean)
  is a power of $z$. To recover all the columns from the tests
  with $z\ne 0$, [multiply both polynomials by the variable](Lean/IPRADerivations/Analysis/Polynomials/Interpolation/GaussianPuncturedGrid.lean)
  and apply grid interpolation. The resulting
  [adjoint inclusion](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingTailSpan.lean)
  holds without an invertibility hypothesis.
* For the forward inclusion, extend each matrix $W$ by the blocks
  $\left(\begin{smallmatrix}0&W\\1&0\end{smallmatrix}\right)$.
  Its leading Gram minors are the old ones with a unit pivot.
  Pullback thus preserves the squared norm. The
  [isometry argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianIsometryLift.lean)
  shows that the extended vector is the
  [inserted vector up to sign](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFrontLift.lean).
  This proves the [forward inclusion](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFrontSpan.lean)
  on the entire span.

Since $J$ is integral, [the same denominator](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRowDenominator.lean)
clears the entries of $P_D JY$ whenever it clears those of $P_A Y$.

**Restoring row one of the branch seed.** The common row of
the upper branch seed occupies position one, counting from zero.
First [insert the last row](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingSeedInsertion.lean)
and then [cycle the positive coordinates](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianTailCycle.lean)
to move that row to position one. Suppose a positive column of
the upper target has height $h+1$, with height $h$ below it.
If both selections start at one, the
[minor](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRotationMinor.lean)
contributes $(-1)^h$. If both start at zero and $h>0$, position
zero stays fixed and the sign is $(-1)^{h-1}$. Empty slots
contribute one.

Write $U$ for the action of these permutations and $\epsilon$
for the product of the signs. The pairing of $U J S_A$ with
$S_D$ is $\epsilon$. Since both columns have norm one, the
[seed identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRotationSeed.lean)
gives $S_D=\epsilon U J S_A$. As $U$ is integral and commutes
with $P_D$, [the same integer](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRotationDenominator.lean)
that clears $P_A S_A$ also clears $P_D S_D$. This step gives
integral entries of the projected seed.

**Restoring every common row.** At depth $j$, [trimming](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingTrim.lean)
subtracts $j$ from column heights and dimensions, with a floor of
zero. Assume that every target slot has dimension at least $p$
and has a spare row. Each target column of height between one and
$p$ must be shorter than its source column. This last condition
[excludes](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingTrimCommon.lean)
the case in which two selections starting at zero have just one
row each when restoring a row at position one.

Let $t$ be the number of boxes left in the target at depth $p$.
Compute the multiplier $a$ on this smaller diagram. After $i$
steps of [bounded induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingTrimInduction.lean),
the same $a$ clears the projection at depth $p-i$. At $i=p$ this
gives [integral entries of the original projected seed](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingTrimDenominator.lean)
with $1\le a\le (t^t)^3$.

**The terminal multiplier.** Write $k$ for the initial rank and
take $p=k-1$. The [rank gap](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchTrimSpace.lean)
provides enough room for all the insertions. For $i<p$ the target
row at $i$ agrees with the source row at $i+1$. Interlacing and
[transposition](Lean/IPRADerivations/Combinatorics/OccupancyTransposeDrop.lean)
therefore give the [strict drop](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchTrimDrop.lean)
for each positive target column of height at most $p$.

At every place the rows below the cut have the same lengths.
Deleting $p$ boxes from a column leaves at most the number of
rows below the cut that reach this column. Thus the
[remaining degree](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingTrimDegree.lean)
is at most the number of places times the sum of these lengths.
The [last length is zero](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchTrimProfile.lean),
so [summing successive differences](Lean/IPRADerivations/Combinatorics/HookProductRows.lean)
with their height weights gives exactly this sum. The resulting
[box count](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchTrimDegree.lean)
fits the budget used in the gain estimate.

Take $c=a$ from the trimmed diagram. We now have both
[$cPS$ integral and $c^2$ within the expense](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchDenominator.lean).
The [gain estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchExactGain.lean)
and the [cleared identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchColumn.lean)
use this same $c$. The transfer to the source coefficients is
described below.

**Recovering coefficients after a monomial shift.** On the grouped
power curve every pivot is a power of the parameter $z$. The
[clearing and multiplier products](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingClearingPower.lean)
are $z^a$ and $(-1)^s z^b$ respectively, with explicitly summed
exponents. In the transformed matrices the first column consists
of powers of $z$. Each other entry is a
[difference of two powers](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchPolynomial.lean).
The [selected minors](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianPolynomialMinorSelection.lean)
therefore have integer coefficients.

Let $v_r(z)=(1,z,\ldots,z^{r-1})^t$. Suppose $X$ and $Y$ have
$r$ and $s$ columns respectively, and $z^a Xv_r(z)=Yv_s(z)$
for every nonzero canonical $z$. Comparing the two matrices
after inserting zero columns at a common width gives
[coefficient equality after the shift](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianShiftedPowerColumns.lean).
Thus canonical $X$ has integer entries whenever $Y$ does. We use this to
[apply the integral polynomial matrix to the cleared seed](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianPolynomialMatrixColumn.lean).

**From one seed to all columns.** The [cleared curve identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchCurve.lean)
has the form $z^a Bv_r(z)=(-1)^s z^b U(z)w$. Here $B$ is the
restriction applied to the source coefficient table, $w$ is the
cleared projected seed and $U(z)$ is the
[action on increasing fillings](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchAction.lean).
Its entries are products of minors with integer coefficients.
Thus integrality of $w$ implies
[integrality of every column of $B$](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchCoefficients.lean)
with the same denominator. Comparing at nonzero parameters suffices
to recover all coefficients, including the constant column.

For [certified markings](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/TerminalIntegralCoefficientCertificate.lean)
there are two separate steps. The source certificate supplies
integer combinations of the source coefficient columns. Applying
the identity minors on the target then gives an
[integer matrix in marked coordinates](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingMarkedMap.lean).
The target projection fixes each restricted column. Valid target
rows and the target certificate therefore give
[reconstruction](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingMarkedReconstruction.lean)
of these columns. The [combined restriction result](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingMarkedBranch.lean)
assumes the indicated witnesses.

**Block diagonal action.** Let $J$ denote the isometric inclusion
of the smaller filling space. Write $X$ for the upper action of
$\operatorname{diag}(W_p,s_p)$ in each group $p$, and $U$ for
the lower action of the $W_p$. Each [compressed entry](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchCompression.lean)
uses two extended selectors. A [minor](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchBlockMinor.lean)
contributes the extra factor $s_p$ precisely when the column
gains a box. With $\chi$ the product of these factors we obtain
[$J^* X J=\chi U$](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchBlock.lean).

Apply the same calculation to the Gram matrices of the blocks.
It gives $J^*X^*XJ=(\chi U)^*(\chi U)$. By the
[isometry criterion](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianIsometryCompression.lean)
we have $XJ=J(\chi U)$. Applying this to adjoints gives
[$J^*X=(\chi U)J^*$](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchBlockGram.lean).
The target projection commutes with $U$, so the
[projected restriction](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchEquivariance.lean)
also intertwines the two actions. This includes singular blocks
and zero last entries.

**Application to the terminal query.** The
[unsigned restriction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchCoefficients.lean)
uses the trimmed denominator above. It takes the entire source
coefficient table to integer columns. The
[block identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchEquivariance.lean)
$RX=(\chi U)R$ holds on the ambient spaces. The
[marking search](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SourceCoefficientReductionUniqueSource.lean)
uses pairs of global row and local column indices, while the flag
tables here number the independent entries consecutively.

**Producing the paired certificates.** For groups of common
dimension $r$, give the entry in row $i$ and column $j$ of group
$p$ the [label](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingPairedLabels.lean)
$(pr+i,j)$. The diagram keeps its column heights, selectors and
retained fillings. A [table of global rows](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingUniformFibres.lean)
lists precisely the rows of each colour, including when $r=0$.
The [height ordinal](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingHeightWord.lean)
selects the original column heights in the search table.

Together these data [satisfy the input conditions](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SourceCoefficientReductionUniformLayout.lean)
of the search. Thus for a valid diagram produced by a row program,
[`diagram_search`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SourceCoefficientReductionUniformSearch.lean)
proves that the search on the paired copy returns valid marked rows
and a passing integral certificate.

**Relabelling the coefficient tables.** Replace variable $i$ by
$z^{t^{\rho(i)}}$. A monomial with multiplicities $e_i$ becomes
$z^{\sum_i e_i t^{\rho(i)}}$. The
[reindexing matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianReindexedPowerColumns.lean)
adds the coefficients of all monomials that yield the same exponent.
Padding the power columns before comparison allows the source and
target tables to have different lengths.

For diagrams with the same shape and column selectors,
[`flag_relabel`](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingLabelTransfer.lean)
gives the resulting integer matrix identity. The
[two conversions](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingLabelCorrespondence.lean)
between consecutive and paired labels apply this identity in
opposite directions. On the [source side](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingPairedTransfer.lean),
integrality on consecutive generators implies integrality on paired
ones. On the target side, any columns fixed by the consecutive
projection are fixed by the paired projection as well.

**Computing the terminal map.** Both
[paired searches](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPairedBranch.lean)
succeed. Each returns a coordinate count and a full rank expansion
for the reference Gram construction. Write $V$ and $W$ for the two
expansions. The [coordinate map](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SourceCoefficientReductionMarkedMap.lean)
$B$ reads the marked target rows of the unsigned image of $V$.
Its entries are integers by the source search. The target search
reconstructs the image from these coordinates.

Thus the [signed restriction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMarkedBranch.lean)
satisfies $RV=\alpha WB$ with $\alpha$ the observation scalar.
Both integrality and the identity require only the two source
hypotheses and the cutoff bound. The comparison of $\alpha$ with
the normalization at the embeddings remains open.

**A test for the top coordinate.** Let $P$ be the lower flag
projection and $E$ the insertion matrix. The lower initial filling
$v$ is a coordinate vector fixed by $P$. Since $P$ is self-adjoint,
$v^* P E^* = (Ev)^*$. The
[initial entry after restriction](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBranchTop.lean)
therefore equals the clearing multiplier times the product of the
minors at the extended initial filling.

For a group of dimension $n+1$, replace the last row of the
identity matrix by ones. Each
[minor](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingWitnessMinor.lean)
is lower triangular with unit diagonal, whether the column height
is kept or drops by one. This includes the empty minor. Their
[product](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingWitnessValue.lean)
is one, so the top entry is exactly the clearing multiplier.

**Locating the sum in the source space.** At stage $j$ let $P_j$
be the prescribed projection and $A_j$ the matrix evaluated at
the edge of a tuple. The
[local test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianFixedTransport.lean)
is $P_{j+1}A_jP_j=A_jP_j$. If $P_0$ fixes the initial column,
[bounded induction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftImage.lean)
shows that $P_j$ fixes the column at each step. The final columns
form a [table indexed by tuples](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftGridFixed.lean).
Multiplication by the column of ones gives the
[fixed sum](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianFixedSum.lean),
including when there are no tuples. The initial and local tests
still have to be verified for the sampled family.

**Unit pivots and the observation scalar.** The
[extension by one](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingUnitBlocks.lean)
constructs $\operatorname{diag}(W_p,1)$ in each group. The character
is one. The [terminal block identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchUnit.lean)
then gives $RX=YR$ for arbitrary lower blocks, including singular
ones.

Let $N$ be the selected level, $p_e$ its Gaussian factor for sign
$e$, $d$ the excess degree, and $v$ the integer quotient of the
allowance by two. For the original modulus $18480$ and a certified
choice of level, the
[cleared identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchClearing.lean)
is $\alpha_e\overline{p_e}^{\,d}=N^v=p_0^v p_1^v$. Switching
between zero and one conjugates $\alpha_e$. The
[Gaussian calculation](Lean/IPRADerivations/Analysis/RationalArithmetic/Powers/GaussianLevelScalarClearing.lean)
also proves uniqueness. We still need to identify the sign of each
embedding and the corresponding product over its places.

**Nonvanishing in the computed bases.** Let $V,W$ be the selected
source and target columns, $B$ the integral branch matrix and $R$
the unsigned restriction. The [source reader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchSource.lean)
recovers coordinates $C$ of any fixed input $Z$, including the flag
witness. The identity $RZ=WBC$ then applies. On the witness the
top entry equals the positive denominator. This proves
[$B\ne 0$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftBranchNonzero.lean)
inside iPRA.

For the sign selected by a query the
[response calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMarkedResponse.lean)
gives $W(\alpha_e BC)$. It works on one column at a time.
[Exact agreement](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMarkedAccuracy.lean)
of those coordinates with the observation suffices for the accuracy
test at every required precision. Applying this criterion still
requires source reconstruction for the path sum and identification
of the observed column.

**Projection along the sampled path.** The
[query reader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftReadProjection.lean)
returns the identity at level zero and the incoming flag projector
at each positive level. The
[sampled action](Lean/IPRADerivations/Analysis/Integration/Gaussian/Fillings/GaussianFillingFixedSample.lean)
preserves this space on the output diagram. Each node does so by
commutation with its projector. Signed weights, radial factors and
the finite sum preserve the same identity. Consequently the
[transition test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTransitionImage.lean)
only needs the embedding to carry the source space to the target.

Given these local path conditions,
[the final sum](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMarkedPath.lean)
has the coordinates read from its selected rows. This discharges
source reconstruction in the exact accuracy criterion. The
identification with the observed column still requires a proof,
or a direct error estimate when using an approximate response.

**Testing only nonsingular inputs.** Let $P$ be the flag
projection for grouped inputs and $J,Q$ any compatible matrices.
[Regular input tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRegularSpan.lean)
prove $QJP=JP$ once $Q$ fixes $J V(X)$ for every grouped flag
vector whose input determinant product is nonzero. The
[product polynomial](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingFullMinors.lean)
has a nonzero coefficient because it has value one at the identity.
The proof chooses a radix larger than both the flag degree and the
degree needed for the determinant test.

[Polynomial cancellation](Lean/IPRADerivations/Analysis/Polynomials/Interpolation/GaussianPolynomialCancellation.lean)
then removes the test. Each difference times the product polynomial
vanishes everywhere, so every coefficient of the difference vanishes.
[Changing the radix back](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingRadixSpan.lean)
recovers the actual table used by $P$. This route never divides
by the determinant of a singular input.

**Full-column extensions.** Let $J$ embed the old row basis in
the new one by inserting initial selectors at the front of each
block. Assume each inserted column has height equal to the old
dimension and the remaining columns align. Write $X'$ for the
group inputs padded by zeros. The
[extension theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingExtensionSpan.lean)
proves
$$
V_E(X')=w(X)J V_D(X),\qquad QJP=JP.
$$
Here $P,Q$ are the original flag projections and $w(X)$ multiplies
one group determinant for each inserted column. The
[minor calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingShiftedProduct.lean)
computes the adjoint pullback. Applied to the Gram inputs, it gives
[the same squared norm](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingExtensionGram.lean)
on both sides, since the weight becomes $\overline{w(X)}w(X)$.
The isometry then gives equality of the vectors. Cancel $w(X)$ on
nonsingular inputs and apply the regular input test to obtain the
second identity on the full space. The proof also covers an empty
insertion and arbitrary growth of the ambient dimension.

**Image of the actual sampled program.** At level zero the
[embedding](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftEmbeddingImage.lean)
changes only the dimension. At each subsequent edge the increment
of all three profiles gives the required full-height columns.
[Reading the controls](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSampleImage.lean)
therefore gives a transition carrying the incoming flag space into
the next one. The
[first step](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSeedImage.lean)
also injects the single initial coordinate via the seed column.

For any rational frame column and offset, the
[path theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPathImage.lean)
supplies the image conditions for all paths in a generated model.
In particular the sum has the source coordinates read from its
marked rows. For this program the
[exact accuracy test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSampleAccuracy.lean)
reduces to identifying one observed column with the signed branch
on those coordinates. This last equality is a hypothesis. A
sufficiently precise comparison is also enough for the original
accuracy condition.

**Precision of the marked coordinates.** The
[computed response](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftMarkedError.lean)
is the filling matrix applied to the signed branch on the source
coordinates, independently of the proposed response. For a filling
matrix with `N` columns and entry bound `H`, the
[rectangular product estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianColumnError.lean)
takes a coordinate error of at most `1 / ((N*H+1)*q)` to an error
of at most `1/q` on each filled row. This works even when `N = 0`
or `H = 0`. Taking `q` to be the program's response precision gives
[accuracy of the sampled lift](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSampleError.lean)
under this coordinate bound. Establishing the bound for the arithmetic
observations remains open.

**Packing an exact response.** A
[column program](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianPackedColumns.lean)
can store a coordinate for each label in a common packet at each
support index and row. For any positive common denominator the
[observation reader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalPackedResponse.lean)
then recovers its canonical columns exactly. The program must be
specified independently of the packet it constructs. This readback
alone gives no bound on the mixed traces of the scaled entries.

**Polynomial samples for the two sides.** Start with a monic integral
generator polynomial passing the Euler rank test. On each side give
a list of response polynomials, a list for support weights and the
addresses to read. The
[translated table](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTranslatedPool.lean)
uses the same observed roots for both lists. The
[entry calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTranslatedValues.lean)
identifies a selected observation with the polynomial value at the
root indexed by the embedding. The address still depends on the
translate, the support index and the coordinate.

The [class and copy selectors](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFramedCoordinates.lean)
read a block of the table of differences. The
[query guard](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFramedError.lean)
supplies the seed and edge conditions. Its jet clocks also
[pay for the adjusted period](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFramedCharge.lean).
The [one-sided test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFramedPool.lean)
asks for a bound on the total support mass and a comparison between
each addressed polynomial value and the signed coordinate of the
computed column at the precision above.

The [norm estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFramedNorms.lean)
uses pure traces at the group size times the packet precision. In
[the paired construction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFramedPair.lean)
that precision is determined by dimensions, heights and charges
before any roots are sampled. The common mesh is the sum of the
pure trace cost and four mixed trace costs, plus an arbitrary
refinement. The conclusion gives regularity and the norm bounds
with unit scalar packets. The construction still needs a generator
and lists realizing the arithmetic data and satisfying both
one-sided estimates. The rank and nonvanishing conditions on
the corrected determinant also need separate proofs.

**Fixing the determinant before sampling.** The price can depend on
the denominator of a power of the determinant. To avoid requiring that
denominator when choosing the root mesh, compute the determinant from
the two lists on each side, their addresses and the group coefficients.

For a rational constant the mixed moments are scalar multiples of
the first trace column. The
[Hankel calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/IntegerHankelConstantRecovery.lean)
and [constant recovery](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalConstantRecovery.lean)
identify the code using the companion moments alone. The
[unit corrections](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalTraceOneRecovery.lean)
have this form. For the
[group column](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalCoefficientRecovery.lean)
the numerator bound for the central projector explains the factor
of the group size in the pure trace precision.

The [packet identities](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeMixedPacket.lean)
allow the support and response lists to differ. The
[table identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeMixedFamily.lean)
covers the auxiliary columns as well. Apply it to
[the marked column and translated tables](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolRecovery.lean)
on each side. The [matrix calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeMixedField.lean)
then gives [exact equality of the determinants](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolDeterminant.lean)
on every mesh that meets the trace bounds. This uses no estimate
on the signed coordinates and no assumption of nonvanishing.

For a nonzero determinant, the
[logarithmic estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalCorrectedGramBudget.lean)
transfers the observed norm bounds to the fixed value.
The [chart calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDeterminantChartObserved.lean)
charges the short columns with their actual multiplicity.
[Six size bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDirectHeightReserve.lean)
suffice for this charge. They concern the row count, classes,
coordinates, group order, entry bound and filling bound. The choice
of the arithmetic inputs, their estimates, nonvanishing and the
remaining chart fees still require proofs.

**From the sampled height estimate to the ordinary lift.** A single
[plan](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolSchedule.lean)
chooses the generator, two pairs of polynomial lists, their addresses,
the group and support data, and the local rows. The fixed matrix
determines the powered determinant used in the price. The
[norm calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolNorms.lean)
uses that price and recovers the same determinant on the grid.
The [height theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolChart.lean)
then supplies the powered height test under the size, sample,
nonvanishing and fee hypotheses.

For the list sizes, [one active index](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverOccupied.lean)
in the prefix is enough. The [identity code](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryMovingClassSizes.lean)
is zero, so every positive prefix works simultaneously at all
ranks. When actual representatives are needed, a
[finite search bound](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverWindow.lean)
may depend on the prefix. Iterate the query bound, keeping the
prefix positive and increasing, until the sum of the list lengths
stops growing. Each list then covers its active targets below the
requested bound. This argument makes no claim about larger targets.

For nonvanishing, [the action on the first basis vector](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicUnitNonzero.lean)
shows that [both unit corrections](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalTraceOneLive.lean)
are nonzero. Over a quotient domain, the remaining
[Gram test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolRank.lean)
can use a bounded approximate inverse at a single embedding.
The domain test does not follow from the Euler rank assumption.

The [conditional reduction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolLift.lean)
uses the same powered determinant for the height test, the index
table and both local tests. The theorem `rh_of_pool_plans` asks for
one positive prefix and a successful plan in each generated model
with a dominating cutoff. Alternatively, `rh_of_window_plans` lets
the construction specify the search bound first. The remaining work
is to construct the inputs and prove the polynomial estimates, size
bounds, nonvanishing, local charges and active and inactive prime
conditions for them.

**A prefix for the actual lift queries.** The [search program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftWindow.lean)
takes a candidate prefix $b$ and bounds the point codes over the
[rectangle](Lean/IPRADerivations/Foundations/GeneratedModels/BoxMaximum.lean)
of raw row codes below $b$ and all group indices. Every retained last
row lies in that rectangle. One plus the bound is a valid query
for the finite search above. Hence every dominating model has a
positive prefix [covering the lifts](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftCoverage.lean)
with the identity in the second slot.

This suffices for the multiplicity, orbit and projection results.
A shared class index gives a match between the two original points.
After a common right translation, the [comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalClassLookup.lean)
gives a match between the new points. Matching points have equal
indices at any prefix. For [polynomial addresses](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryResponseAddresses.lean),
multiply the group index by the shift of the column and use the
identity in the second slot. The resulting index is in range.

The [sample test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolAddresses.lean)
now reads the polynomial from the indicated class in the column
library. The two sides can use different shifts and addresses.
The [reduction to these plans](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryLiftPlans.lean)
chooses the prefix before asking for the libraries. It leaves open
the construction of their entries, the signed estimates and the
fixed determinant tests described above.

**Size and generator tests.** Two dyadic upper bounds suffice
for the [size test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolSize.lean).
These concern the entry budget and the height of the filling matrix.
The marking search bounds the number of coordinates
by the number of rows. The entry budget includes the group order. The
weight base covers the exponent in the bound on the number of classes.

The [number of retained fillings](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/FillingCountDyadic.lean)
is at most $2^{q^2 d}$ for $d$ slots of dimension and height at most $q$.
For the [target diagram](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTargetCount.lean)
the square of the final rank is at most the far cutoff. The number of
slots is twice the number of weight units. This proves the row bound
independently of the polynomial data.

The [alternative size test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolSize.lean)
bounds the actual entries of the filled auxiliary columns on both
sides at every generator label and every scheduled refinement. Write
$R$ for `directRoom`. Each matrix has at most $2^{2R}$ rows after
stacking the classes. An [entry bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianAuxiliaryColumns.lean)
of $2^{5R}$ gives a squared norm bound of $2^{12R}$. The
[fixed allowance](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalDirectHeightReserve.lean)
pays for this bound before choosing the mesh. The coefficient heights
still enter the precision calculation. The alternative test requires
no estimate on the coefficients returned by the marking search.

There is a concrete supply of small columns before the group sum.
Pairing preserves the height of every column of the diagram. Its
[degree estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/FillingDegreeDyadic.lean)
gives $q^{\deg D} \le 2^{q^2 d} \le 2^R$ for the target diagram.
The [integral generators](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTargetShort.lean)
and their images under the selected filling both satisfy this bound.
The expansion certificate identifies the images with the coefficients
of the increasing polynomials after recoding. The marked group sum is treated below.

One generator option uses a [factored conductor](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicConductorGenerator.lean).
Remove the leading one from the cyclotomic polynomial. The norm of the
Euler element divides a power of the conductor, which gives
[full rank](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicEulerRank.lean)
for the original coefficient list. [Normalizing that list](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicMonicGenerator.lean)
preserves the multiplication matrix. The field action in the
[power basis](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalPowerColumnField.lean)
then excludes zero divisors. For this [specialization](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolCyclotomic.lean),
nonvanishing of the Gram element suffices. The construction does not
establish that the signed responses on both sides can be realized in
a cyclotomic field. The general reduction still permits larger fields.

**Signing the response polynomials.** The [unsigned plan](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUnsignedPlans.lean)
uses a single polynomial J whose square is −1 modulo the field polynomial.
A [primitive fourth root](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicImaginaryUnit.lean)
gives an integral J for the factored cyclotomic presentation. A larger
field may supply any J passing the same remainder test.

The [reader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSignReader.lean)
uses the sign of the imaginary part of J at the observed generator.
If the level scalar for the first branch is a + bi, use the
[polynomial a + bJ](Lean/IPRADerivations/Analysis/Polynomials/Horner/RationalAffineEvaluation.lean)
at every embedding. Its error against the selected branch is at most
the error in J² = −1. The [square estimate](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicProductResidual.lean)
gets the latter from the monic residual and the quotient of J² + 1.

Multiply each response polynomial by a + bJ and reduce modulo the
field polynomial before computing the fees. For precision 1/D in
a signed coordinate, the [product estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/Powers/GaussianPowers/GaussianUnitProductApproximation.lean)
uses precision 1/((H + 2)D) in the scalar, the unsigned response
and the product reduction, with H the unsigned evaluation bound.
Add the [two library costs](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUnsignedAddresses.lean)
to the refinement. The [unsigned test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUnsignedPool.lean)
still needs valid addresses and estimates for the actual integral
branch before scaling. The fixed determinant, size, fee and local
conditions apply to the resulting signed plan.

**One address per source column.** The [source sum test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySourcePool.lean)
asks for a column of polynomials for each selected column, translated
class and support index. Evaluate this column at the generator sample
and compare it with the sum computed by the observation program.

The [integer matrix](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftSourceTransform.lean)
first extracts the marked coordinates and then applies the integral
branch. It is independent of the sample. Applying it to the
[coefficients](Lean/IPRADerivations/Analysis/Polynomials/Horner/RationalMatrixEvaluation.lean)
gives the polynomials for all unsigned coordinates. With K outputs,
the [expanded addresses](Lean/IPRADerivations/Foundations/SequenceRowMajorAddresses.lean)
for source address i run from iK through iK + K − 1. The
[error bound](Lean/IPRADerivations/Analysis/Polynomials/Horner/RationalMatrixLibrary.lean)
uses the inner dimension and a bound for the matrix entries.
The [resulting plan](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySourcePlans.lean)
keeps the fixed tests on the final signed tables. The next
criterion constructs these source columns from individual paths.

**One polynomial column per path.** The [class frame](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPathSums.lean)
fixes the number P of ordered paths independently of the generator
label. Paths with the same endpoint still count separately. For a
target error of 1/D, the [sum estimate](Lean/IPRADerivations/Analysis/Polynomials/Horner/RationalColumnSumError.lean)
uses error at most 1/((P + 1)D) on each path. This includes P = 0.

The [polynomial sums](Lean/IPRADerivations/Analysis/Polynomials/Horner/RationalColumnSumBank.lean)
use the same addresses as the input lists. The
[path criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPathPlans.lean)
chooses the frame before summation, marking and signing. It still
requires a polynomial approximation to each ordered matrix product
that works for every generator label on the common mesh.

**Polynomial matrix products.** The [forward recurrence](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicMatrixLoop.lean)
multiplies a polynomial column by a sequence of rectangular matrices.
Each multiplication reduces modulo the same monic polynomial F.
Evaluation at an approximate root w incurs an error from the discarded
multiple of F. The [one-step estimate](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicMatrixPerturbation.lean)
reserves half the tolerance for this error and half for approximating
the two input factors.

The [backward recurrence](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicMatrixPrecision.lean)
starts at the desired output precision and computes how accurate the
seed and each edge must be. The [induction](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicMatrixApproximation.lean)
works for varying dimensions and a chain of any length, including zero.
The [common root demand](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalMonicMatrixPathDemand.lean)
bounds the denominator required for the residual of F at w across all
paths. It depends on the supplied polynomial data and a radius for w.

**Local comparisons for the ordinary lift.** An entry in the
[edge library](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryEdgeLibrary.lean)
contains one list of polynomial matrices and one initial polynomial
column for each path. The [dimension list](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPolynomialWidths.lean)
starts at one and ends at the number of paired source rows. The same
list applies to every generator label.

The [sample comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPolynomialBank.lean)
uses the existing field test to bound the root residual. The
[two-sided criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryEdgePlans.lean)
includes both tables' reduction demands in the mesh. The hypotheses
now compare the seed and individual edges directly with the sampled
lift, before any multiplication. It remains to supply these local
data uniformly over the generator labels and to meet the shift,
weight, field, size, fee, nonvanishing and local place conditions.

**Computed initial columns.** The [rational source block](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftPolynomialStart.lean)
comes from the column label stored at an address. The first digit of
the path determines the class and the copy within that class. Using
[constant polynomials](Lean/IPRADerivations/Analysis/Polynomials/Horner/RationalConstantColumn.lean)
recovers every initial entry exactly at every generator sample.

The [matrix criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMatrixPlans.lean)
installs the seeds before computing the reductions and their precision.
Each used record must have the right output column label. The remaining
approximation compares each supplied polynomial matrix with the sampled
matrix on its edge. Constructing these matrices uniformly and proving
the fixed tests are still open.

**Independent auxiliary columns.** The [address expansion](Lean/IPRADerivations/Foundations/SequenceRowMajorPrefix.lean)
now stops at the selected rank and preserves the rest of the address
table. Beyond this rank each translated class supplies one address per
coordinate. If there are $n$ signed polynomials, address $n+k$ reads
[entry $k$ of the supplementary list](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryResponses.lean).
This list is appended after signing and before the determinant and mesh
are computed. It is shared across generator labels.

For a [constant polynomial](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryTerms.lean)
the direct summand is the rational value times the marked group
coefficient at every label. The following choice controls their size.

**Constant auxiliary columns.** In each class and auxiliary column
choose an integral generator. At each group index either take all its
coordinates or return zero. The [dictionary check](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryCodes.lean)
takes place before choosing the mesh. The active indices may vary
between classes. Within a column and class they are the same for
every coordinate.

This lets the [finite sum](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/GaussianGeneratedSum.lean)
factor out the generator entry. The [remaining factor](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryFactors.lean)
is the sum of the active marked coefficients. Its modulus is at most
the square of the group order. The group order is at most $2^R$ by
the [ordinary projection estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryRadius.lean).
The scalar passes through the [filling matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianScaledColumn.lean).
Each entry of the [stacked result](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianScaledBlocks.lean)
therefore has modulus at most $2^{3R}$, within the [allowed radius](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTargetRadius.lean).
The active sets and generators must still be chosen to give the needed
rank and local estimates.

**Square quadrature matrices.** The [transition program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftQuadrature.lean)
reads a square matrix followed by a fixed diagram inclusion. At step
zero it also applies the initial filling column. Both right factors
have integer entries, so [multiplying the coefficients](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalPolynomialRightAction.lean)
commutes with evaluation. The [error estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftEdgeRestriction.lean)
works back from the required precision through the initial column
when present, then through the inclusion.

The [square criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySquarePlans.lean)
computes the rectangular matrices before pricing the paths and choosing
the common mesh. It still requires square polynomials that approximate
the sampled operators across generator labels, valid shifts, weights and
address labels, and the fixed determinant tests.

**Choosing auxiliary columns.** On each side choose a shift, a
class label and a generator index for each auxiliary column. Reduce
the [shifts and indices](Lean/IPRADerivations/Foundations/SequenceTailResidues.lean)
modulo the group order and the generator count. If the compiled library
has length $H$, the [supplement](Lean/IPRADerivations/Analysis/Polynomials/Horner/RationalConstantDictionary.lean)
starts with zero at $H$. The entry for column $j$ and coordinate $l$
is at $H+1+jN+l$, where $N$ is the number of coordinates.

The [address table](Lean/IPRADerivations/Foundations/SequenceRowMajorIndicator.lean)
keeps the selected prefix intact. For an auxiliary column the
[translated class test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryMask.lean)
chooses between its generator and zero, uniformly over the coordinates.
This [verifies the constant polynomial test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryWitness.lean)
even for a label that never occurs. It gives the
[size estimates](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryPlans.lean)
for both libraries on every mesh. In the resulting
[criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryColumnPlans.lean)
the determinant and local tests must use these same columns. The
size bound alone does not ensure independence.

**From pivots to entries.** The real and imaginary parts of the coset
table give two rows per group element. The [ambient rank bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitWidth.lean)
therefore puts the requested width $k$ at most $2|G|$. This is an upper
bound on the number of columns we need.

Order the supplementary candidates in blocks of $s$ generators per
lift class. For a candidate family spanning the $k$ compressed rows,
the [basis selection](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisSecondary.lean)
gives a pivot $t=sa+p$ in the supplementary part. Its quotient $a$
and remainder $p$ determine the class and generator. Use group index
zero for the supplementary translations. If $P$ is the marked projector
and $E_h$ records which lift class each group element reaches in block
$h$, the [class sum](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryClassIndicator.lean)
is $|G|(P E_h)_{0,a}$.

The [reference matrix](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryEntry.lean)
multiplies this scalar by entry $(l,p)$ of the increasing polynomial
table in row $l$ of block $h$. The [pivot choices](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryPivots.lean)
preserve the selected translations. The following rank test uses this choice.

**Completing the reference matrix.** Let $H$ be the
[table of projected coefficients](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryProjectionGrid.lean)
and $U$ the increasing polynomial table. The entire supplementary
family is the [Kronecker product](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianKroneckerBlocks.lean)
$Z=H\otimes U$. In each block the
[sampling program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCandidateBank.lean)
reads exactly the entries of $Z$ at the chosen supplementary pivots.
This identity holds at every generator label on every mesh.

Let $X$ be the primary family before selection and $Q$ a linear map
to $k$ rows. Assume $QZ$ has row rank $k$ and $QX$ has rank $r$.
Select a basis from $[QX\mid QZ]$ in that order. If the first $r$
columns of the reference matrix agree with the corresponding columns
of $X$, the [rank theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCandidateRank.lean)
gives rank $k$ for the whole reference matrix. The
[general argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisGenerated.lean)
uses the readings one row at a time in a generated model. To apply it
we still need $X$ and $Q$ satisfying these rank and prefix conditions.
A nonzero determinant pairing the two sides additionally requires
control of how their readings correspond.

**Keeping the original rows.** There is a second way to select
the columns. Compute the pivots of $[X\mid Z]$ in the original row
space and retain just the first $k$. If $X$ has rank $r\le k$, the
first $r$ pivots belong to $X$. The
[prefix theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisInitial.lean)
shows that these $k$ columns remain independent even when the two
families together span only a proper subspace.

Write $B$ for the matrix of the $N$ marked filling columns. Expanding
the increasing polynomials in this basis gives
$U=BY$ up to recoding, with $Y$ of full row rank. Multiplying
$H\otimes B$ by independent copies of $Y$ therefore gives the
[same rank](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadBasisCandidateSpan.lean)
as $Z$. A single nonzero entry of $H$ suffices to
[retain the rank of $B$](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianKroneckerRank.lean).
Hence $k\le N$ and such an entry
[supply enough pivots](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCandidateSpan.lean).
The [sampling theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryInitialRank.lean)
then reduces full rank to the rank and selected readings of the
primary family. This avoids constructing $Q$. The primary matrix below
makes this comparison at the observed entries.

**Testing the marked dimension.** It is enough to exhibit $k$
products of minors and $k$ grouped inputs whose evaluations give the
identity matrix. The [dimension lemma](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianCoordinateImages.lean)
uses each column of the identity separately. The
[paired marking theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingMarkedEvaluations.lean)
shows that each such column factors through the $N$ marked coordinates.
The row selectors may be unsorted.

The [binary matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianBinaryCorner.lean)
has identity diagonal blocks. In the lower left block each pair of rows
records a bit and its complement. The principal minors are one. At a
column of height $h$, replace row $a$ by $h+2b+\epsilon$. The minor is
one if the bit indexed by $(a,b)$ equals $\epsilon$ and zero otherwise.
The [product lemmas](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBinaryFactors.lean)
then test agreement of all chosen bits.

For $m$ the near rank, $r$ the auxiliary rank, and $f$ the number of
places, the [orbit estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitBits.lean)
gives $2|G|\le 2^{(2mr)(mr)f}$. The
[selector program](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBinarySelectors.lean)
assigns $AB$ tests to consecutive slots of height $h$ in each
group. For $A\le h$ and ambient dimension at least $h+2B$, the
[comparison theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBinaryDimension.lean)
gives the identity on all $2^{ABf}$ words. The
[interval criterion](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/GaussianFillingBinaryInterval.lean)
only requires the gap between rows $h-1$ and $h$ to contain the same
interval of $AB$ slots in every group.

For the nonvanishing condition,
[extraction of a nonzero fiber](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/GaussianFiberSupport.lean)
reduces a nonzero weighted sum to a nonzero sum of weights on one
label, provided the remaining factor is constant on each label.

**Fitting the tests into the target.** Write $d=5r+1$ and
let $k_0$ be the starting rank. At height
$h=k_0+\lfloor m/2\rfloor d$ the
[midpoint bounds](Lean/IPRADerivations/Foundations/BlockMidpoint.lean)
give $2mr\le h$ and leave room for another $2mr$ rows below it.
The [row calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTargetGap.lean)
gives a common gap of at least $r^8-\lfloor d/2\rfloor$ slots,
which [covers](Lean/IPRADerivations/Foundations/EighthPowerRoom.lean)
$(2mr)(mr)$. Thus the
[certified search result](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLiftTargetDimension.lean)
has $N\ge 2^{(2mr)(mr)f}$.

This [bounds the translated orbit](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitDimension.lean)
by $k\le 2|G|\le N$ for every choice of grid. The
[rank theorem for a plan](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryOrbitRank.lean)
uses the actual width and selected rank. Its remaining matrix hypotheses
are the nonzero projected entry and the primary rank and readings.

**Finding a nonzero class.** The selected rank is positive. The
[first primary pivot](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisWitness.lean)
therefore has a nonzero entry. The primary reading transfers it to
the same row of column zero in the sampled matrix. A nonzero entry of
a [product](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/GaussianRightMapSupport.lean)
gives a nonzero summand. Applying this to the filling matrix
[recovers a nonzero coordinate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalGeneratorSelectedSupport.lean)
in the same class before filling.

Two group elements with the same lift label retain equal labels after
the chosen right translation. They therefore read the same
[response](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryActiveResponse.lean)
at every mesh. Extract a fiber of nonzero total weight and use the
identity translation to read this weight as an
[entry of the class projection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryActiveProjection.lean).
Consequently [full reference rank](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryActivePrimary.lean)
requires only the primary rank and agreement at the selected primary
columns.

**Choosing the primary matrix first.** Fix one observation and let
$r$ now denote the selected rank, with $k$ the orbit width. Form
$X$ with just $r$ columns from the signed list, without appending
generators. The pivot choices preserve both the
[translation and the address](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPrimaryAddress.lean)
for $j<r$. The [edge tests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPrimaryRange.lean)
keep these addresses in the original list at every class visited.
Thus the sampled values coincide. The equality passes through the
[marked sums](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySameObservation.lean)
and [filling](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalGeneratorSelectedReading.lean),
so the first $r$ columns of the final reference are exactly $X$.

If $X$ has column rank $r$, [each pivot position](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/SpreadBasisFull.lean)
in this prefix is unchanged. The [square test theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPrimarySquares.lean)
then gives column rank $k$ for the whole reference at the chosen
observation. It remains to establish independence of the primary
sample and the required pairing between the two sides. Full column
rank of each side separately does not ensure an invertible pairing.

**Testing the pairing at one embedding.** In the
[primary plan criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPrimaryPlans.lean)
choose the right primary sample at a single mesh and label. Compute
the supplementary pivots from this sample. The resulting signed
plan fixes the field data and the price. Its
[square tests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryColumnPlans.lean)
may use a later mesh. Their address bounds and primary independence
give a [full-rank reference](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRightFrame.lean)
$Y$ on the original rows.

At one embedding of the fixed field compare both stacks, with the
left one conjugated, to $Y$. The [inverse estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLatticeSampleFrame.lean)
specifies the required precision from the computed inverse of the
Gram matrix of $Y$. Under the quotient domain and regularity tests
this [proves nonvanishing](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolFrame.lean)
of the corrected determinant. The comparison is still a hypothesis.
A construction must supply both the rank of the primary matrix and
the approximation to $Y$ at the stated precision, together with the
arithmetic, price, local and square tests.

**Computing the comparison mesh.** The
[label criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolLabel.lean)
uses the same primary rank and plan tests. After fixing $Y$, choose
an error numerator $J$. The
[grid calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolGrid.lean)
gives a denominator $R$ and a lower bound on a fresh observation mesh.
At any mesh above that bound it suffices to find one label where
the conjugated left and ordinary right **finite tables** both agree
with $Y$ to within $J/R$ entrywise. There is no requirement that this
label have the same number as the one used to construct $Y$.

The [source bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolSources.lean)
use the two polynomial lists and the marked kernel. Exact recovery
[transfers both estimates](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolAlignment.lean)
to the fixed blocks at a
[computed solver root](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolRoot.lean).
The root, solver denominator and both block bounds are now outputs.
The comparison at this precision still needs proof.

**Comparing just the primary columns.** In the
[prefix criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPrefixPlans.lean)
both sides use the supplementary pivots of the first right sample.
Their primary addresses and translations can still differ. On the
later mesh compare each primary matrix to the first right primary
matrix, conjugating the left side. The completed reference $Y$
still determines the precision.

The [supplementary entries](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAuxiliaryEquality.lean)
are products of real class sums and integer polynomial coefficients.
They agree exactly across the two observations, including after
conjugation. Thus the [two primary comparisons](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPrefixReadings.lean)
extend to the completed matrices with [unchanged tolerance](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/GaussianMatrixFitBlocks.lean).
The primary rank and both comparisons remain obligations, together
with the arithmetic and local tests and the square estimates.

**Choosing the mesh in advance.** The
[regularity criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRegularPlans.lean)
uses a pivot matrix chosen before sampling. The right block after
completion must pass a rational rank test on its polynomial
coefficient system. This is an additional algebraic requirement.
Full rank at a single mesh alone would allow a nearly singular
sample with a very large inverse.

The [dual estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolDual.lean)
bounds the inverse Gram height uniformly at all sufficiently fine
observations. The [mesh calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPoolSingle.lean)
then uses the right sample as the common reference. Its comparison
with itself is exact. Only the conjugated left and original right
primary columns need to be compared, at one label on that same mesh.
Constructing the regular completion, proving the comparison and
paying the prime and square costs are still required.

**Exact row extension.** For matrices over a field represented by
rational blocks, [one step](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockExtension.lean)
selects a candidate row with nonzero action on the current kernel.
The [iteration](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockCompletion.lean)
preserves the original full row rank up to any target between the
initial row count and the block rank of the candidates.
[Reading each block](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockCompletionEntries.lean)
identifies the unchanged original rows and the chosen candidate indices.
For the regularity test we still have to represent polynomial columns
as these rows, establish their initial rank and realize the chosen
supplementary columns in the fixed polynomial libraries.

**Remaining identification.** In the
[finite kernel sum](../../grh/Lean/grh/src/New/Reduction/ThetaKernelExpansion.lean),
the [intermediate points](../../grh/Lean/grh/src/New/UpperBound/Objects/LiftChains.lean)
are representatives of double cosets. Construct enough rational
local data and [short frames](../../grh/Lean/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean)
to cover these points. Relate the regular matrix tests over each
rational prime to integral order congruences at all places above
it, including ramified places.

The [intermediate level](../../grh/Lean/grh/src/New/UpperBound/Size/ShortColumns.lean)
uses a last-row condition at the additional places.
[`principalLevel_le_levelX`](../../grh/Lean/grh/src/New/UpperBound/Objects/Columns.lean)
explains why the full principal condition suffices for an upper
bound. Distinct principal classes can still merge at this coarser
level. The prime ideal test now imposes the correct pattern of
rows for the [chosen generators](../../grh/Lean/grh/src/New/Reduction/Data/AdmissibleData.lean)
in the rational order. Compare its prime ideals and their reductions
with the places and residue maps of the number field. The integral
changes of basis above now cover the ramified primes as well.
The [change-of-level formula](../../grh/Lean/grh/src/Lib/Adelic/Hecke/ClassSums.lean)
applies to complete class sums and does not by itself control the
multiplicity of arbitrary frame labels. Relate the representatives
to the translation list, justify the clearing factors and verify
independence of the choices. Check the final
block lift as well. The additive translations in the kernel sum
are separate inputs. Show that the finite pairing of the adelic
inputs is represented by the computed turn modulo integers, using
the normalization in [`ψf_coe` and `ψf_eq_one_of_mem`](../../grh/Lean/grh/src/Lib/Adelic/Adeles/AdditiveCharacter.lean).
The metric separation and weighted tail estimate also remain open.

## Open steps for the theta construction

**Identify the action.** Derive the determinant products and the
specific pairing above for the translated oscillator action. Prove the
energy and contraction estimates for its matrices. Account for the
scalar prefactor, its normalization and all errors from approximating
the data by rationals. Verify the hypotheses of the shell theorem
for the particular action and its weights.

**Replace a functional by samples.** For a common translated vacuum
$f'=\rho(x)\mathrm{vac}$ the ordinary Lean lemmas
[`hasSum_dataInner`](../../grh/Lean/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean),
[`val_eq_dataInner_rho_vacElem`](../../grh/Lean/grh/src/Lib/Weil/Construction/VacuumProjections.lean)
and [`heisenbergOp_apply`](../../grh/Lean/grh/src/Lib/Weil/Construction/HeisenbergModel.lean)
suggest truncating the identity

$$
\theta(f)\overline{\theta(f')}=
\sum_\gamma \beta(y_\gamma,x) f.\mathrm{val}(x-y_\gamma).
$$

The vector $y_\gamma$ is the adelic image of the rational vector
$\gamma$. For the binary construction above, identify
the finite coordinates and their pairing with the arithmetic
programs and show that the common reference has the coded Gaussian
weights. Construct the mixed sums and
control the error in the normalized product. All mixed sums in that
identity must use the same translate.

The earlier polynomial construction is an alternative when the
coefficients lack the diagonal sign property. For a box
$|a_i|\le R$ in lattice coordinates, set $b=2R+1$ and
$j=\sum_{i<n}(a_i+R)b^i$. The origin has index $e=\sum_{i<n}Rb^i$.
A translation realizing the character $z^{j-e}$ would allow use of
the coefficient peak theorem. This requires a basis and control of
the translation and of the approximation at the selected node.

**Approximate one period.** The comparison in
[the argument for products of forms](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ProductsSpan.lean)
and the [kernel estimates](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean)
suggest taking the fixed weights from the datum at the peak and the
varying weights from its rotations with inverse character. Prove the
weight difference by cancellation of the zero-lattice terms. Then
compare the entire rotated integral with one period using invariance of
the measure. For the angular part, exhibit the translated integrand as
a shifted progression. Prove the endpoint comparison above, or use a
longer window with a uniform bound on the integrand. Show that the
cutoffs, grid and quadrature mesh can be chosen in that order without
a circular precision requirement.
