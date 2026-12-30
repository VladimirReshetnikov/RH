# Rotation averages in the ordinary RH determinant argument

The conclusion of
[`coefficients_full_of_exponential_samples`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalExponentialRank.lean)
has the form of the column rank hypothesis in
[`reference_estimate`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRepresentativeEstimate.lean).
It is a conditional iPRA derivation. Producing its inputs from the ordinary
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

The rank theorem takes $S=Rc$ and $\Lambda=R(c^e-2)$ with
$R\ge1,c\ge6,e\ge3$. It also needs a nonsingular metric and a
[recovery estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSampleMassRecovery.lean)
for a fixed full-column-rank matrix. The recovery error must fit the
rational separation bound. A large grid alone gives no such guarantee.

## Proposed construction of the inputs

These steps are open in iPRA. They indicate where to use the ordinary
Lean development and which quantitative bounds still need proofs.

**Expand the leading minors before choosing a grid.** The source
[order on the signed basis](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ExchangeData.lean)
assigns $-1-j$ on the positive side and $j$ on the negative side. The
[highest vector](../../grh/Lean/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean)
is a product of leading minors. Consider an $s$-row factor $Y$ and an
$n$-by-$s$ factor $M$ on one sign block. For a diagonal circle with
column weights $j+\delta$ the normalized minor is

$$
z^{-\sum_{i<s}(i+\delta)}
  \det(Y\,\mathrm{diag}(z^{j+\delta})M)
=\sum_{j_0<\cdots<j_{s-1}}
 z^{\sum_{i<s}(j_i-i)}\det(Y_{:,J})\det(M_{J,:}).
$$

For $z\ne0$ this follows by Cauchy–Binet. Each $j_i$ lies between
$i$ and $n-s+i$. Thus the right side extends to a polynomial of degree
at most $s(n-s)$ and its only constant contribution is the initial
segment. This works even when an intermediate leading minor vanishes.
Start from [`rectangular_cauchy_binet_all`](Lean/IPRADerivations/Analysis/LinearAlgebra/Determinants/CauchyBinet/RowCauchyBinet.lean)
and [`minor_product`](Lean/IPRADerivations/Analysis/LinearAlgebra/Fillings/TerminalFillingMinorAction.lean).
One must still identify the translated oscillator action with these
factors and show that the quadratic exponential has positive circle weights.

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
$\gamma$. The same vacuum must work throughout the comparison.
A possible lower bound for its theta value comes from averaging the
squared norm over a finite dual lattice grid. This requires finite
character cancellation, a tail estimate for the surviving sublattice,
and control of phases across the chosen representatives.

**Approximate one period.** The comparison in
[the argument for products of forms](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ProductsSpan.lean)
and the [kernel estimates](../../grh/Lean/grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean)
suggest taking the fixed weights from the datum at the peak and the
varying weights from its rotations with inverse character. Prove the
weight difference by cancellation of the zero-lattice terms. Then
compare the entire rotated integral with one period using invariance of
the measure. Rational rotations do not generally form an exact finite
cyclic group. A reindexing argument must account for the error when an
angle wraps around. The proof must also show that all cutoffs and
quadrature meshes can be chosen without a circular precision requirement.
