# One local trace filter for the ordinary RH determinant argument

For a tested prime $q$, the finite iPRA result is
[`traceApproximation_of_listed`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnListedTrace.lean).
It takes one table of signed rational weights and two estimates on
sums of those weights. **Constructing this table for the actual
operators and proving both estimates remain open.** This note records
why a single height cutoff may suffice and what a proof would have to
supply.

## What the filter proves

Let the positive matrix size be $d$, the rational basis size of the field be
$h$, and the number of prototypes be $L$. Take $dh\ge 1$. Fix a resolved family and
choose $a$ at least its [shared depth](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSharedDepth.lean).
Use a normalized eigenrow at precision at least

$$
b = 2(4a+1)+(dh)^2.
$$

For each matrix residue modulo $q^b$, keep its weight exactly once
if it is invertible modulo $q$ and the residues of its first
$d+a$ power traces agree with those of some listed evaluation.
Otherwise give it weight zero. The [residue theorem](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedListedResidue.lean)
allows any integral representative.

Why is a trace match enough? The local evaluation is a quotient of the
full rational action modulo a prime power. Changing the action on this
quotient changes the ambient power traces by exactly the difference on
the quotient modulo that power. After polynomial evaluation, the
[quotient argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCharacteristicQuotient.lean)
and the [precision calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedScalarRelationDepth.lean)
give the required characteristic relation. The extra $(dh)^2$ digits
cover the divisions in the Newton recurrence, including small primes.

Consequently [each retained unit belongs to one chart](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedScalarMatch.lean).
This applies even if different global polynomials have the same local
signature. A collision cannot invalidate coverage or duplicate a weight.

The [trace extension](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCommonSignatures.lean)
recovers every power trace from the first $d$ rational power traces.
Together with [the local unit test](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedTraceInvertible.lean),
this makes the [filter constant on a trace class](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedListedInvariance.lean).
In particular, the [change of coordinates](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedListedChart.lean)
allows the signature to be tested in the scaled cell while the weight
is read at the original matrix code.

## The two estimates

Fix the positive [trace scale](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTraceApproximation.lean)
$T$ before choosing the family. Use the same filtered table in both tests.

| Test | Required error |
| --- | --- |
| [Coarse comparison](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSampleTrace.lean) at every requested residue against the actual fixed trace | At most $1/(2T)$ |
| [Cell comparison](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnMatchedCells.lean) between each selected scaled cell and the standard cell of its least conjugate | At most $1/D$, with $D=\mathrm{cellPrecision}(q,a,d,L,2T)$ |

There is no separate bound on individual discarded weights in this criterion.
For all tested slots and the specified products of operators,
[the finite precision argument](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTracePrecision.lean)
then gives exact shifted row membership. This is one input to the
[determinant route](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryDeterminantInputs.lean).

## Comparing cells by paired matrix products

Write $P=BC+q^a DU$ for the change of frame and $R=q^aP^{-1}$.
Both are integral at $q$. For $X$ in scaled coordinates and $Y$ in
original coordinates, form [two indices](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedFrameKeys.lean)
by taking all entries modulo $q^b$.

$$
s(X)=(PX,XR),\qquad t(Y)=(YP,RY).
$$

Exact conjugacy gives $s(X)=t(Y)$. Conversely, suppose the indices
match. Cancelling $P$ in the first congruence costs $a$ digits.
Since $b\ge a+(5a+1)$, this recovers the scaled residue of $Y$
at the cell depth. The second congruence lets us compare traces
without that loss. For $E=BC$ and $H=DU$ the
[frame identities](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFrameRetractions.lean)
give $EP+RH=PE+HR=I$. Thus for each positive $n$,

$$
\begin{aligned}
\operatorname{tr}(X^n)
  &=\operatorname{tr}(EPX^n)+\operatorname{tr}(X^n RH)\\
  &\equiv\operatorname{tr}(EY^n P)+\operatorname{tr}(RY^n H)\\
  &=\operatorname{tr}(Y^n)\pmod{q^b}.
\end{aligned}
$$

The [two tests](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedKeySelection.lean)
therefore agree at a common index. For every selected lift,
[an opposite lift exists](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedKeyPartners.lean).
There can be several lifts with the same index. If the table is central
on units, [the standard mass](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedListedOrbit.lean)
can be read at the given unit code instead of its least conjugate.

The [raw balance condition](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedKeyBalance.lean)
requires, at each index $k$ reached by the source cell,

$$
\sum_{s(X)=k} W(X)=\sum_{t(Y)=k} W(Y).
$$

These are sums over **all** matrix codes in each fibre, before applying
the list or cell tests. The [raw sum](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedKeySum.lean)
is independent of the prototype list. A retained lift on either side has
a partner, and matching indices give the same decision. Using that partner
shows every lift with the same index is retained on both sides. Hence
[the two filtered masses agree](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedBalancedMass.lean).
Centrality on units then gives the [lattice comparison at every positive precision](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTableBalances.lean).

In particular, [`traceApproximation_of_balances`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnBalancedTrace.lean)
requires only the coarse estimate in addition to the field, row, family,
depth, centrality and raw balance hypotheses.

## Comparing the sums by transfer matrices

For a selected $X$, the chart gives an explicit $Y$ at the same
index. Both are invertible. Left multiplication by $X$ and $Y$
permutes the full matrix ring. The matching equations give

$$
s(XZ)=s(X)\iff s(Z)=s(I),\qquad
t(YZ)=t(Y)\iff t(Z)=t(I).
$$

For example, $PXZ=PX$ reduces to $PZ=P$ by cancelling $Y$ on the
left of $YPZ=YP$. The other component reduces to $ZR=R$ by cancelling
$X$. Thus [raw balance is equivalent](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedIdentityBalance.lean)
to equality of two sums with fixed index tests,

$$
\sum_{s(Z)=s(I)} W(XZ)=\sum_{t(Z)=t(I)} W(YZ).
$$

Take $W(g)=c\,\operatorname{tr}(F\rho(g))$ for a multiplicative
rational matrix action $\rho$ on the packed matrix ring. Commuting
$F$ with the action gives [centrality](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedTraceAction.lean).
Write $S$ and $T$ for the sums of $\rho(Z)$ over the two respective
identity tests. A [sufficient transfer](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedActionBalance.lean)
consists of matrices $A,B$ satisfying

$$
AB=S,\qquad BA=T,\qquad FA=AF,\qquad \rho(X)A=A\rho(Y).
$$

The trace of $F\rho(X)AB$ equals the trace of $F\rho(Y)BA$ by cyclicity.
The [cell criterion](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedChartTransfers.lean)
asks for one pair $A,B$ per selected cell that works for all its
representatives. The two actions in a signed difference can have
different dimensions, normalizations and transfers.
[`traceApproximation_of_transfers`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTransferTrace.lean)
derives the fixed trace approximation from these hypotheses and
the coarse estimate, given the same field, row, family and depth data.

## From fixed spaces to transfers

The finite calculation needs one equivariant isomorphism per frame.
It no longer requires a separate proof of the product identities for
each cell. The reduction uses three facts proved in iPRA.

1. **Both identity fibres have the same positive order $r$.** The unit
   belongs to both. In the notation of the split frame, put
   $G=BB^\top+DD^\top$ and $G^{-1}=C^\top C+U^\top U$.
   [The frame identities](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFrameAdjoint.lean)
   show that $Z\mapsto GZ^\top G^{-1}$ fixes both $P$ and $R$.
   It reverses products, so it
   [exchanges the two tests](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedAdjointIndex.lean).
   This permutation of the full matrix ring gives
   [equality of counts](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedIdentityOrder.lean)
   without having to compute either order. The permutation alone says
   nothing about the weights.
2. **The averages project onto the fixed spaces.** Every member of
   either identity fibre is [invertible](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedIdentityUnits.lean).
   Its left action permutes that fibre and therefore
   [fixes the columns of the sum](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedIdentityInvariant.lean).
   Conversely, summing the actions on common fixed columns multiplies
   them by $r$. Consequently
   [the two averages](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedIdentityProjections.lean)
   $S/r$ and $T/r$ are idempotent and fix exactly the respective
   common fixed columns.
3. **The sums commute with the representatives.** Left and right
   translation both send the unit test to the test at the
   representative, using different components of the matching
   equation. Thus $\rho(X)S=S\rho(X)$ and $\rho(Y)T=T\rho(Y)$
   [for the chosen partners](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedMatchedCommutation.lean).
   The test $F$ [commutes with both sums](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCommutingTest.lean)
   since it commutes with every action.

Suppose $E$ sends target-fixed columns to source-fixed columns and $D$
goes the other way. Require them to be inverse on these spaces. On
target-fixed columns require $FE=EF$ and $\rho(X)E=E\rho(Y)$ for
matching units. Then use

$$
A=ET/r,\qquad B=DS.
$$

For example, $TDS=rDS$ since $DS$ has target-fixed columns, and
$EDS=S$ since $S$ has source-fixed columns. Thus $AB=S$. The
[reverse product](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRangeTransfer.lean)
gives $BA=T$ by the same reasoning. Commuting $F$ and $\rho(Y)$
through $T$ extends the two intertwining identities to all columns.
The [chart theorem](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedFixedEquivalence.lean)
applies this construction simultaneously to every selected cell.

## Application to the local representation

A proposed construction at a split place uses the principal subgroup $K_b$ at depth $b$. Put
$M=K_b(P^{-1}K_bP)$ and $M'=PMP^{-1}$. In the frame basis the expected
identity fibres are $M/K_b$ and $M'/K_b$. Indeed, in coordinates
$P=\operatorname{diag}(I_u,q^a I_v)$, the equations $PZ=P$ and
$ZR=R$ modulo $q^b$ leave only the lower left block free. Its entries
are multiples of $q^{b-a}$, so the expected order is $r=q^{auv}$.
The other test leaves the upper right block free with the same order.

On the corresponding fixed spaces take $E=\rho(P^{-1})$ and
$D=\rho(P)$. This needs an ambient local action since $P$ need not
be an integral unit. The outstanding steps are to identify the two
fibres with the subgroup quotients, prove that conjugation by $P$
gives the required equivariance for matched units and the away test,
check the action convention, and justify passing from the actual
traces to rational data. The finite argument does not require the
explicit formula for $r$.

For an extension of the finite action by zero off the units,
the packed proofs already give [closure under multiplication](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedShearFrame.lean)
and show that each factor of an invertible product is invertible,
both on the [left](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSingularRight.lean)
and on the [right](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedFrameFactor.lean).

## Proposed construction of the weights

1. **Work at the original level first.** Identify each fixed trace
   with the normalized difference of the two geometric distributions.
   Keep the away test, real kernel, signs, coordinate functional and
   volume normalization fixed while varying the tested slot. Check the
   inverse transpose in `tupleDual` against the action convention.
   The source [volume and trace identity](../../grh/Lean/grh/src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean)
   has hypotheses on the kernel and level that must be verified here.
2. **Choose a common height cutoff for the coarse tests.** Require an
   effective bound of $1/(4T)$ for the normalized contribution of
   *every subset* of the omitted reducible polynomials at every coarse
   test. An absolute tail bound would suffice. A bound only on the signed
   sum of the entire tail could conceal cancellation. Establish the
   [irreducible comparison](../../grh/Lean/grh/src/Lib/Adelic/TraceFormula/TraceComparison.lean)
   polynomial by polynomial and handle proper powers at an auxiliary place.
3. **Build prototypes for the retained reducible polynomials.** Verify
   the resolved-family hypotheses and choose the row compatibly with
   the tested split embedding. Every retained contribution must have a
   listed signature at depth $b$. The filter is constant on each
   characteristic polynomial among local units. Its complement thus
   omits only a subset of the reducible tail and whole irreducible
   classes that cancel. This is where a second height cutoff could be
   avoided. No separation of the retained list from all other polynomials
   modulo $q^b$ is required.
4. **Evaluate the filtered distribution on residue classes.** At level
   $b$ take one mass per unit coset, using the original normalization.
   For the cell identity, conjugate the whole filtered test in the
   ambient local group. A fractional change of basis need not permute
   the individual level-$b$ cosets. A selected cell is read at
   $e=5a+1$, and $b\ge e+a$ covers the loss in the change of
   coordinates. The [cell calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedChartPush.lean)
   gives integrality and the prescribed original residue at every
   integral rational lift of the selected code.
   The [source geometric identities](../../grh/Lean/grh/src/Lib/Adelic/TraceFormula/ReduciblePolynomials.lean)
   include `geometricSide_translate` for any set of polynomials.
   A proof still needs the chart and standard tests as actual test
   functions with the specified orientation and support.
5. **Allow for rounding.** If there are $N$ residues, choose rational
   approximations with individual error at most $\varepsilon$ and
   $N\varepsilon\le\min(1/(4T),1/(2D))$. A coarse sum changes by
   at most $N\varepsilon$. A difference of two cell sums changes
   by at most $2N\varepsilon$. This would meet both bounds given
   the preceding tail estimate and an exact cell identity.
   Independent rounding need not preserve exact raw balances or
   centrality. Use the two-estimate theorem in that case. The exact
   balance route needs a rational table satisfying the linear identities
   simultaneously.

The geometric results linked here are in the ordinary Lean development.
In particular, qualitative convergence in `hasSum_geometricSide` supplies
no explicit iPRA tail bound. The outstanding arithmetic work includes a
justification in the weak theory or its formalized models for the choices
and comparisons above.
