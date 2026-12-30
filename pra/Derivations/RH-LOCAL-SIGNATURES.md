# One local trace filter for the ordinary RH determinant argument

For a tested prime $q$,
[`traceApproximation_of_listed`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnListedTrace.lean)
takes one table of signed rational weights and two estimates on
sums of those weights. A second criterion,
[`traceApproximation_of_signatureEstimates`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSignatureTrace.lean),
computes the weights from two actions. Level extensions give the
cell identities, and a finite expansion with explicit error bounds
gives the coarse comparison. The [omitted-residue criterion](#comparing-only-the-omitted-residues)
also works with a single total error bound on discarded residues.
The [regular test](#an-explicit-test-for-the-generator-powers)
achieves the exact unfiltered comparison for the generator powers.
A [direct matrix test](#computing-the-weights-from-the-filtered-equations)
also gives both comparisons from a single residual bound.
An [exact test per section](#one-exact-test-per-section) uses a single
column of coefficients with zero sums on every proper radical.
**Proving the comparison for the actual operators remains open.**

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

## Computing the weights from the filtered equations

Fix the family, its depth, the eigenrow and the first $N$ deep
matrix codes. Let $H$ be the column of signed fixed traces, one
entry per coarse tuple. Two rational matrices act on the same
column $W$ of $N$ unknown signed weights.

* In the [coarse matrix $C$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCoarseConstraints.lean)
  a row selects the listed codes that reduce to the dual tuple.
  Its [product with $W$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCoarseMaskRead.lean)
  is the filtered coarse integral.
* In the [constraint matrix $D$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedMassConstraints.lean)
  a row subtracts the standard cell selector at the least conjugate
  from the scaled cell selector. Both selectors include the listed
  filter. A row with no chart hit is zero. Thus $DW=0$ gives the
  [cell comparison at every positive precision](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnMassLattice.lean).

Write $A^-$ for the computed inner inverse, so $AA^-A=A$. Set

$$
K=I-D^-D,\qquad B=CK,\qquad W=KB^-H,\qquad E=(I-BB^-)H.
$$

Then $DW=0$ and $H-CW=E$. The
[general solution theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalConstrainedImage.lean)
also proves necessity for the exact system. Any solution $W'$ with
$DW'=0$ satisfies $KW'=W'$, so $CW'=H$ implies $H$ lies in the
image of $B$. Hence the [exact image test](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnFilteredImage.lean)
is equivalent to $E=0$.

For the RH application the weaker condition $|E_i|\le 1/(2T)$
for every $i$ suffices. The theorem
[traceApproximation_of_filteredResidual](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnFilteredResidual.lean)
uses this bound directly. It retains the field, precision, eigenrow,
family and depth hypotheses. This route needs neither a level
extension nor an estimate for discarded classes. The remaining
problem is to choose arithmetic data and prove the bound for every
required signed trace column.
For a comparison with other weights, the particular inner inverse
used here matters. It gives an [orthogonal projection](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalImageResidualEnergy.lean)
$P=I-BB^-$. Whenever $DW'=0$, we have $PCW'=0$, hence
$E=P(H-CW')$. By [contraction in the identity metric](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalConstrainedLeastSquares.lean),
the [computed weights minimize total squared trace error](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnFilteredLeastSquares.lean),

$$
\sum_i |E_i|^2 \le \sum_i |H_i-(CW')_i|^2.
$$

This comparison has no factor depending on $N$. It does not imply
optimality for the largest absolute entry. The
[sum of rational squares](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnEnergy.lean)
bounds each square separately. In particular
[one feasible column suffices](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnFilteredEnergy.lean)
if

$$
DW'=0,\qquad \sum_i |H_i-(CW')_i|^2\le\frac{1}{(2T)^2}.
$$

For the [ordinary determinant comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTraceDeterminant.lean),
the two generator cuts and their restrictions to the means are
still hypotheses. With those supplied, it suffices to obtain
the [trace approximations for the generator powers](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTraceGenerators.lean).
The lists may vary with the power, the slot and the other fixed
coordinates. Each section uses its own precision $T$.

## One exact test per section

There is also a route that bypasses the choice of a filtered list.
Fix the other coordinates. Let $U_i$ and $V_i$ act on the two spaces
as the marked coordinate $i$ varies, and let $X,Y$ be the products
to compare. Form the [signed trace column](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotTraceGap.lean)

$$
H_i=\operatorname{tr}(U_iX)-\operatorname{tr}(V_iY).
$$

Write $R$ for the radical Gram matrix, $R^-$ for its inner inverse
and $P=I-R^-R$. Choose the column $w=PP^\mathsf{T}H$.
Then $Rw=0$. The order of these factors matters because $P$
need not be symmetric. The [kernel test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelTest.lean)
reduces row membership of $H^\mathsf{T}$ in $R$ to one comparison,

$$
\operatorname{tr}\!\left(\left(\sum_i w_i U_i\right)X\right)
=\operatorname{tr}\!\left(\left(\sum_i w_i V_i\right)Y\right).
$$

Indeed the difference is $H^\mathsf{T}w=\|P^\mathsf{T}H\|^2$.
If this is zero then $H^\mathsf{T}=H^\mathsf{T}R^-R$.
[Transposing the column](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotTraceRows.lean)
gives the required section. Applying the test to all fixed
coordinates supplies the [tensor slot rows](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotKernelSections.lean).

The computed $w$ satisfies [all the radical cancellations](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalWeightCancellation.lean).
For every $0<b<d$ and all $g,x$, the sum of $w_{g^{-1}u^{-1}x}$
over the width-$b$ radical parameters $u$ vanishes.
A [sufficient comparison on generators](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotCommonWeights.lean)
would identify the two weighted traces for each paired operator
against every column with these cancellations. It then suffices to
express $X,Y$ in the paired families with **the same coefficients**.
Cyclicity and linearity of the trace give the comparison for $w$.

### Reusing the comparison for every pair of powers

The products in the determinant argument have the form $A^iT^{k+1}$
and $B^iS^{k+1}$. For a fixed pair of families $(F_j,G_j)$, the
[transition criterion](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotMixedMoments.lean)
has three algebraic inputs.

* Expand $T$ and $S$ with a common coefficient vector in the two
  families. Both must commute with the respective regular actions.
* Give a common table $D$ for right multiplication by $A,B$,
  meaning $F_j A=\sum_h D_{jh} F_h$ and $G_j B=\sum_h D_{jh} G_h$.
* Give a second common table for right multiplication by $T,S$.

With the generator comparison above, these inputs work for every
$i,k$. To see why the first operator needs no initial expansion,
write $P_w=\sum_i w_i U_i$ and look at the first space. Cyclicity
and $TP_w=P_wT$ give

$$
\operatorname{tr}(P_w A^i T^{k+1})
=\operatorname{tr}(T A^i T^k P_w).
$$

Start with the expansion of $T$ and apply the two tables.
[Mixed moments](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMixedCharacterMoments.lean)
formalizes this argument without assuming $AT=TA$. The test column
$w$ can still depend on both exponents.

For the [ordinary query](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTableDeterminant.lean),
the symmetrization introduces one further table, for right
multiplication by the adjoint of $A$ on the selected span and by
the corresponding adjoint on the other span. The identity
$(A^i)^\dagger=(A^\dagger)^i$ lets the same three tables serve
at every degree. Only $T,S$ require a common initial expansion.
The cuts supply commutation for the extended operators. The
[character tests](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotFamilyTests.lean)
use every admissible $w$, so the hypotheses are independent of
both exponents.

Two arithmetic steps remain on this route. Construct the three
tables and the initial expansion for the actual cuts. Prove the
trace identity on the paired generators using the radical
cancellations. Commutation with the regular action alone allows
different scalars on the two spaces, so it cannot establish the identity.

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

There is a stronger converse if both lifts may change. Keep $E=BC$
and $H=DU$ in the following [simultaneous correction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntertwiningCorrection.lean).

$$
X'=XEP+RYH,\qquad Y'=PXE+YHR.
$$

Since $PR=RP=q^a I$, expanding gives $PX'=Y'P$ and $X'R=RY'$ exactly.
By the two frame identities,

$$
X'-X=(RY-XR)H,\qquad Y'-Y=(PX-YP)E.
$$

Thus both changes [vanish modulo the full $q^b$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCorrectionPrecision.lean).
The construction uses only integral sums and products. It works even
when $b<a$. In particular, for bounded codes $x,y$ the theorem
[`frameKeys_iff_conjugateLifts`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedConjugateLifts.lean)
proves in iPRA that their indices match exactly when they admit
$q$-integral rational lifts $X',Y'$ satisfying $X'=P^{-1}Y'P$.
This leaves the earlier cancellation estimate useful when the original
lift $Y$ must stay unchanged.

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

## Constructing the inverse from the source projection

[`chartTransfers_of_lifts`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLiftTransfers.lean)
requires only the forward map $E$ in addition to the chart, action and
commuting test data. It suffices to check four conditions.

1. $E$ is injective on target-fixed matrices.
2. Every source-fixed matrix has a target-fixed preimage under $E$.
3. $FE=EF$ on target-fixed columns.
4. $\rho(X)E=E\rho(Y)$ on those columns for integral lifts with
   $PX=YP$ and invertible residues. The action reads the residues.

The [simultaneous correction](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLiftEquivariance.lean)
extends the fourth condition to all matching unit codes. Pairing each
source identity code with the target identity then
[puts the image of $E$ in the source fixed space](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedFixedImage.lean).
Here $\rho(I)$ fixes target-fixed columns by definition.

Let $J=S/r$ be the source projection. Use the second condition once,
to find a target-fixed $D$ with $ED=J$. For each source-fixed $X$,
the columns of $DX$ are target-fixed and $EDX=JX=X$. For each
target-fixed $Y$, both $DEY$ and $Y$ are target-fixed with the
same image $EY$. Injectivity gives $DEY=Y$. This
[constructs the inverse](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedFixedBijection.lean)
needed for the two transfers.

## Application to the local representation

Let $K_b$ be the principal subgroup at depth $b$. We now have an
[exact description of both identity fibres](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedIdentityLifts.lean)
in terms of rational lifts. A source code belongs to its identity
fibre exactly when it has a lift $X'$ with $PX'P^{-1}\equiv I$
modulo $q^b$ and both matrices integral at $q$. For a target code
the condition is $P^{-1}Y'P\equiv I$ with the same integrality
requirements. The opposite lift is constrained only modulo $q^b$.

The [principal congruence calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalConjugation.lean)
shows that the integrality conditions hold automatically when we
start from a principal matrix at depth $b$. In either direction
the conjugate is congruent to $I$ to at least $b-a$ digits. Thus
[the full principal subgroup acts on the opposite fixed space](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedPrincipalAction.lean)
through matrices fixing every column there.

### Two embeddings at a higher level

Write $\rho$ for the action at depth $b$ and $\sigma$ for operators
on a common larger space indexed by residues at depth $b+a$.
In this section $S,T$ denote embeddings. Let $C,D$ be retractions
with $CS=DT=I$. For locally integral $X,Y$ satisfying $PX=YP$ with
invertible residues, the [compatibility conditions](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedAmbientAction.lean)
are

$$
\begin{aligned}
\sigma(X)S &= S\rho(X), & C\sigma(X) &= \rho(X)C,\\
\sigma(X)T &= T\rho(Y), & D\sigma(X) &= \rho(Y)D .
\end{aligned}
$$

Require the analogous identities for a common away operator inducing
the same test on both copies. The projection $SC$ must fix columns
invariant under $\sigma(K_b)$ and $TD$ must fix columns invariant under
$\sigma(P^{-1}K_bP)$. These conditions use rational matrix lifts.

Take a target-fixed matrix $Z$. For any $X\in K_b$, the residue of
$Y=PXP^{-1}$ belongs to the target identity fibre. Thus
$\sigma(X)TZ=T\rho(Y)Z=TZ$, so $SCTZ=TZ$. Applying $D$ gives
$(DS)(CT)Z=Z$. The [reverse calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedAmbientInverse.lean)
starts at a source-fixed matrix. This constructs the
[comparison maps $CT$ and $DS$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedAmbientEquivalence.lean)
without requiring a matrix for $\rho(P^{-1})$ at the original level.

A [level extension](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLevelExtension.lean)
keeps $\sigma,S,C$ and the larger test fixed. Only the second copy
$T,D$ needs to be supplied for each admissible frame. This works
[throughout the table](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnAmbientTransfers.lean).
Theorem [`traceApproximation_of_extensions`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnAmbientTrace.lean)
uses one such extension per sign, together with the original
multiplicative actions, commuting tests, signed weights, arithmetic
data and coarse estimate. The remaining representation problem is
to realize these hypotheses for the actual operators in the weak
theory, with the correct dual action and normalized rational traces.
The finite calculation alone supplies no coarse error estimate.

For an extension of the finite action by zero off the units,
the packed proofs already give [closure under multiplication](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedShearFrame.lean)
and show that each factor of an invertible product is invertible,
both on the [left](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSingularRight.lean)
and on the [right](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedFrameFactor.lean).

## Comparing the two expansions by signature

Take the [difference](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDifferenceTable.lean)
of the two normalized trace tables supplied by the actions. For each
tested tuple $v$, apply the coarse selector at `tupleDual` of $v$ to
the raw signed weights. Compare these terms with a finite expansion
$F_i(v)$ for $0\le i<N$. Give each expansion term a local matrix
representative independent of $v$.

On both sides assign each listed unit [one index](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSignatureIndex.lean)
$j<L$ by looking up its signature. Assign index $L$ to every other
matrix. Write $A_j(v)$ for the sum of the selected raw weights at
index $j$ and $B_j(v)$ for the sum of the $F_i(v)$ there. By
[truncating the grouping](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalTruncatedGrouping.lean)
to $j<L$, the [first total](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedListedCoarseSums.lean) is the
filtered coarse integral and the [second](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSignatureGrouping.lean)
is the retained expansion. Repeated signatures do not duplicate terms.
Both identities also hold for $L=0$.

Require that for $i<\min(N,L)$ the representative is a unit
matching the signature of row $i$. Then [every omitted term](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSignatureTail.lean)
has $i\ge L$. A tail term may still match a listed signature.
For the fixed trace $H(v)$, the [sufficient estimates](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSignatureEstimate.lean)
at scale $2T$ are

$$
\begin{aligned}
\left|H(v)-\sum_{i<N}F_i(v)\right| &\le \frac{1}{4T},\\
\sum_{i<N}E_i(v) &\le \frac{1}{8T},\\
|A_j(v)-B_j(v)| &\le \frac{1}{8(L+1)T} \qquad (j<L).
\end{aligned}
$$

Here $E_i(v)$ is nonnegative for all $i<N$ and bounds $|F_i(v)|$ for $L\le i<N$.
The [sum of these errors](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSignatureError.lean) is at most
$1/(2T)$. The number of deep residue classes does not enter the
accuracy required per signature. The remaining arithmetic comparison
must justify the grouped differences even when several polynomials
share a signature.

### Cancellation by characteristic polynomial

For rational matrices, the first $d$ power traces determine the
characteristic coefficients. The [converse](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTracesFromCoefficients.lean)
also holds in iPRA. To recover the trace of power $j$, apply Newton's
identity at $j$ and remove the terms involving powers $1$ through
$j-1$. The remaining multiplier is the leading coefficient one.
No invertibility hypothesis enters this argument.

Let $X_i$ be the local matrix for term $i$ and let $c(i)<M$ be
its class number. Give each
occupied class $k$ a matrix $R_k$ integral at $q$. Require that the
matrix of term $i$ is integral at $q$ and has the same characteristic
coefficients as $R_{c(i)}$. Then the [signature index](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSignatureInvariance.lean)
of term $i$ equals that of $R_{c(i)}$, including when the filter
rejects the class. Write $s$ for this index. The
[two-stage grouping](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCharacteristicClasses.lean) gives

$$
\sum_{i<N,\ s(X_i)=j} w_i =
\sum_{k<M,\ s(R_k)=j}\ \sum_{i<N,\ c(i)=k} w_i .
$$

The [replacement and cancellation theorems](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedClassCancellation.lean)
allow a single weight per class equal to its signed total. In
particular, if the total is zero separately for each class, every
signature sum vanishes. This applies even when two classes collide
at the chosen precision. An application to the geometric expansion
still needs the classwise equalities for its actual weights and
control of the omitted tail.

## Comparing only the omitted residues

Theorem [`traceApproximation_of_omissionEstimates`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnOmissionTrace.lean)
uses a finite expansion with one integral local matrix $X_i$, a
class $c(i)<M$ and a signed rational weight $w_i(v)$ per term.
Only the weights and the error bounds may vary with the tuple $v$.
Let $W_r(v)$ be the unfiltered signed trace weight at deep residue $r$
after applying the coarse selector at `tupleDual` of $v$. Form the
two tables

$$
A_k(v)=\sum_{c(i)=k} w_i(v),\qquad
B_r(v)=\sum_{X_i\bmod q^b=r} w_i(v).
$$

A single residue can contain terms from several different classes.
The [unfiltered totals](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedExpansionTotals.lean) of the two
tables agree. For $A$ use the class representatives $R_k$ as above.
For $B$ use the canonical lifts of the residues. Their
[filtered totals](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedExpansionMarginals.lean) agree too.
Thus the omitted sum of $B$ equals the omitted sum of $A$.

Keep the hypotheses on the actions, extensions and arithmetic
data. For $k<\min(L,M)$ require that $R_k$ is a unit matching
the signature of row $k$. At trace scale $T$, the
[comparison for each tuple](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnOmissionEstimates.lean)
then uses three bounds. Let $D$ be the set of discarded residues.

| Quantity | Upper bound |
| --- | --- |
| Absolute difference between the fixed trace and $\sum_r W_r(v)$ | $1/(4T)$ |
| $\sum_{L\le k<M}\lvert A_k(v)\rvert$ | $1/(8T)$ |
| $\sum_{r\in D}\lvert W_r(v)-B_r(v)\rvert$ | $1/(8T)$ |

The last two sums can use nonnegative rational upper bounds
term by term. Absolute values on the class side come **after**
summing the signed weights in each class. On the residue side
[only discarded codes need comparison](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/RationalIdentities/RationalOmissionError.lean).
The [loss in the raw sum](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedOmissionEstimate.lean) is at most
$1/(4T)$, so the [filtered comparison](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedOmissionComparison.lean)
costs at most $1/(2T)$. This avoids a separate precision requirement
for each signature. Establishing the three bounds for the geometric
expansion remains an arithmetic problem.

## When the unfiltered comparison is exact

Theorem [`traceApproximation_of_slotCompressions`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompressedTrace.lean)
eliminates the first error in the table under a simultaneous
matrix factorization. It retains the arithmetic, extension and
signature hypotheses. Here is the condition for one sign.

Fix all coordinates except the marked slot. Let $L_i$ be the
regular action [at the resulting index](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotCompression.lean)
when the slot has value $i$, and $X$ its fixed test. Let $U$ be
the test on the deep space. Write $B(i)$ for the
[normalized sum](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseOperator.lean)
of deep action matrices whose reduction modulo $q$ is
`tupleDual q d i`. If the deep and regular dimensions are $m$
and $k$, choose rational matrices $S$ of size $m\times k$
and $D$ of size $k\times m$, independent of $i$, satisfying

$$
DUS=X,\qquad UB(i)=USL_iD\quad\text{for every }i.
$$

[Cyclicity of the rectangular trace](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTraceCompression.lean)
gives $\operatorname{tr}(UB(i))=\operatorname{tr}(L_i X)$.
The maps need no inverse relation. Applying the identity for
each sign and [subtracting](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompressedComparison.lean)
gives the fixed trace exactly. Each of the two remaining sums
in the table may now be as large as $1/(4T)$. The construction
of compatible deep actions and maps and the two arithmetic
estimates remain open.

### Reduction to the identity fibre

Theorem [`traceApproximation_of_exactSlotTraces`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompressedTrace.lean)
uses the scalar identity separately for each sign. Thus one sign
can use compression and the other the following construction.

Write $J$ for the sum of actions over all deep indices that
reduce to the identity modulo $q$, multiplied by the same
scalar $c$ used in $B(i)$. Let $g_i$ be the
[entrywise lift](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseLift.lean)
of the inverse matrix `tupleDual q d i`. Its left translation
permutes the deep indices and [carries the identity fibre](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseTranslation.lean)
onto the fibre of that inverse. Multiplicativity gives
[$B(i)=A(g_i)J$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseAction.lean).
Commutation with the away test then gives
[$UB(i)=A(g_i)UJ$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotLift.lean).

For [dual transfer](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotDuality.lean),
choose $m\times k$ maps $H,R$ and a $k\times m$ map $D$ satisfying

$$
UJ=HD,\qquad DR=X^\top,\qquad A(g_i)H=R L_i^\top\quad\text{for every }i.
$$

The two maps $H,R$ can differ because $L_i$ also acts on the
other coordinates. The [rectangular trace identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDualTraceTransfer.lean)
gives

$$
\operatorname{tr}(UB(i))=\operatorname{tr}(R L_i^\top D)
=\operatorname{tr}(L_i^\top X^\top)=\operatorname{tr}(L_i X).
$$

This leaves one sum $J$ and the relations on the columns of $H$.
The factorization still imposes rank conditions. In particular
$\operatorname{rank} X\le m$. The proof does not identify $J$
with a projection or assume a particular normalization of $c$.

### Splitting the fixed space before applying the test

Let $K$ be the set of deep matrices reducing to the identity.
The identity itself belongs to $K$. Each member is invertible,
and its action [fixes every column of the sum](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseInvariants.lean).
For $c=1/|K|$, [the operator $J$ is a projection](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseProjection.lean)
onto the common fixed space. For any $c$, its columns still lie
in that space.

The [splitting criterion](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotSplitting.lean)
starts with $m\times k$ maps $E,V$ and a $k\times m$ map $C$.
Require $EC$ to act as the identity on the common fixed space and

$$
JV=V,\qquad CUV=X^\top,\qquad A(g_i)E=V L_i^\top\quad\text{for every }i.
$$

The first requirement implies $J=ECJ$. Since $U$ commutes with
the deep actions, [it commutes with $J$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseSplitting.lean)
and $JUV=UV$. Thus $H=UE$, $D=CJ$ and $R=UV$ satisfy the three
dual transfer identities. For $c=1/|K|$, the condition $JV=V$
just places the columns of $V$ in the common fixed space.
For other normalizations this equality needs a separate check.

The splitting requires the common fixed space to have dimension
at most $k$. Even with that dimension bound, the construction
must produce the correct regular action and the specified test
$X$ simultaneously.

### Separating the marked coordinate

For fixed complementary coordinates write $B=L_0$, where zero
is the identity rank at the marked slot. Let $M_i$ act by $i$
at that slot and by the identity elsewhere. The
[index calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotProduct.lean)
and [regular action](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRegularSlot.lean)
give $L_i=M_iB$ and $BB^\top=I$. In particular
[$B L_i^\top=M_i^\top$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotSeparation.lean).

Set $W=UJ$. Theorem
[`slotDuality.of_axis`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotAxis.lean)
uses the following identities.

$$
W=HD,\qquad (DH)B=X^\top,\qquad A(g_i)H=H M_i^\top .
$$

Taking $R=HB$ gives the dual transfer above. The last equation
no longer mentions the other coordinates. The middle equation
still depends on them, and the away operator can depend on them
as well.

For tuple rank $w$, let $F_w$ act by a deep lift of its forward
matrix. On the right of each product keep the identity sum $J$.
Two deep invertible lifts with the same reduction
[act identically on $J$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseRepresentative.lean).
Thus [multiplication is exact on that image](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseProduct.lean),
even though lifting entries may change products. Since
[$J$ commutes with each deep unit](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCoarseCentral.lean),
the [tested orbit law](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotOrbit.lean) is

$$
A(g_i)(W F_w)=W F_{i^{-1}w}.
$$

Neither the slot calculation nor the orbit law needs to divide
by the size of the kernel.

### Computing the two maps from starting vectors

Use one starting vector for each copy $b$ and each pair $u,v$
of complementary indices. Store it at the column of $Z$ with
marked rank zero. The [orbit matrix](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnOrbitMatrix.lean)
has columns

$$
H_{b,u,v,w}=W F_w Z_{b,u,v,0}.
$$

The [column decomposition](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotCoverage.lean)
covers every column, so the tested orbit law gives
[$A(g_i)H=H M_i^\top$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnOrbitLinks.lean)
for every choice of starting vectors.

Write $P=HB$ and $Y=X^\top$. The two remaining equations are
$HD=W$ and $DP=Y$. A
[general rectangular matrix lemma](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalJointSolution.lean)
characterizes their simultaneous solvability by three tests.

* Every column of $W$ belongs to the image of $H$.
* Every row of $Y$ belongs to the row space of $P$.
* $WP=HY$.

For inner inverses $G$ of $H$ and $S$ of $P$, take
$D=(I-GH)YS+GW$. Multiplying on the left by $H$ kills the first
term. Multiplying on the right by $P$ gives
$(I-GH)Y+GWP=Y$. The
[orbit criterion](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnOrbitCriterion.lean)
therefore gives the exact slot trace from the three tests with
no choice of $D$. The tests characterize this particular
factorization. Equality of traces alone need not imply them.

The application still needs starting vectors that pass the tests
for the arithmetic actions and the specified $X$, separately
for the two signs. In particular the image condition only covers
the tested sum $W$, which can have smaller rank than $J$.

### Working on the selected span

The test in [the residue generators](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueGenerators.lean)
comes from two operators $X_0,Y_0$ on a selected span. Write $B$
for its basis matrix and $L$ for the reader, so $LB=I$. For
$T=X_0^uY_0^{w+1}$ the ambient test is

$$
X=(BX_0L)^u (BY_0L)^{w+1}=BTL .
$$

The [power identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalExtensionProduct.lean)
includes $u=0$. Here $B$ denotes the basis, so write $P$ for
the complementary permutation at rank zero. Put $Q=LPB$ and
$M_i$ for the action at the marked slot alone. The span
gives $BQ=PB$. A [cyclic permutation of the trace](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRestrictedTraceProduct.lean)
now gives

$$
\operatorname{tr}(M_i P X)=\operatorname{tr}((L M_i B)QT).
$$

Consequently the [span theorem](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSpanSlotTrace.lean)
needs maps through the selected dimension satisfying

$$
UJ=SR,\qquad RS=(QT)^\top,\qquad
A(g_i)S=S(LM_iB)^\top .
$$

This tests the product $UJ$ directly. It allows $U$ to kill
directions in the image of $J$ outside the selected space.

### The regular action at the deep level

There is a second calculation for a specific choice of deep
representation. Let $b$ be the signature depth and $Q=q^b$.
Use the regular action on invertible matrix tuples at $Q$, with
singular codes acting by zero. Let $E$ copy a function of the
reduction modulo $q$ to the fine ranks. Let $C$ sample at the
chosen lifts of the coarse ranks.

* [Sampling undoes copying](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTupleCopy.lean),
  so $CE=I$. Each fine translation acts on copies by its reduction.
* [Displacements to representatives](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrincipalClasses.lean)
  reduce to the identity. Therefore $EC$ [recovers every fixed column](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrincipalRetraction.lean).
  In the other direction, [every copied column is fixed](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrincipalCopy.lean).
* For the normalized kernel sum $J$ these facts give
  [$JE=E$, $J=E(CJ)$ and $(CJ)E=I$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrincipalAverage.lean).
  The reader $CJ$ includes the average. Sampling alone need not
  yield that projection.

For any $U$ commuting with the translations let $D=CUE$. The
[coarse integral at a unit](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueCoarseTrace.lean)
is the trace of its coarse action against $D$. At the inverse
word for rank $i$ the result is
[$\operatorname{tr}(\rho(i)D^\top)$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueDualTrace.lean)
with $\rho$ the forward coarse action. In particular, for a
tuple table $U$, [the column comparison is equivalent to the exact slot trace](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueColumnMatch.lean).
Compare this one column against the specified entries of the
shifted column of $X$ at all marked indices.

### An explicit test for the generator powers

Fix the other coordinates and write $\chi(i)=\operatorname{tr}(L_i X)$.
When $X$ commutes with the regular action, the
[marked trace is central](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotCharacter.lean).
Indeed the other coordinates commute with multiplication in this
slot, and rotating the marked factor gives $\chi(ig)=\chi(gi)$.

Let $B$ be the table of translates of $\chi$ on the $D$ coarse
ranks. Every diagonal entry of $\rho(i)B$ is $\chi(i)$.
Consequently the [normalized test](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotTest.lean)
$V=(B/D)^\top$ commutes with the coarse action and satisfies

$$
\operatorname{tr}(\rho(i)V^\top)=\chi(i).
$$

Using the maps from the preceding section, take
[$U=EV(CJ)$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrincipalExtension.lean).
This commutes with the deep action and $CUE=V$. In fact,
[any commuting $U$ with that reading](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotReading.lean)
gives the exact unfiltered comparison. Thus there is freedom
to change the action on the complement of the copied columns.

For the [generator products](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnGeneratorTrace.lean)
the two commutation hypotheses on the selected span imply the
required commutation of $X$, even when the first exponent is zero.
Apply the construction to each sign and subtract. This removes
the unfiltered error for these weights. The proof uses no information
about which residues are retained. It leaves open the level extensions
for the cell identities and the two bounds on discarded contributions.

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
