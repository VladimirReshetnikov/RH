# A finite search for balanced generators

**Status.** This is a proof plan for the [ordinary RH milestone](GRH-CLAIMS.md#the-rh-milestone).
Lean verifies the bounded search for a minimizing column at each
positive time, the norm and step bounds for its output, and the
multiplier bound between two balanced generators.
Constructing a balanced representative in each orbit remains open in iPRA.

The [coset estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNormCosetCounts.lean)
and [dilation estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNormDilationCounts.lean)
count columns in a finite box. When counting principal ideals, all unit
multiples of a generator must contribute just once. A norm cutoff alone
can leave infinitely many such columns. We want a constant $C$ depending
only on the order and its basis such that every nonzero integral
$\alpha$ has an associate satisfying

$$
\|\alpha u\|_\infty^d \le C^d h(\alpha), \qquad u\text{ a unit}.
$$

The uniform bound on transitions between such associates allows a
bounded lexicographic comparison. Both bounds must work inside
arithmetic, even for nonstandard dimensions and search lengths.

## Notation and checked ingredients

Work in a commutative order of degree $d\ge 1$ in a field. Use a fixed
integral basis. Write $\|x\|$ for the largest absolute coefficient,
$X$ for multiplication by $x$, and $h(x)=|\det X|$. Put
$X^\#=h(x)X^{-1}$ for $x\ne 0$. This is an integral matrix, with
the sign chosen so $XX^\#=h(x)I$. Take $E\ge 1$ bounding the height of
the identity $e$ and $D\ge 1$ bounding the structure constants. Set
$K=d^2D$ and $H=K^d$. We have

$$
\|xz\|\le K\|x\|\|z\|,\qquad h(x)\le H\|x\|^d .
$$

The first inequality follows by counting the terms in each coefficient.
The [basis bounds](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBasisBox.lean)
give entrywise estimates. [Height bounds](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBasisHeight.lean)
express both inequalities in terms of the maximum. The following
three results are available in the iPRA derivation library.

* [A short multiple](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalShortMultiple.lean)
  of a nonsingular integral matrix $L$ is a nonzero integral column
  $Lz$ with $\|Lz\|^d\le|\det L|$. Use `solution` with $u=1$ and $t=|\det L|$.
* [The absolute determinant of the signed adjugate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCosetWidth.lean)
  is $h(x)^{d-1}$.
* [Simultaneous approximation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalColumnApproximation.lean)
  gives, for any integral column $V$ and positive $J,Q$, integral $W,Z$ and
  $1\le \ell\le Q^d$ with $W=\ell V+JQZ$ and $\|W\|\le J$.
  Round each $iV$ modulo $J$ for $0\le i\le Q^d$ and match two correction
  columns modulo $Q$. Subtracting the rounded columns gives $W$.

The [height term](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnHeight.lean) uses the
[finite maximum](Lean/IPRADerivations/Core/BoundedSums.lean).
Lean verifies that its value on integral columns is the
[least entry bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnHeightBounds.lean), that it
[respects equality and detects zero](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnHeightLaws.lean),
[scales exactly](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnHeightScale.lean) and
[obeys the triangle inequality](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnHeightTriangle.lean).

## A path of minimizers

Fix $\alpha\ne 0$. Put $G$ equal to multiplication by $\alpha$,
$n=h(\alpha)$ and $r=\lfloor n^{1/d}\rfloor$. The short multiple of
$G$ gives $\gamma$ with $0<\|G\gamma\|\le r$. Choose
$M\ge\max(1,\|\gamma\|,\|\alpha\|)$, which can depend on $\alpha$.
For $1\le t\le M^2$ choose a nonzero integral $x_t$ minimizing

$$
s_t(x)=\max(M\|x\|,t\|Gx\|).
$$

The [score](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathScore.lean)
dominates height. Use $R=s_t(e)$ as the search radius. Every column
outside the box scores above $R$. Inside the box, add $R+1$ to the
score of zero. The nonzero seed $e$ beats this penalty.

The search [encodes](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCenteredColumn.lean)
each column of height at most $R$ as $d$ digits in base $2R+1$.
[Decoding](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCenteredRecovery.lean)
recovers the normalized column. The [minimum theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalColumnArgmin.lean)
applies to any score program invariant under normalization and
dominating height. The term [pick](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathOptimum.lean)
instantiates it for $s_t$. Set $x_0=e$ separately.

At $t=M^2$, comparison with $\gamma$ gives $\|Gx_t\|\le r$. At each
$t\ge 2$, the inequality $t\le 2(t-1)$ and minimality at $t-1$ give
$s_t(x_{t-1})\le 2s_t(x_t)$. At $t=1$ we have $s_1(e)\le ME$ and
$s_1(x_1)\ge M$. Thus every step has ratio at most $B=2E$.
The [comparison lemmas](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathComparison.lean)
include the first step. The [estimates for the chosen columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathEstimates.lean)
give the final image bound assuming such a $\gamma$, the bound on
$h(x_t)$ below, and the numerator bound between positive times.

Fix a positive $t$ and abbreviate $x=x_t$, $h=h(x)$. The score obeys
the triangle inequality, scales exactly under natural multiplication,
and satisfies the [product bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathProduct.lean)
$s_t(xv)\le K s_t(x)\|v\|$ by associativity. Apply the
short multiple result to $X^\#$ to get a nonzero $v=X^\#z$ with
$\|v\|^d\le h^{d-1}$. Then $z\ne 0$, $Xv=hz$, and

$$
h s_t(x)\le h s_t(z)=s_t(Xv)\le K s_t(x)\|v\|.
$$

Cancel the positive score, raise to the power $d$ and cancel $h^{d-1}$.
This gives $h\le H$ independently of $\alpha$ and $t$.
Lean checks the [short adjugate argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalAdjugateShort.lean)
and [determinant bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGaugeMinimum.lean)
for an arbitrary nonsingular integral $X$ and a score satisfying the
stated laws and estimates. The latter result takes the lower bound on
nonzero columns as a hypothesis.

## One estimate for two uses of approximation

Suppose an integral column $V$ satisfies $XV=a y$ with $1\le a\le A$.
Use a [score](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalColumnGauge.lean)
$s$ on integral columns with values in the natural numbers that respects
matrix equality, satisfies $s(U-V)\le s(U)+s(V)$ and scales exactly
under natural multiplication. Suppose $m,b,g$ are positive
integers such that

$$
s(XW)\le K\|W\|m,\qquad s(y)\le b m,\qquad
m\le g\,s(XZ)\ \text{for every nonzero integral } Z.
$$

Take $Q=1+(K+1)g$, $P=Q^d$ and $J=PAb$. Apply simultaneous approximation
to $V$. We obtain

$$
JQ\,s(XZ) \le s(XW)+\ell a\,s(y)
           \le (KJ+PAb)m=(K+1)Jm .
$$

If $Z\ne 0$, cancellation gives $Q\le(K+1)g$, a contradiction.
Thus $Z=0$ and $\|V\|\le\|\ell V\|=\|W\|\le J$.
The [approximation bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalApproximationLimit.lean)
works for any $Q>(K+1)g$.

For a step along the path, use $y=x_{t-1}$ and $V=X^\# y$. Here
$a=h(x)$, $A=H$, $s=s_t$, $m=s_t(x)$, $b=B$ and $g=1$.
The lower bound follows by minimality since $XZ\ne 0$ for $Z\ne 0$.
The [step bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGaugeStep.lean)
gives $\|X^\# y\|\le J_0=(K+2)^d H B$ whenever the score ratio is at most $B$.

## A bounded number of steps

Key each positive index $i$ by the pair consisting of $h(x_i)-1$
and the $d$ residues of $x_i$ modulo $h(x_i)$. Encode the second
component below $H^d$. There are at most $S=H\cdot H^d$ keys.
If the keys at $i,j$ agree, then
$x_i-x_j=h(x_j)z$ for an [integral column $z$](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalLatticeRectQuotient.lean).
Consequently $x_i=x_j v$ with $v=e+X_j^\#z$. Reversing the roles
gives an integral inverse by cancellation, so $v$ is a unit.

Start with $i=M^2$ and $u=e$, carrying $b_i=\alpha x_i u$. While
$i>0$ use the following transition.

1. Find the least positive $j\le i$ with the current key. Replace
   $(i,u)$ by $(j,vu)$ with $v$ as above. The carried column is unchanged.
2. Decrease $j$ to $j-1$ and retain the updated unit.
   The new column $b'$ satisfies
   $h(x_j)b'=b_i(X_j^\#x_{j-1})$ by associativity and commutativity.
   Hence $\|b'\|\le KJ_0\|b_i\|$.

No later positive index can have the key just used. Iterate exactly
$S$ times, fixing index zero once reached. If the final index were
positive, all $S+1$ visited indices would have distinct keys, contrary
to finite pigeonhole. Since $x_0=e$ and the initial column has height
at most $r$, this gives the desired associate with $C=(KJ_0)^S$.

## A bounded comparison of all candidates

Call $x$ balanced if $\|x\|^d\le C^d h(x)$. Suppose $x,y$ are
balanced generators of the same nonzero principal ideal.
Then $y=xV$ for an integral unit $V$ and $h(y)=h(x)$.
For $m=\max(\|x\|,\|y\|)$ and nonzero integral $Z$,

$$
m^d\le C^d h(x)\le C^d h(xZ)\le (CK\|xZ\|)^d.
$$

Apply the same approximation estimate with $s$ the coefficient
height, $a=A=b=1$ and $g=CK$. The checked
[multiplier bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedTransition.lean)
is $\|V\|\le (1+(K+1)CK)^d$. It only needs balance, equal norms,
$x\ne 0$, and an integral $V$ with $xV=y$ in the given order.
The comparison is symmetric in the two heights.

Unit membership is a finite test. A unit has absolute norm one by
multiplicativity, and $h(V)=1$ gives an integral inverse by applying
the signed adjugate of multiplication by $V$ to $e$.

Test a nonzero balanced $x$ against every integral unit in that box. Keep $x$ if it precedes or equals every balanced $xV$ in
lexicographic order on the signed coefficients. This selects exactly
one generator per orbit. Positive integer dilation preserves the
balance tests and the ordering, since the norm scales by the $d$th
power and every coefficient scales by the same positive integer.

## Lean work remaining

1. Supply the initial short multiple, choose $M$ and connect the seed
   at index zero to the positive-time search.
2. Compute the least occurrence of a key by bounded search.
   Iterate the index, unit and inverse as one tuple. Supply a default
   in-range key at zero for the pigeonhole theorem.
3. Enumerate the bounded units and formalize the lexicographic test.
   Bound changes on each line via the [absolute comparison](Lean/IPRADerivations/Analysis/FiniteOperations/FiniteDifferences/AbsoluteComparisonVariation.lean),
   the [signed comparisons](Lean/IPRADerivations/Analysis/FiniteOperations/FiniteDifferences/SignedComparisonVariation.lean)
   and [bounded conjunction](Lean/IPRADerivations/Analysis/FiniteOperations/FiniteDifferences/ConjunctionVariation.lean).
   In particular the power of each affine coefficient needs a signed
   difference table with degree bound $d$.
4. Prove the box support and the identities relating the selected sums
   to the ordinary ideal counts. The norm estimates alone do not
   establish these identities or the prime estimates needed for RH.
