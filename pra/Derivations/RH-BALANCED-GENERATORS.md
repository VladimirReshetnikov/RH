# A finite search for balanced generators

The iPRA derivation
[balanced_generator](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedGenerator.lean)
constructs a balanced associate of every nonzero integral column in a
field with an integral basis. It supplies both a unit and its inverse.
The [coverage theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedCoverage.lean)
then places every other balanced associate within a fixed finite list
of unit actions.
The [selection theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectedGenerator.lean)
constructs a distinguished generator in each such orbit, and
[uniqueness](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectionUnique.lean)
holds up to entrywise equality. The
[variation theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectionVariation.lean)
bounds changes of the selection bit along every integral affine line.
The [principal ideal count](#principal-ideals-and-the-zero-coset) uses
these representatives. A [bounded class list](#one-address-per-ideal-class)
indexes the lattices for the full count. Their [consecutive indices](#consecutive-indices-for-the-multiplication-table)
carry a multiplication rule for each kernel pair. Constructing the pairs
for primes remains part of the [ordinary RH milestone](GRH-CLAIMS.md#the-rh-milestone).

The [coset estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNormCosetCounts.lean)
and [dilation estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalNormDilationCounts.lean)
count columns in a finite box. When counting principal ideals, all unit
multiples of a generator must contribute just once. A norm cutoff alone
can leave infinitely many such columns. The theorem gives a constant $C$ depending
only on the order and its basis such that every nonzero integral
$\alpha$ has an associate satisfying

$$
\|\alpha u\|_\infty^d \le C^d h(\alpha), \qquad u\text{ a unit}.
$$

The uniform bound on transitions between such associates allows a
bounded lexicographic comparison. Both bounds are proved inside
arithmetic for variable dimensions and search lengths. The hypotheses
are the field and basis laws, an integral identity, positive dimension,
the structure bound, and an integral nonzero input.

## Notation and checked ingredients

Work in a commutative order of degree $d\ge 1$ in a field. Use a fixed
integral basis. Write $\|x\|$ for the largest absolute coefficient,
$X$ for multiplication by $x$, and $h(x)=|\det X|$. Put
$X^\#=h(x)X^{-1}$ for $x\ne 0$. This is an integral matrix, with
the sign chosen so $XX^\#=h(x)I$. Write $E=\|e\|\ge 1$ for the height
of the identity $e$ and let $D$ bound the structure constants. Set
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
and $n=h(\alpha)$. A [short multiple](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathShort.lean)
gives $\gamma$ with $r=\|G\gamma\|>0$ and $r^d\le n$. The
[path parameters](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathSeed.lean)
use $M=\max(1,\|\gamma\|,\|Ge\|)$, which can depend on $\alpha$.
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
instantiates it for $s_t$. The [path](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathColumn.lean)
sets $x_0=e$ separately.

At $t=M^2$, comparison with $\gamma$ gives $\|Gx_t\|\le r$. At each
$t\ge 2$, the inequality $t\le 2(t-1)$ and minimality at $t-1$ give
$s_t(x_{t-1})\le 2s_t(x_t)$. At $t=1$ we have $s_1(e)\le ME$ and
$s_1(x_1)\ge M$. Thus every step has ratio at most $B=2E$.
The [comparison lemmas](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathComparison.lean)
include the first step. The [estimates for the chosen columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathEstimates.lean)
give the final image bound, the bound on $h(x_t)$ below, and the
numerator bound between positive times. The [uniform estimates](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathBound.lean)
cover all steps and give $\|Gx_{M^2}\|^d\le n$.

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
The [inverse construction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKeyUnit.lean)
works whenever the common norm is positive.

Start with $i=M^2$ and $u=e$, carrying $b_i=\alpha x_i u$. While
$i>0$ use the following transition.

1. Find the least positive $j\le i$ with the current key. Replace
   $(i,u)$ by $(j,vu)$ with $v$ as above. The carried column is unchanged.
2. Decrease $j$ to $j-1$ and retain the updated unit.
   The new column $b'$ satisfies
   $h(x_j)b'=b_i(X_j^\#x_{j-1})$ by associativity and commutativity.
   Hence $\|b'\|\le KJ_0\|b_i\|$.

The [jump](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathJump.lean)
computes the multiplier and its inverse. The [index update](Lean/IPRADerivations/Foundations/KeyDescent.lean)
excludes the current key from all later positive indices. Iterate
exactly $S$ times, fixing index zero once reached. If the final index
were positive, all $S+1$ visited indices would have distinct keys,
contrary to [finite pigeonhole](Lean/IPRADerivations/Foundations/KeyDescentTermination.lean).
This proves [termination for the path](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathKey.lean).

The [one-step estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathGrowth.lean)
uses $1+KJ_0$ to cover the stationary steps as well. The
[induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPathInduction.lean)
preserves the pair of inverses and bounds the height after $t$ jumps
by $(1+KJ_0)^t$ times the initial height. At the end $x_0=e$, so the
carried column is $\alpha u$. Since the initial height is at most $r$,
and [the norm is preserved](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitNorm.lean), we obtain

$$
C=(1+KJ_0)^S,\qquad
\|\alpha u\|^d\le C^d r^d\le C^d h(\alpha)=C^d h(\alpha u).
$$

The term `witnesses` returns the pair of integral inverse columns.
`balanceBound` uses only $d,D,e$.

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

The [unit test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitTest.lean)
uses $h(V)=1$. Necessity follows by multiplicativity. For sufficiency,
apply the signed adjugate of multiplication by $V$ to $e$ to get
an integral inverse.

Put $U=(1+(K+1)CK)^d$. The [unit list](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitWord.lean)
decodes each of the $(2U+1)^d$ words in the box and tests its norm.
Replace any rejected column by $e$. Every list entry is a unit,
and duplicates are harmless for comparisons. Given balanced $x,y$
and an integral unit $V$ with $xV=y$, the [coverage proof](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedCoverage.lean)
supplies a specific index whose entry takes $x$ to $y$. The length
of the list depends only on the order and basis.

## Selecting one column per orbit

The [test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectionTest.lean)
requires balance and $x\le_{\mathrm{lex}}xV$ for each listed unit $V$
for which $xV$ is balanced. The order reads signed coefficients in
basis order. Coverage extends the comparison to every balanced associate
of a nonzero input. If two associates pass, comparing in both directions
gives equality of their coefficients. Different words can still name
the same column.

For existence, start with a balanced seed $b$. For every unit in the list,
[take the candidate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedCandidate.lean)
$bV$ when it is balanced and $b$ otherwise. The list is nonempty. Its
[lexicographic minimum](Lean/IPRADerivations/Foundations/SignedLexMinimum.lean)
$y=bU$ precedes or ties every balanced associate of $b$. In particular,
if $yV$ is balanced, it is a balanced associate of $b$ via the product
$UV$. Coverage supplies an index giving that column even if the index
used for $V$ changes. Hence
[$y$ passes its own test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalChosenAssociate.lean).
Composing $U$ with the unit used to balance the original input gives
the witness in `selected_generator`. The witness preserves absolute norm.

For a positive integer $q$, multiplication by $q$ scales both sides of
the balance inequality by $q^d$ and preserves signed lexicographic order.
The list of units stays fixed, so
[selection is invariant under dilation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectionDilation.lean).
The test is defined at zero. The orbit count below includes a separate
nonzero condition.

## Variation along an integral line

Write $s_i$ for the [selection bit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectedBit.lean)
at $P+iQ$, and $T=(2U+1)^d$ for the number of trials. The theorem
[selection_variation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectionVariation.lean)
is an iPRA derivation of

$$
  \sum_{i<N}|s_{i+1}-s_i| \le 4d^2 + (4d^2+2d)T .
$$

This bound is uniform in $P,Q,N$. It needs a positive dimension,
integral multiplication data and integral columns $e,P,Q$. The field
hypotheses used to prove that the test selects one generator per orbit
are unnecessary for the variation bound.

To see the role of [finite Fubini](Lean/IPRADerivations/Core/Fubini.lean),
put a one in row $i$, column $j$ if test $j$ changes from position $i$
to $i+1$, and a zero otherwise. Each change in the combined decision
requires at least one change in its row. The
[sum over tests](Lean/IPRADerivations/Analysis/FiniteOperations/FiniteDifferences/FamilyVariation.lean)
counts the same entries by columns, where the individual bounds apply.

* For [balance](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalanceVariation.lean),
  each of $d$ coordinate tests compares the magnitudes of two signed
  expressions of degree at most $d$. Their difference tables keep
  the signs until the final comparison. Each test changes at most
  $4d$ times, giving $4d^2$.
* For [lexicographic comparison](Lean/IPRADerivations/Analysis/FiniteOperations/FiniteDifferences/SignedLexVariation.lean),
  both weak comparisons at each coordinate determine all prefix ties.
  Each comparison between affine coordinates changes at most once.
  Reusing ties costs no extra changes, giving $2d$.
* [Multiplication by a fixed column](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntegralLineAction.lean)
  takes a line to a line. Each trial therefore costs at most
  $4d^2+2d$ changes. Combine the $T$ trials with the balance test
  of the original input to get the displayed bound.

## Counting nonzero orbits

The [orbit test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitCutoff.lean)
accepts a selected column $x$ exactly when $0<h(x)\le t$. The extra
[norm comparisons](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSelectedCutoff.lean)
add at most $4d$ changes per line. Write $V=4d^2+(4d^2+2d)T+4d$.

Let $S(t)$ be the [count](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitRadius.lean)
of accepted words in the centered box of radius $C(t+1)$. With the
field hypotheses and the balance constant above, the
[index theorems](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitIndex.lean)
give one word for each nonzero unit orbit below the cutoff, including
equality at $t$. The direction from a generator to a word supplies a
unit and its inverse. The reverse direction proves uniqueness of the
index for all associates.

For any $t\le R^d$ one can [evaluate the same count](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitCount.lean)
in a box of radius $H\ge CR$. The reindexing is internal to arithmetic.
The [bijection theorem](Lean/IPRADerivations/Foundations/GeneratedModels/SupportBijection.lean)
applies [finite double counting](Lean/IPRADerivations/Combinatorics/FiniteBijection.lean)
to the graph of the forward map on accepted words. Counting by rows
gives the source count and counting by columns gives the target count.
No map properties are needed on rejected words.

The [scaling theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitScaling.lean)
is a closed iPRA derivation. For $q\ge1$ and $t\le R^d$ it gives

$$
  |S(q^d t)-q^d S(t)| \le q^d d (2CR+1)^{d-1} V .
$$

Indeed the [grid estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitDilationCounts.lean)
uses a box of side $q(2CR+1)$ translated by the column with entries
$-qCR$. In each coordinate the last $q-1$ positions lie outside
the centered box of radius $qCR$. The
[widening theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalWidenedCount.lean)
shows that they add no accepted words. The scaling estimate itself
needs only the algebra and integrality hypotheses and $d\ge1$.

## Principal ideals and the zero coset

For a nonzero $x$, the image of its regular matrix $L(x)$ on integral
columns is the principal ideal $(x)$. The
[membership test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalMembership.lean)
compares the coset codes of $y$ and zero and produces an integral
quotient if they agree. Testing $y\in(x)$ and $x\in(y)$ suffices for
[equality of the two membership predicates](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalInclusion.lean)
on every integral column. Mutual membership gives divisibility of
norms in both directions. The quotient then has norm one and the
[unit construction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalEquality.lean)
recovers its inverse. Thus the [accepted words](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalIndex.lean)
count nonzero principal ideals once each.

Now let $A$ be a full integral lattice basis of index
$c=|\det A|\le B$. For a coset $Y$ modulo $A$ let $S_{A,Y}(v)$ be
the [restricted count](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitCosetScale.lean)
at cutoff $cv$ with $H=C(r+1)$, where $r=\lfloor v^{1/d}\rfloor$.
The grid has side $c(2H+1)$ and is translated by $-cH$ in each coordinate.
For $v\ge1$, put $K=d(4C+1)^{d-1} V$. The closed iPRA theorem
[rescaled_discrepancy_closed](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitSublattice.lean)
gives

$$
  |S_{A,Y}(v)-S(v)|\le (1+2^{d-1}+B^{d-1})K r^{d-1}.
$$

The [partition](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitPartition.lean)
retains a program for each coset count. Together with
[monotonicity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitIncreasing.lean)
and the [dilation bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitSurface.lean)
this lets us use the existing comparison at arbitrary indices,
including those that are not perfect $d$-th powers.

For the zero coset, suppose $L(x)=AR$ with $R$ integral. This is
the certificate that all integral multiples of $x$ lie in the lattice.
It makes the [relative size](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRelativeSize.lean)
$h(x)/c=|\det R|$ an exact integer. The
[rows in the restricted sum](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRescaledRows.lean)
satisfy the following properties.

* `row_spec` recovers an integral, nonzero, selected lattice member
  of norm at most $cv$ from each accepted row.
* `row_size` uses the factorization for that member to bound its
  relative size between $1$ and $v$.
* `row_index` sends a nonzero generator with the factorization and
  relative size at most $v$ to a row for the same principal ideal,
  preserving its relative size.
* `row_unique` rules out two distinct accepted rows for one principal
  ideal. It needs no factorization.

## One address per ideal class

The [order and ideal hypotheses](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealData.lean)
specify a full integral lattice $A$ of positive index that is stable
under multiplication by each basis element. For every $x\in A$,
the columns of its multiplication matrix $X$ are therefore in $A$.
The theorem `fullIdeal_factor` computes an integral matrix $R$ with
$X=AR$. In particular, the [row theorems](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealRows.lean)
now give the exact relative size $|\det R|$ and an index for every
eligible member without requiring a separate factorization as input.

Here two ideals are in the same class if one is a nonzero field
multiple of the other. The construction works with full ideals of
an order. It does not assume that every such ideal is invertible.

1. **Cover the classes.** Let $D$ bound the structure constants and
   put $M=(d^2D)^d$. A [short member](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassReduction.lean)
   gives $X=AR$ with $1\le b=|\det R|\le M$. Then
   $X R^\#=bA$, so the lattice of $R^\#$ belongs to the same class
   and has index $b^{d-1}$. Its description as the solutions of
   $Rz\equiv0\pmod b$ only needs $b$ and the residues of $R$.
   The [address filter](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealList.lean)
   examines $M(M^d)^d$ slots and retains full ideals of index at
   most $M^{d-1}$.
2. **Decide equality of classes.** For full ideals $A,B$ let
   $c=|\det B|$. If $\gamma B=A$, then $c\gamma$ is integral
   because $c$ times the identity belongs to $B$. For an integral
   multiplier $x$, the [two tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalHomothetyTest.lean)
   $XB\subseteq cA$ and $h(x)=c^{d-1}|\det A|$ imply $XB=cA$ by
   equality of indices. Replacing $x$ by a unit multiple preserves
   $XB$. Hence the [bounded search](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalHomothetySearch.lean)
   can use the box of radius $C(c^{d-1}|\det A|+1)$.
3. **Remove duplicates.** Choose the least passing address in the
   class of the input. The theorem [classIndex_iff](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealClassIndex.lean)
   identifies equality of these indices with the homothety test.
   Keep an address if it passes the filter and computing the class
   index of its decoded lattice returns that very address. The
   [class list](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealClassList.lean)
   has coverage, uniqueness and the stated bounds by `class_list`,
   `class_unique` and `class_entry`.

## Rows under an inclusion of ideals

Take full ideals $A\subseteq L$ and a representative $B$ homothetic
to $A$. Put $q=[L:A]$, write $s_B(y)=h(y)/|\det B|$ and fix a
cutoff $v$. The [row inverse laws](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSubidealRowInverse.lean)
give a bijection between two finite sets.

* On the source side take the occupied rows of $B$ with $q s_B(y)\le v$.
* On the target side take the occupied rows of $L$ at cutoff $v$
  whose selected generator lies in $A$.

To see the multiplier in the size formula, write $XB=bA$ as an
equality of lattices, with $b>0$. Given $y\in B$, the
[coordinate map](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealClassTransfer.lean)
constructs $z\in A$ satisfying $xy=bz$. The two determinant identities

$$
 h(x)|\det B|=b^d|\det A|,\qquad h(x)h(y)=b^d h(z)
$$

give [equal relative sizes](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalHomothetySize.lean)
$s_A(z)=s_B(y)$. In the larger lattice the
[index formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSubidealSize.lean)
gives $s_L(z)=q s_B(y)$.

The [forward map](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSubidealRowImage.lean)
locates the row for the principal ideal of $z$. Its selected generator
still belongs to $A$. The [reverse map](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSubidealRowPreimage.lean)
uses the opposite change of generators. A common multiplication
preserves and reflects [divisibility](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalHomothetyPrincipal.lean)
because the same integral quotient works in both lattices.
Consequently each round trip preserves the principal ideal.
Uniqueness of the occupied row gives equality of the numerical
indices, even if the computation changed the generator.

## Multiplication kernels on the class list

For an integral multiplier $T$ and $m\ge 1$, use the full subideal

$$
 K_{T,m}(A)=\{x\in A : Tx\in mA\}.
$$

The [membership test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealKernelTest.lean)
computes the quotient $Tx/m$ as an integral member of $A$ when
the test succeeds. Two features let us use this operation on rows.

* **Preserving earlier tests.** Suppose $U+V=e$, $TU=mR$ and
  $SV=nW$ with integral witnesses and identity $e$. For
  $x\in K_{T,m}(A)$ with $Sx=ny$ in $A$, split $y=Uy+Vy$.
  The first term lies in the kernel by $TU=mR$, and the second
  equals $Wx$ by cancellation. Thus the $S$ test has the same
  answer inside the kernel as in $A$, even when $m=n$.
  [push_earlier](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSubidealEarlier.lean)
  carries the result through both changes of generator in the row map.
* **Inverting the class action.** Suppose $ST=mR$ and
  $mH+TI+SJ+RL=e$ with integral witnesses. The
  [paired kernel calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPairedKernelTest.lean)
  gives $K_{T,m}(K_{S,m}(A))=mA$ in either order. Dilation by
  $m$ preserves the class. The [class and index](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelDegree.lean)
  of a kernel are independent of the representative chosen for
  $A$. Thus [kernel_undo](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelPermutation.lean)
  recovers the initial address even though the search can change
  the intermediate lattice. Starting at [either endpoint](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelSource.lean)
  gives the homothety certificate needed by the row map.

## Why the kernel index is constant

With the same pairing hypotheses $ST=mR$ and $mH+TI+SJ+RL=e$,
put $q_A=[A:K_{T,m}(A)]$. The iPRA theorem
[kernel_degree_uniform](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUniformKernelDegree.lean)
proves $q_A=q_B$ for **any** two full ideals. Here is the calculation
behind the stronger formula $q_A=\gcd(m^d,h(X))$, where $h$ is the
absolute determinant of multiplication and $X$ is independent of $A$.

First let $r$ be the index of the $S$ kernel inside $K_{T,m}(A)$.
The [two successive indices](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPairedKernelDegree.lean)
satisfy $q_A r=m^d$ since the double restriction gives $mA$.
For any integral solutions of $TX=mU'$ and $SY=mV'$ we have
[$q_A\mid h(X)$ and $r\mid h(Y)$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelNormDivisor.lean).
We will arrange $XY=mG$ with $G\equiv e\bmod m$. Then

$$
 h(X)h(Y)=m^d h(G),\qquad \gcd(m^d,h(G))=1.
$$

Thus $h(X)/q_A$ divides $h(G)$ and is coprime to $m^d$.
The [paired divisor lemma](Lean/IPRADerivations/DiophantineNumberTheory/Divisibility/PairedDivisors.lean)
gives the desired gcd. This argument uses $r$ on the intermediate
ideal and proves constancy before [changing that ideal](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalComplementaryDegrees.lean).

### Constructing the two multipliers

Put $U=mH+TI$. Search the powers $U^i$ modulo $m$ until the same
column key occurs at $i<j\le m^d$. The
[exponent](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdempotentExponent.lean)
$k=(j-i)(i+1)$ is a positive multiple of the gap with $k>i$,
so $U^k$ and $U^{2k}$ have the same key. The
[power and geometric sum](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdempotentSplit.lean)
give integral columns $P,Q,F$ with

$$
 Z=U^k=UP,\qquad W=e-Z=(e-U)Q,\qquad ZW=mF.
$$

Since $SU=m(SH+RI)$ and $S(mJ+TL)=m(e-U)$, we get
$SZ=mC$ and $SB=mW$ for $C=(SH+RI)P$ and $B=(mJ+TL)Q$.
Take

$$
 X=mZ+SW,\qquad Y=Z^2+BW,\qquad V=CZ+W^2.
$$

Then $TX=m(TZ+RW)$, $SY=mV$ and $XY=m(ZY+WV)$.
The [polynomial identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdempotentPatch.lean)

$$
 ZY+WV=e+ZW(B+C-3e)
$$

supplies $G\equiv e\bmod m$. The
[construction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelNormConstruction.lean)
works for composite moduli as well. The tactic
[ipra_alg_expr](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalAlgebraExpressions.lean)
checks the polynomial step in the ring of columns modulo derivable
equality, returning an iPRA proof of matrix equality.

## Consecutive indices for the multiplication table

Fix the order and let $J$ be the number of candidate class addresses,
$B$ the common bound on the indices of the selected lattices, and $C$
the balance constant. At cutoff $v$ the
[common word limit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassRow.lean)
is

$$
 W_v=\big((2C(1+\lfloor\sqrt[d]{v}\rfloor)+1)B\big)^d.
$$

To enumerate in order of size, place the word $k$ of class $i$ and
size $s$ at $(s-1)JW_v+iW_v+k$.
The [filter](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassRowFilter.lean)
checks that the class is active, the word is occupied and its computed
size equals $s$. [Rank and select](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassRowIndex.lean)
give consecutive indices starting at zero. They identify a row even
when several rows have the same size. For an occupied index $r$,
[the prefix law](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassRowOrder.lean)
says that $s(r)\le t$ exactly when $r<N_v(t)$, where $N_v(t)$ counts
the retained positions in the first $t$ size blocks.

For $t\le v$, the [change of grid](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIndexResize.lean)
locates the same principal ideal at cutoff $t$. The word and rank may
change. Both are recovered on returning to cutoff $v$. Thus
[the two counts agree](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrefixCount.lean),
$N_v(t)=N_t(t)$, including when $t=0$.

At cutoff $t$ the size is determined by $i,k$, so we can
[erase it](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFlatComparison.lean)
and count in a rectangle of $JW_t$ positions. This gives two useful
conclusions.

* [Splitting the rectangle](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrefixBlocks.lean)
  by class gives $N_v(t)$ as a finite sum. At an active address its
  summand is exactly the zero-coset lattice count at relative cutoff
  $t$. The [unused tail](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFlatLattice.lean)
  and every inactive address contribute zero.
* For positive $t$ the [word bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalWordLimitBound.lean)
  gives $W_t\le ((4C+1)B)^d t$. With $F=J((4C+1)B)^d$ the
  [table bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTableBound.lean)
  is $N_v(t)\le Ft$. Applying it at $t=s(r)$ gives the strict
  inequality $r<Fs(r)$ required by the sieve.

Given a kernel pair of degree $q$,
[multiplication](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIndexedProduct.lean)
takes each occupied index with $q s(r)\le v$ to one of size $q s(r)$.
[Division](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIndexedDivision.lean)
inverts this map on exactly the rows passing the kernel test.
[Earlier tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIndexedEarlier.lean)
are preserved when the corresponding separation witnesses are supplied.

### Reserving the sieve interval

Choose any $P\ge F$ and reserve $[0,Pv)$. The
[size program](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTableSizes.lean)
returns $v$ on unused inputs. It remains sorted and satisfies
$1\le s(r)$ and $r<Ps(r)$ on the entire interval. The
[product program](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTableProduct.lean)
returns the endpoint $Pv$ for unused inputs and for products above
the cutoff. A product of size exactly $v$ is retained.

[Cancellation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTableProductImage.lean)
holds whenever the output is in range. The
[preimage and cutoff laws](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTableProductCut.lean)
supply a source for each occupied row passing the test and give
$v\le q s(r)$ in the overflow case. Thus the single overflow value
can be shared by many inputs without creating a repeated product
inside the sieve.

## From class arithmetic to the reciprocal sieve

For $v\ge1$ the [unit row](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitRow.lean)
has index zero. Transport the algebra unit from the identity lattice to
the representative of the principal class. Its size is one, so the
first row in size order also has size one. Conversely a member of
relative size one [generates the entire ideal](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitSpan.lean).
This forces its class to be principal and its word to be unique.
Thus [exactly one occupied row](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitPrefix.lean)
has size one. At $v=1$ the spare positions also have padded size one.

The theorem [ClassTable.Valid.productTable](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableSieve.lean)
assembles the reciprocal sieve in a model of the arithmetic. Besides a
positive cutoff and sufficient capacity, it uses the following data.

* Each [factor address](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTableFactors.lean)
  supplies two paired multipliers and a modulus. The degree at the
  reference ideal must agree with the prescribed factor size. Each
  pair of distinct addresses needs a separation witness.
* [Coverage](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableCoverage.lean)
  asks for an address $t$ with $T_t X\in m_t A$ for each nonzero
  member $X\in A$ of relative size between $2$ and $v$. The
  [image criterion](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableMultiples.lean)
  then gives the required product and preserves earlier tests.
* A [label action](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableLabelAction.lean)
  assigns permutations to the factors, compatible with their action
  on active classes. The principal class and the selected factors
  must fix all labels.

### Why coverage needs an additional hypothesis

The following example is a mathematical check on the hypotheses.
Take the order $\mathcal O=\mathbb Z[2i]$, its ideal $A=2\mathbb Z[i]$
and $X=2$. The indices of $X\mathcal O$ and $A$ in $\mathcal O$ are
four and two, so $X$ has relative size two. For any positive $m$,
$TX\in mA$ implies $T\in m\mathbb Z[i]$. Hence $TA\subseteq mA$.
Every such kernel is all of $A$ and has degree one. The general
order hypotheses alone therefore cannot give coverage by paired
kernels of degree at least two.

## Reducing coverage to prime kernels

The [prime-kernel sieve](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTablePrimeCover.lean)
replaces the test on all full ideals and members by a test in the
order $\mathcal O$. For each rational prime $p\le v$ put
$P(T)=\{Y\in\mathcal O:TY\in p\mathcal O\}$.
For every $T$ nonzero modulo $p$ with $P(T)$ prime, require a listed
multiplier at $p$ congruent to $TW$ for some $W\in\mathcal O$.
The retained multipliers must be nonzero at their moduli.
The pairing, separation and label hypotheses still apply.

The reduction has four steps.

1. Write $X$ for an eligible member of $A$, and $B$ for the
   coordinates of multiplication by $X$ in the basis of $A$.
   The relative size is $s=|\det B|$. Choose a prime $p\mid s$.
   A [modular null vector](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalModularNullVector.lean)
   gives $Z\notin p\mathcal O$ with $BZ=pY$. Indeed left multiplication
   by $B$ on square matrices modulo $p$ misses the identity. A collision
   gives two matrices whose difference has a suitable column.
   [Returning to the ambient basis](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCoordinateAnnihilator.lean)
   gives $ZX=pAY\in pA$.
2. Among the nonzero residues $ZU$ choose one, $R$, minimizing
   $[\mathcal O:P(R)]$. The [bounded minimizer](Lean/IPRADerivations/Foundations/AdmissibleMinimum.lean)
   assigns each rejected address a score strictly worse than that of
   the unit trial. [Decoding residue keys](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalResidueTrial.lean)
   ensures that the [minimum](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalResidueMinimum.lean)
   compares with every integral multiple.
3. The [kernel of $R$ is prime](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeKernelWitness.lean).
   It excludes the unit. If $a\notin P(R)$ then $Ra$ is nonzero
   modulo $p$. The inclusion $P(R)\subseteq P(Ra)$ and minimality
   force equality of the indices, hence equality of the kernels.
   Thus $ab\in P(R)$ implies $b\in P(R)$ in this case.
   A listed multiple of $R$ now [annihilates $X$ modulo $pA$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalAnnihilatorMultiple.lean).
4. The [degree of a factor meeting $X$ divides $s$](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableDegreeCut.lean).
   Any prefix retaining all degrees at most $v$ therefore suffices.
   For a nonzero multiplier the degree on the order is at least two,
   and pairing transfers it to the reference ideal. The
   [sieve program](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableBoundedSieve.lean)
   computes the degree minus two directly.

## Computing partners and removing redundant kernels

The [prime list theorem](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTablePrimeList.lean)
uses a [local maximality condition](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrderMaximalAt.lean)
at every prime $p\le v$. For every full ideal $A$ and integral $T$,
require $TA\subseteq pA$ to imply $T\in p\mathcal O$. This is an
explicit hypothesis on the order. It rules out the obstruction at
$\mathbb Z[2i]$ above.

Here is how the list supplies the certificates.

* **Partners.** Put $A=P(T)$ for a nonzero multiplier with prime
  kernel. Local maximality gives $TA\not\subseteq pA$. Search the
  basis columns of $A$ for the first $S$ such that $TS\notin pA$.
  The [quotient program](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelSeed.lean)
  gives $TS=pR$ with $R\notin A$. Take an idempotent power
  $Z=RP$ of $R$ modulo $p$, and put $W=e-Z$. By
  [induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeKernelPowers.lean)
  $Z$ stays outside $A$, so $ZW=pF$ forces $W\in A$. Write $TW=pG$.
  The [computed partner](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelPartner.lean)
  is $S'=ZS+W$ with quotient $R'=ZR+G$. Its
  [Bézout relation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPatchedBezout.lean)
  is
  $pF(Z+2e-S)-TFP+S'W+R'ZP=e$.
* **Coverage.** If an earlier kernel $P(V)$ contains $P(T)$ at the
  same prime, then $VS'=pB$. Suppose $pH+TI+S'J+R'L=e$. Using
  $R'V=TB$ gives $V=T(VI+BL)+p(VH+BJ)$. This
  [replacement identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelRepresentative.lean)
  lets the sieve use a listed kernel containing the target kernel.
* **Separation.** Keep an entry only if no earlier entry at that
  prime contains its kernel. For a distinguishing member, the same
  split gives complementary elements, one in each kernel. For
  different primes use scalar Bézout. These
  [two cases](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalDistinctPrimeKernels.lean)
  supply the separation witnesses for all retained pairs.

## Computing the prime list

The theorem [ClassTable.enumerated_sieve](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTablePrimeEnumeration.lean)
uses the full computed list. The caller supplies the order, a
reference ideal, a sufficient capacity bound, local maximality at
the relevant primes, a positive cutoff and the label action. No
list, coverage proof or choice of partners is required as input.

1. **Decide primality of a kernel.** Write $q(T)$ for the index of
   $P(T)$ in the order. For $T$ nonzero modulo $p$, check
   $q(T)\le q(TU)$ for each residue column $U$ with $TU$ nonzero
   modulo $p$. Since $P(T)\subseteq P(TU)$, success forces equality
   of the kernels. This gives cancellation by $U$ modulo $P(T)$.
   Conversely cancellation gives the reverse inclusion and hence
   equality of the indices. The [degree criterion](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelDegreeTest.lean)
   and the [decision theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalDecidePrimeKernel.lean)
   justify the finite test even for nonstandard bounds.
2. **Enumerate candidates.** For each prime $p\le v$ and multiplier
   $T$, the pair of $p$ and its residue key is at most
   $\operatorname{pair}(v,v^d)$. [Decoding](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeAddresses.lean)
   this address preserves the residue, hence the kernel. The
   [coverage proof](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeAddressCover.lean)
   uses that address as a witness for every prime kernel.
3. **Remove redundancy.** An active entry covers another when
   their moduli agree and the first kernel contains the second.
   The [column test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelColumnsTest.lean)
   decides containment. The [first cover](Lean/IPRADerivations/Foundations/GeneratedModels/FirstCoverEnumeration.lean)
   of a target survives because any earlier cover of that entry
   would also cover the target. This argument only uses transitivity
   and the fact that covering entries cover themselves.
   The [retained list](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRetainedKernels.lean)
   has no earlier entry covering a later one.

## Multiplicity of the degrees

The bound holds on every prefix of the prime list. For a fixed
prime $p$, [iterate the kernels](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelIteration.lean)
starting at the order and skipping all entries at other primes.
Write $A$ for the current ideal. Two facts ensure that the final
ideal still contains $pe$.

* Every multiplier belongs to $A$ when its turn arrives. Indeed,
  suppose $T,S\in A$ are separated at $p$ by $U+V=e$, $TU=pR$,
  $SV=pW$. Then $TS=p(RS+WT)$ and $RS+WT\in A$. Hence $S$
  [survives the step at $T$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSeparatedMultiplier.lean).
  [Strong induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelIterationMultiplier.lean)
  applies this to all earlier multipliers.
* Since $T\in A$, the equation $T(pe)=pT$ preserves membership of
  the [scaled unit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelIterationBound.lean).

The index multiplies at each matching step by the degree computed
on the reference ideal. The resulting [product of the degrees](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeDegreeProduct.lean)
therefore divides the norm $p^d$. Each degree is a nontrivial
divisor of $p^d$, hence at least $p$. If $k$ entries lie above $p$,
then $p^k\le p^d$ and [the count is at most $d$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelMultiplicity.lean).

The [least prime factor](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Mangoldt/PrimePowerIndicator.lean)
of any such degree is $p$. All entries of one degree therefore lie
above a single prime. This gives the same [multiplicity bound for
the degrees](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableDegreeMultiplicity.lean),
including the sieve representation with two subtracted.

## Two ordered prefixes and the Euler estimates

Write $p$ for the modulus and $q$ for the index of the kernel.
An entry has residue degree one when $q=p$. Given a requested
bound $B$ and a sieve cutoff $v$, the
[ordered list](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrderedPrimeList.lean)
has two computed prefix lengths $N\le J$. The first prefix consists
exactly of the entries with $q=p\le B$ and $q\le v$. The second
consists exactly of those with $q\le v$. These tests hold after
removing redundant addresses. The
[ordered sieve](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableOrderedSieve.lean)
uses the longer prefix for coverage.

Let $P$ denote the product of $p/(p-1)$ over selected entries
of the first prefix, counted with multiplicity. Lean states
the inequalities with the common positive denominator cleared.
Both results below use a full reference ideal and local maximality
at primes through $v$.

* For the upper estimate, take $B=2^L$. The
  [choice of capacity and cutoff](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableEulerParameters.lean)
  ensures $B\le v$. Consequently the
  [first prefix](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableEulerPrefix.lean)
  covers the entire requested interval of degree-one entries.
  Given an action on $r$ labels and the scaled lattice bounds,
  [euler_weight_upper](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableEulerUpper.lean)
  gives $P^r\le \mathrm{coefficient}(d,r,Z)L$ for the explicit
  discrepancy parameter $Z$.
* For the lower estimate, take $B=v$ and keep every degree-one
  entry with $p\ge b+2$. Any omitted factor above that threshold
  has [index at least $p^2$](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableDegreeSquare.lean).
  Assume there are at least $y$ occupied rows at cutoff $Cy$ for
  every positive $y$. This [density bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalDenseTablePrefix.lean)
  controls the first $2^k$ row sizes whenever $C2^k\le v$.
  Using the identity action on one label,
  [ordered_growth](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableOrderedGrowth.lean)
  gives $k+2\le 2C(b+2)^d P$. Here $C$ is the density constant,
  independent of the table capacity.

## Obtaining the lower density from the order

The [principal density theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalDensity.lean)
proves the counting hypothesis of the lower estimate for every
order in this construction. For $y\ge 1$ put $m=\lfloor y^{1/d}\rfloor$.
Reading the first $y$ codes in radix $m+1$ gives distinct
[integral columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalDigits.lean)
$Z_i$ of height at most $m$. Write $F=d^2D$ for the multiplication
bound and $e$ for the unit. Translate every column by the same amount,

$$X_i=Z_i+(F+3)m e.$$

If $X_i V=X_j$ for integral $V$, then $X_i(V-e)=Z_j-Z_i$ has height
at most $2m$. For any nonzero integral $U$, however,

$$
h(X_i U)\ge (F+3)m h(U)-h(Z_i U)\ge 3m h(U)>2m.
$$

Thus $V=e$ and $i=j$. This
[separation argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTranslateRigidity.lean)
also rules out zero generators by taking $U=e$ in the height bound.
The [norm estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalSampleBound.lean)
uses $m^d\le y$ and gives $|N(X_i)|\le Cy$ with

$$C=1+\bigl(F((F+3)h(e)+1)\bigr)^d.$$

[Looking up a generator](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalRowIndex.lean)
preserves its norm as the row size. The chosen representative of
the principal class need not be the order itself. Reading its word
and transporting the generator back shows that
[equal indices imply equal principal ideals](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrincipalReflection.lean).
The lookup therefore injects the $y$ codes into the occupied rows.

[euler_weight_lower](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableEulerLower.lean)
takes the order itself as the reference ideal. Given $C2^k\le v$,
it requires local maximality through $v$ and selection of the
degree-one entries above the exceptional range. It derives the
density and capacity bounds internally.

## From balance on classes to the upper bound

For a fixed output $i$, let $h_{ij}$ count the active classes $a$
that send input $j$ to $i$. The
[balance condition](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableBalancedLabels.lean)
is $h_{ij}=h_{i0}$ for all input and output labels. The number of
ideal rows in an individual class can vary.

At a threshold $t\le v$, the [row test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaskedRows.lean)
checks the size and label. Number the matching active classes
and give each the common word width at $t$. The
[forward map](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaskForward.lean)
changes the grid from $v$ to $t$ and records the class rank and word.
The [reverse map](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaskReverse.lean)
recovers the class address and restores the original grid. The
[maps are inverse on the accepted entries](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaskedTotal.lean).
Grouping the cells by class now splits each label count into $h_{ij}$
[active lattice counts](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaskedBlock.lean).

By balance these sums have the same number of contributions at
every input for a given output. The
[common surface estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassFamily.lean)
supplies a cost depending only on the order, before the sieve cutoff
is chosen. [balanced_upper](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableBalancedUpper.lean)
therefore has no lattice count hypothesis. It uses the order as
reference, local maximality and a balanced action compatible with
the selected factors.

One way to certify balance is to give a
[paired kernel translation](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableLabelShifts.lean)
for each input. At rank one, [single_upper](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableSingleLabel.lean)
works for every selection. The identity action would fail the
balance test for several labels, since only input zero would
contribute to output zero.

## Which primes need a local check?

Write $O$ for the given order and $B$ for its class bound.
The [stabilizer test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerDegree.lean)
says $TA\subseteq pA$ exactly when the multiplication kernel on
$A$ has index one. This index is unchanged when we replace $A$
by its [bounded representative](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerClass.lean)
$A'$. Let $c=[O:A']$. Since $c e\in A'$, the test gives
$cT=pY$ with $Y\in A'$. For a prime $p>B$ we have
$1\le c\le B<p$, so [coprime cancellation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCoprimeScale.lean)
gives $T\in pO$.

Thus [ClassTable.maximal_below](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassMaximalAt.lean)
requires local maximality only for primes through $B$, independently
of the Euler cutoff. The order still matters. For example, in
$\mathbb Z[2i]$ the ideal with basis $2,2i$ satisfies
$(2i)A\subseteq 2A$ although $2i\notin 2O$.

## Choosing an ideal by its stabilizer

Fix $C=B!$. Every active ideal representative $A$ contains
$Ce$ by [class_denominator](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassDenominator.lean).
For that representative compute a basis $G_A$ for
$$
  \{X\in O\mid XA\subseteq CA\}.
$$
Start with the identity matrix. For each column $a_j$ of $A$,
write multiplication by $a_j$ in the basis of $A$. Call the
resulting integral matrix $W_j$. The next step
[restricts the current lattice](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCongruenceRestriction.lean)
by $W_j X\in CO$. Bounded induction proves
[full rank](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerFull.lean)
and [exact membership](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerMembership.lean)
after any number of steps through $d$.

The lattice lies [between $CO$ and $A$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerInside.lean).
For $X,Y$ in it, $XY=CZ$ for some integral $Z$ because
$Y\in A$. The [scaled product law](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerProduct.lean)
puts $Z$ back in the lattice. This motivates using $G_A/C$
as a basis for a larger order.

[Minimize](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerMinimum.lean)
$|\det G_A|$ over the active list. If another entry $A'$
has a stabilizer containing this one, divisibility of the indices
forces equality. More precisely, [stabilizer_lift](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStabilizerRigidity.lean)
gives $T=mY$ with $Y$ in the minimizing lattice whenever
$TA'\subseteq CmA'$ and $m\ge 1$. This is the divisibility
statement needed after changing coordinates.

## Changing the order once for all moduli

Write $G$ for the minimizing numerator matrix. For its column
$g_j$, [factor the products](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderAction.lean)
to get an integral matrix $F_j$ with $CGF_j=L(g_j)G$. Here
$L$ denotes multiplication in the original field. The symmetry
of the products gives the [change of basis](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderChange.lean)
for every rational column $X$.

$$
   CG L'(X)=L(GX)G,\qquad Ge'=Ce.
$$

Cancellation gives the algebra laws. Taking determinants
transfers the field condition. The resulting
[order data](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderData.lean)
include an explicit bound on the entries of the new multiplication
table. The [coordinate identities](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaximalOrderEmbedding.lean)
retain the connection to the original field.

For a full ideal $B'$ of the new order,
[transport to $GB'$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderIdeal.lean)
in the original order. The stabilizer of its class representative
[contains the lattice generated by $G$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOverorderInclusion.lean).
Now suppose $T'B'\subseteq mB'$ with $m\ge 1$. The multiplier
$GT'$ carries $GB'$ into $CmGB'$. Transfer this to the class
representative and use rigidity to obtain $GT'=mY$ with $Y=GZ$
for integral $Z$. Cancelling $G$ gives $T'=mZ$.

[OrderProgram.maximal_test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaximalOrderTest.lean)
derives this divisibility in iPRA. The
[generated-model theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMaximalOrder.lean)
supplies local maximality for every positive modulus from the
original order data alone. This applies to the new table. Using
arithmetic information about the original table still requires
a comparison where the orders agree.

## Dyadic estimates with the computed order

Both [the lower estimate](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderEulerLower.lean)
and [the upper estimates](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderEulerUpper.lean)
now start from the original order data. They use the degree-one
factors of the enlarged order through $2^L$. Their sieve cutoffs
can differ. Each expression uses its own computed prefix.

* If $P$ retains every such entry with $p\ge b+2$, then
  $L\le K_b P$ for every $L$. To see why the size condition on
  the earlier lower estimate disappears, let $C$ be the density
  factor. When $L\ge C$, use $k=L-C$ and $C\,2^k\le 2^L$.
  The inequality $P\ge 1$ pays for the omitted $C$ and covers
  smaller $L$ as well.
* For positive $L$, a balanced action on $r\ge 1$ labels in which
  the selected factors fix every label gives $P^r\le K_r L$. With one label this
  holds for any selection.

Neither coefficient depends on $L$. The estimates at this stage
refer to the prime kernels of the computed table, so a comparison
with a specified family of arithmetic primes still matters.

## Why the label counts agree

Write $a(j)$ for the action of an active class $a$ on input $j$
and $\ell(a)=a(0)$. Assume every label occurs as $\ell(a)$ and
$a(\ell(z))=z(\ell(a))$ for any two active classes. Translation
by additive labels has this symmetry.

Fix an output $i$ and let $H(j)$ count active $z$ with $z(j)=i$.
A factor shifts the active classes by a bijection $K$ and the
labels by a permutation $\sigma$, with $(Kz)(j)=\sigma(z(j))$.
Then

$$
(Kz)(\ell(a)) = \sigma(a(\ell(z))) =
(Ka)(\ell(z)) = z(\ell(Ka)).
$$

[Reindexing by the kernel](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableLabelSymmetry.lean)
gives $H(\ell(a))=H(\sigma(\ell(a)))$. The factor list covers
every nonunit row, and a preimage occurs
[strictly earlier](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableOrderedPredecessor.lean).
[Bounded induction](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableCountInvariant.lean)
propagates $H(0)$ from the unit row to every occupied row.

Every active class has a [representative](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassSeed.lean)
in the table. Take its lattice index times the unit. The
[cutoff covers the required size](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableEulerWidth.lean)
for positive $r,L$. Surjectivity therefore gives $H(j)=H(0)$ for
every label $j$. [OrderProgram.euler_symmetric](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderSymmetricUpper.lean)
uses this to prove the upper estimate directly from symmetry,
surjectivity and the action on the same list of factors.

## Numbering pairs of tags

Two primitive recursive tags $F,G$ on active class addresses
determine a [finite image](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassImage.lean).
Use a fixed table of width $1+\mathrm{classBound}(d,D)^d$.
Index distinct pairs by their first occurrence among occupied
rows. The image size $r$ is positive and independent of $L$.
The [principal class has label zero](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassLabelPairs.lean).
Decoding a label gives an active address. Encoding that address
recovers the label. Encoding and then decoding an active address
preserves its two tags, even if the address changes.

If both kernel shifts respect equality of labels, decoding,
shifting and encoding gives [inverse permutations](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassLabelPermutation.lean)
on the image. A separate [lookup](Lean/IPRADerivations/Foundations/BoundedLabelNumber.lean)
computes the label of a represented pair. For an absent pair it
still returns a number below $r$, with no claim about its tags.
[ClassImage.operation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassLabelOperation.lean)
uses this lookup to combine an address and the decoded input
label. To apply it to addition of arithmetic tags one must still
show that the resulting pair occurs.

## From local tag identities to the Euler bound

Let $R(a,u,w)$ say that the tags of $w$ are the two proposed
outputs for $a,u$. The [local laws](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassTagLaws.lean)
require $R(1,u,u)$, symmetry in the first two inputs and invariance
under replacing the second input by another with the same label.
Here $1$ denotes the principal class. For each forward shift $K$,
check that $R(a,u,w)$ implies $R(Ka,u,Kw)$.

These hypotheses [imply closure](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableTagClosure.lean).
At a fixed input label decode it to $u$. The unit law gives a
first witness, and shifting a witness supplies the next one.
After each step, the lookup selects a representative with the
same two tags. Testing these two equalities on the decoded
result gives a quantifier-free induction predicate on classes.

The forward law implies that $K$ respects label equality.
Its partner gives a [section on the finite image](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassMoveForward.lean),
which suffices to prove both inverse laws. For a selected
factor it suffices to check that $K1$ has label zero. Translating
the unit law gives $R(K1,u,Ku)$, so symmetry and replacement imply
that $Ku$ has the label of $u$.

[OrderProgram.euler_tags](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderTagUpper.lean)
uses these hypotheses to prove $P^r\le K_r L$ with $r$ computed
from the actual image. The finite image and coefficient are fixed
before choosing $L$.

## Comparing two orders at one cutoff

Take the upper estimate for the base and the lower estimate for
a second order. Let $P$ and $Q$ be the corresponding selected
Euler products, with $P^r\le C L$ and $L\le A Q$. A
[projection](Lean/IPRADerivations/Foundations/GeneratedModels/SelectionOverflow.lean)
sends each retained factor of $Q$ to an equal selected factor of
$P$, with at most $n$ preimages per selected target. Excluded
factors can all go to one extra position of ratio one. Thus
$Q\le P^n$.

The [comparison theorem](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderImageBound.lean)
uses the single cutoff $L=1+A(AC)^n$. If $r>n$, then
$P^{n+1}\le CL\le ACP^n$ gives $P\le AC$, contradicting
$L\le AP^n$. Hence $r\le n$. All products are compared by
clearing positive denominators in iPRA.

If the image contains $(V(i),i)$ for every $i<n$ and an extra
point $(y,s)$, the [same table covers the graph](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderGraphCover.lean)
and that point. The two orders can depend on the extra point.

## A uniform computation on the active ideal classes

Work at a generated model point. Write $O$ for the order and $e$
for its unit. For positive $m,k$, an
[ideal presentation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealPresentation.lean)
consists of integral columns $X,Y$ such that

$$
X\in A,\qquad YA\subseteq mO,\qquad XY=m(e+kW)
$$

for some integral $W$. Separating $m$ from $k$ lets us multiply
the moduli while keeping the precision $k$ fixed. The
[paired kernel construction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelGenerators.lean)
splits the Bézout witnesses modulo $k$. Applying a kernel of
modulus $p$ gives a [presentation at modulus $pm$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPresentationKernel.lean).
For a homothetic ideal $B$ containing $ke$, the
[transfer theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPresentationTransfer.lean)
resets the modulus to $k$. It requires no divisibility relation
between $m$ and $k$.

At $m=k$, [reducing both columns modulo $k^2$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPresentationResidue.lean)
preserves the presentation if $ke\in A$. Test membership of $X$,
test $Y$ on the basis columns of $A$, and compare $XY$ with $ke$
modulo $k^2$. The [bounded search](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPresentationWitness.lean)
returns two columns and admits a quantifier-free success test.

[Address induction](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTablePresentations.lean)
now starts at the principal class and uses the complementary
kernel at each predecessor. For the computed maximal overorder,
[OrderProgram.enlarged_presentations](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderPresentations.lean)
provides the two computed columns for every active class with
$k$ equal to the factorial of the class bound. The variant
ending in `_at` accepts any positive common modulus.

## Multiplication of two active classes

For the presentation $X,Y$ of $A$ at the common modulus $k$,
[one kernel](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPresentationProduct.lean)
computes $AB$ on any full ideal $B$. Indeed every product of
members belongs to the kernel $\{z\in B:Yz\in kB\}$. Conversely
if $Yz=ku$ with $u\in B$ and $XY=k(e+kW)$, then

$$
z=Xu+(ke)(-Wz).
$$

Both summands are products of a member of $A$ and a member of
$B$. This [characterizes the class of the output](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIdealProductClass.lean)
and gives symmetry. The
[term `classTimes`](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassMultiplication.lean)
uses the computed $Y$ for the first class and the canonical
representative of the second class.

[Two multiplication kernels commute](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelAddressCommutation.lean)
at arbitrary positive moduli. Applying this to the kernel for
the second class gives $K(a)u=K(au)$ for any kernel action $K$.
Taking $K$ to be multiplication by another class gives
[associativity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassMultiplicationLaws.lean).

## Computing the residue tag

Use the common modulus $k$ and let $r\mid k$ be the modulus
of the character. For a canonical ideal $A$ write $w(A)$ for
its index and $N$ for absolute norm. With the presentation
$X,Y$ above define

$$
s_A=N(X)/w(A),\quad q_A=[O:K(X,k;O)],\quad C_A=N(Y)/q_A.
$$

These are [exact integer quotients](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPresentationCofactor.lean).
Indeed $w(A)q_A=k^d$, and $q_A$ divides $N(Y)$. For every
$Z\in A$, write $YZ=kU$. Taking norms gives
$C_A N(Z)/w(A)=N(U)$. In particular $C_As_A=N(e+kW)$
is coprime to $k$.

For the canonical representative $D$ of $AB$, both $C_Ds_As_B$
and $C_AC_Bs_As_B$ are [element norms](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassProductNorm.lean).
For the first, transport $X_AX_B$ from $AB$ to $D$ preserving
its relative size. The second is a product of two element norms.
Suppose a reader on integers prime to $r$ takes its unit value
on integral element norms and preserves and reflects equality
of values after multiplication by a unit modulo $r$.
[Cancel the common factor](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormTag.lean)
$s_As_B$ to conclude that $C_D$ and $C_AC_B$ have the same tag.

This proves [multiplication congruence](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassResidueTag.lean)
for the reader evaluated at $C_A$. On an ideal of index prime
to $r$ the same tag is the [value at the index](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassResidueIndex.lean).
For two tags, [independent congruences suffice](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassTagCongruence.lean).
Every kernel acts by multiplication by the shifted principal
class, giving the [translation law](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassProductTranslation.lean).

## Relative norm as the second tag

Fix two orders $H,F$. The [relative norm interface](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRelativeNorm.lean)
takes an integral element map $ν$ preserving the unit and absolute
norm, and a degree $n$. Its scaled product law sends $xy=mz$
to $ν(x)ν(y)=m^nν(z)$ for positive $m$.

For a full ideal $B$ in $H$, define its [image](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormImage.lean)
by two properties. It contains all $ν(z)$ for $z$ in $B$, and
every test $tZ∈sL$ holding on these elements extends to the
image. The unit ideal has this property. If the presentation of
$A$ uses $Y$ at modulus $k$, one [kernel step](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormImageKernel.lean)
with $ν(Y)$ at modulus $k^n$ turns an image of $B$ into one of
$AB$. A [Bézout identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormPresentation.lean)
obtained from the absolute norm handles the sum in this step.
The argument works at modulus one and uses no additivity of $ν$.

Transferring both inclusions of $uB=bA$ gives
[representative independence](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormImageHomothety.lean).
Consequently the [reader](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassNormProgram.lean)
can use a canonical presentation and the unit ideal. It sends
the principal class to the principal class and [respects multiplication](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassNormCongruence.lean).
The congruence needed for the joint image requires presentations
only in $H$.

## Reading the two tags on a paired kernel

Let $P$ be the kernel on the order $H$, and suppose
$\dim H=n\dim F$. The [equal-index test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormImageLabel.lean)
identifies the norm class of $P$ with the class of a full ideal
$J$ of $F$ whenever $w(J)=w(P)$ and every $ν(z)$ for $z∈P$
belongs to $J$. Indeed, the computed image is contained in $J$.
Its [index](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormImageIndex.lean)
equals $w(P)$ by comparing the two kernel degree formulas using
$(k^n)^{\dim F}=k^{\dim H}$. Inclusion at equal index is equality.

The kernel has a [presentation at its own index](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelPresentationIndex.lean).
The reader can use a different modulus, in particular the
[common modulus multiplied by the conductor](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassModulusMultiple.lean).
When $w(P)$ is prime to that conductor, the
[two readings](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormTagsKernel.lean)
are the character value at $w(P)$ and the class of $J$.
A trivial character value and principal $J$ give label zero.
Passing to a quotient of the second tag will allow a larger
set of ideals $J$.

## Numbering the quotient by a class image

For a [class homomorphism](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassHomomorphism.lean)
$U$ into the classes of $F$, take the
[least address](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassOrbitMinimum.lean)
among $aU(i)$ as $i$ ranges over the active source classes.
The principal class starts the bounded search. Translating by
any image element permutes the candidates. The
[complementary kernel](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassInverse.lean)
computes an inverse for every active class.

Two classes have [equal minima](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassOrbitEquality.lean)
exactly when one is a translate of the other by an image element.
Indeed, from $aU(i)=bU(j)$ we recover $a=bU(ji^{-1})$.
[Consecutive labels](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassOrbitQuotient.lean)
therefore number the quotient. Each label below its size occurs
and zero detects the image of $U$.

For another class homomorphism $G$ into the same target, use the
[quotient label of $G(a)$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassJointQuotient.lean)
as the second tag of $a$. The first tag can be any reader whose
equality is preserved by multiplication. Their joint label
vanishes exactly when the first tag agrees with its value on
the unit and $G(a)$ lies in the image of $U$.

## From ideals to the selected factors and graph

Let $G$ be the relative class norm and $U$ the class map defining
the quotient. For a paired kernel $P$, it is enough to find $J$
as in the equal-index test with class in the image of $U$.
If the residue tag also takes its unit value on $w(P)$, the
[joint label vanishes](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormQuotientKernel.lean).
For a full ideal $B$ prime to the conductor, the same test on
$B,J$ [realizes a point](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalNormQuotientPoint.lean)
whose first coordinate is the character at $w(B)$ and whose
second coordinate is the consecutive quotient label of $J$.
For the computed maximal order, [presentations are available](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderNormPresentation.lean)
at the index times the common denominator for every full ideal.

For any [valid table of paired kernels](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/ClassTableProductTags.lean),
multiplication congruence supplies the translation hypotheses on
every row. Only the selected rows need the vanishing test.

## Counting the cosets and the image

The comparison theorem now needs only a
[projection with a zero test on selected shifts](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderSelectedProjection.lean)
when equality of the tags is preserved by multiplication. This
bounds the size of the quotient and covers a graph with
[either coordinate as its argument](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderSelectedGraph.lean).

For a class homomorphism $G$ with target $C$, let $B=C/\operatorname{im}G$.
The [index formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalClassIndexFormula.lean)
is $|B|\,|\operatorname{im}G|=|C|$. Use a rectangular table with
one row per coset and one column per distinct image element.
The entry is the product of the row representative and the
column element. Its coset recovers the row, then cancellation
recovers the column. The coset criterion shows that every
active address occurs. Both counts use [bounded arithmetic](Lean/IPRADerivations/Foundations/GeneratedModels/RectangleCounting.lean),
including the choice of a preimage by search.

## Integral maps on computed maximal orders

A rectangular map can have a denominator $m$ after changing bases.
Write $W$ for its integral numerator, $u$ and $e$ for the two units
and $L$ for multiplication in the target. Suppose
$Wu=me$ and $L(Y)W=mWB$ with integral $Y,B$ and $m>0$.

The [divisibility argument](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalIntertwinerIntegral.lean)
uses the ideal of elements $z$ for which $L(z)W=mR$ with integral $R$.
Applying the equation to $u$ gives $z=Ru$. Commuting multiplication
by $z$ with multiplication by $Y$ gives $L(Y)R=mRB$.
Thus $Yz/m=RBu$ belongs to the same ideal, with witness $RB$.
The ideal contains $m$ times the order, so maximality gives $Y/m$
in the target order.

For old coordinates given by $G_H/C_H$ and $G_F/C_F$, the
[transport formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBasisTransport.lean)
takes an integral map $P$ to
$W=C_F\operatorname{adj}(G_F)PG_H$ with $m=|\det G_F|C_H$.
Here the adjugate is normalized to give the absolute determinant.
For a projection, the multiplication identity at $G_H X$ suffices to
[divide $WX$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBasisTransportIntegral.lean).
The resulting values preserve
[scaled products](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBasisTransportProduct.lean)
on that domain. For an inclusion or an automorphism the identity
holds everywhere, giving a single
[integral matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBasisTransportMatrix.lean)
that preserves the unit and the multiplication action.

## A term for the cyclic norm

For a multiplicative action $S$ fixing the unit, form the
[cyclic product](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicProduct.lean)
$Z_j(X)=(L(X)S)^je$. This uses the existing matrix power operation.
Two formulas describe the next step.

$$
Z_{j+1}(X)=X\,S(Z_j(X))=(S^j X)\,Z_j(X).
$$

If $S^n=1$, these formulas prove that
[$Z_n(X)$ is fixed](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicProductStep.lean)
even when $X=0$. A scaled product $XY=aT$ gives
$Z_n(X)Z_n(Y)=a^n Z_n(T)$ by induction.

The [binary term](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicNormProgram.lean)
projects $Z_n$ to the smaller order. The proof uses the projection
laws only on fixed elements. Writing $h$ for absolute norm, the
[absolute norm calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicNormAbsolute.lean)
compares $h_F(\nu X)^n=h_H(Z_n(X))=h_H(X)^n$ and reflects equality
through the positive power. Together these give
[the relative norm laws](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicRelativeNorm.lean)
under the [cyclic descent hypotheses](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicDescent.lean).

## Checking the old multiplication tables and contracting a kernel

The [fixed-axis criterion](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicFixedAxis.lean)
works on the original integral tables. Write $I$ and $P$ for inclusion
and projection of the first block. Give a unit-preserving periodic
action $S$ that preserves multiplication, $d_H=n d_F$, $Ie_F=e_H$,
and two facts about the coordinates.

* Multiplication by $IY$ is $1_n\otimes L_F(Y)$.
* A fixed integral column $X$ satisfies $I(PX)=X$.

The first identity gives the determinant power by
[repeating a diagonal block](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKroneckerNorm.lean).
[CyclicFixedAxis.relativeNorm](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicFirstBlock.lean)
then supplies the norm on the computed maximal orders.
[Including that norm](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicNormImage.lean)
returns the orbit product. Its first factor belongs to the input
ideal $B$, so the norm belongs to the contraction of $B$.
The other factors need only be integral.

Let $V$ denote the lifted inclusion and $J=V^{-1}B$ the
[computed preimage ideal](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPreimageIdeal.lean).
Its index $w$ divides the index $b$ of $B$. Also $w e_F$ belongs
to $J$, so $w e_H$ belongs to $B$ and $b\mid w^{d_H}$.
[For prime $b$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPrimeContraction.lean)
this gives $b=w$. Consequently
[CyclicInclusion.prime_kernel_tag](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicContractionIndex.lean)
identifies the norm class of a prime-index kernel with the class
of this explicit contraction. The argument uses primality of the
index. A prime ideal of higher residue degree may lose index on
contraction.

## Counting classes fixed by the cyclic action

Write $A$ and $C$ for the source and target class groups and $G$
for the class norm. The action $\sigma$ on $A$ takes an ideal to
its image. It is computed by taking the preimage under the inverse
power. The [norm is invariant](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalInvariantNormImage.lean)
under this transformation. For $D(a)=\sigma(a)/a$, its image
therefore lies in the kernel of $G$.

Let $f$ count fixed classes in $A$. Each fiber of $D$ is covered
by translates of these classes, so $|A|\leq |\mathrm{im}\,D|f$.
On the other hand, choose one preimage of each value of $G$.
Multiplying these representatives by distinct values of $D$ gives
[distinct classes](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalInvariantClassGrid.lean)
in $A$. Cancelling the positive image size of $D$ gives
[$|\mathrm{im}\,G|\leq f$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalInvariantImageBound.lean).

The remaining count has a concrete
[embedding criterion](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedClassEmbedding.lean).
For each fixed class $a$ and each $j<m$, give a tag $F(a)<h$
and a class $J(a,j)$ in $C$ which together determine $a$ and $j$.
Then $fm\leq h|C|$. If $h>0$ and $nh\leq m$,
[CyclicExtension.index_bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicExtensionIndex.lean)
gives $n\leq |C/\mathrm{im}\,G|$ for the computed norm quotient
on the enlarged orders, assuming the class presentations.

## A common operator for cyclic descent

On the enlarged source order let $S$ be the transported action
and write $[u]$ for multiplication by $u$. Suppose two integral
matrices with columns $a_j,b_j$ give a
[finite operator](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSeparabilityFilter.lean)
$$
F(X)=\sum_{j<m}[a_j]X[b_j],\qquad F(I)=I,\qquad F(S^i)=0\quad(0<i<n).
$$
These tests form the hypothesis `Separates`. The operator is linear
and commutes with left multiplication by $[u]$.

For integral $U$ of relative norm $r^n$ with $r>0$ put $T=[U]S$.
The [twisted power formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTwistedPower.lean)
writes $T^i$ as the regular matrix of a partial orbit product times
$S^i$. Hence $T^n=r^n I$ and $F(T^i)=0$ for $0<i<n$. Compute
$H_0=0$ and $H_{i+1}=rH_i+T^i$. Then $TH_n=rH_n$ and
[$F(H_n)=r^{n-1}I$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFilterOrbit.lean).
The latter identity rules out $H_n=0$ even when the sum of the
translates of a particular starting column vanishes.

[CyclicInclusion.hilbert90](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFilteredHilbert90.lean)
selects the first nonzero column $\gamma$ of $H_n$. It is integral
and satisfies $U\,\sigma(\gamma)=r\gamma$. The coefficients of $F$
are used in the proof of nonvanishing. The program computing
$\gamma$ only needs the algebra, action, numerator, denominator
and period.

## Reflecting equality of contracted classes

With the same coefficients, take $T=S$ and $r=1$. Then $H_n$
is the trace operator, $SH_n=H_n$ and $F(H_n)=I$. For a stable
ideal $L$ the [trace of a member](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitMembership.lean)
lies in $L$ and comes from the contraction. If an integral multiplier
$u$ carries the fixed members of $L$ into an ideal $R$, then
$[u]H_n$ carries $L$ into $R$. The
[filter preserves this property](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFilterMembership.lean)
by ideal closure. Since $F([u]H_n)=[u]$, the same multiplier
works on every member. This argument also applies to natural scalars.

Consequently, if two stable ideals have equivalent contractions,
[CyclicInclusion.lift_homothety](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalCyclicHomothety.lean)
lifts a relation $uJ'=rJ$ between the contractions to
$\iota(u)L'=rL$. Test the two inclusions on fixed members and
apply the preceding argument, with targets $rL$ and $\iota(u)L'$.
The multiplier stays nonzero under inclusion. This proves equality
of the original ideal classes and retains the specific scalar
needed for the second part of the embedding criterion.

## A fixed unit from each fixed class

For a fixed class use its canonical ideal $L$ and the computed image
$L'=\sigma(L)$. These have equal indices by
[the inverse-action calculation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalActionWeight.lean).
Compute a nonzero integral $U$ such that $UL'=bL$, with $b$ the
index of $L'$. This convention gives $(U/b)\sigma(L)=L$.

In matrix coordinates $[U]SL=bLW$ for an integral $W$.
[Iterating](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalTwistedLattice.lean)
through the period gives $[Z_n(U)]L=b^nLW^n$, where $Z_n$
is the orbit product. Maximality implies that
$\eta=Z_n(U)/b^n$ is integral. The absolute norm of $U$ is
$b^d$, with $d$ the dimension of the source. The quotient therefore
has absolute norm one. The action fixes it since it cyclically
permutes the factors. This proves
[PeriodicAction.fixed_unit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedClassUnit.lean).

A [binary term](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedUnitReader.lean)
computes this unit from a class address. Any bounded tag on fixed
units now gives a bounded tag on the fixed classes. A
[bounded search](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedTagRepresentative.lean)
selects the same representative for every class with a given tag.
The arithmetic choice of tags must still ensure that units with
equal tags differ by a norm of a unit.

## From fixed units to the cyclic index bound

Suppose two fixed classes with canonical ideals $A,B$ receive
the same tag. Write $U S(A)=bA$ and $V S(B)=cB$ as above. Choose $B$
by the bounded search, so it depends only on the tag. Let
$\eta=Z_n(U)/b^n$ and $\theta=Z_n(V)/c^n$.
[UnitChoices](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitChoices.lean)
asks for $m$ nonzero integral columns $w$ satisfying
$\eta Z_n(w)=\theta$. Two labels must agree whenever there is
a unit $v$ with $w'S(v)=wv$.

The orbit products of $bV$ and $cUw$ agree. The
[adjusted Hilbert 90 witness](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalAdjustedWitness.lean)
therefore gives a nonzero integral $\gamma$ with
$bV S(\gamma)=cUw\gamma$. Let $R$ be the kernel presenting
the class of $A$ relative to $B$. For $z\in R$ apply the
[product test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKernelActionStep.lean)
at the modulus times the identity and at the presenting column of $B$.
This gives $cU S(z)=bV z'$ with $z'\in R$. Cancellation yields
$S(\gamma z)=\gamma w z'$, proving that $\gamma R$ is stable.

The [output](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMatchedOutput.lean)
is the class of the contraction of $\gamma R$. Equal outputs
give equal upper classes by lifting a homothety. With the same tag,
the two reference ideals agree. Cancelling their class recovers
[the original class](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMatchedOutputClass.lean).
At that class the two multipliers of $R$ differ, after the lift,
by a unit $v$. The inclusion is fixed by the action, so the two
orbit equations imply $w'S(v)=wv$. This recovers
[the label](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMatchedOutputLabel.lean).

These maps give the
[fixed-class embedding](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalMatchedClassEmbedding.lean).
The identity unit ensures $h>0$. With $nh\le m$,
[CyclicInclusion.maximal_index](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderCyclicIndex.lean)
gives $n\le |C/\mathrm{im}\,G|$ using the computed class
denominators in both orders. Its hypotheses are a cyclic inclusion
fixed by the generator, the separating coefficients, the unit
choices and the numerical inequality.

## Counting the unit choices on a finite quotient

[UnitTags.choices](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSeparatedUnitChoices.lean)
splits the unit problem into two parts. Find a single nonzero
integral $w_0$ with $\eta Z_n(w_0)=\theta$ for each matched pair.
Independently find $m$ columns $v_j$ with $Z_n(v_j)=1$, separated
modulo changes of generator. Use $w_0v_j$ at every pair. The orbit
product is multiplicative, and the separation test cancels $w_0$.

For the finite count write $R$ for a finite abelian quotient of
the units, $F$ for the orbit product on $R$ and $G$ for the map
induced by $v\mapsto S(v)/v$. Thus $G(F(x))=1$.
Let $H$ contain the image of $F$. Take $h$ to count the $H$-cosets
meeting $\ker G$ and $m$ to count the $\mathrm{im}\,G$-cosets
meeting $\ker F$. The two lists and their labels come from
[bounded search](Lean/IPRADerivations/Algebra/FiniteAlgebra/TranslationRepresentatives.lean).
Suppose $H\cap\ker G$ contains $n$ elements $J_t$ distinct modulo
$\mathrm{im}\,F$. The [shifted list](Lean/IPRADerivations/Algebra/FiniteAlgebra/TranslationIndex.lean)
of products of the $h$ representatives with the $J_t$ then gives
$nh$ disjoint translates of $\mathrm{im}\,F$ inside $\ker G$.

Here is the [finite comparison](Lean/IPRADerivations/Algebra/FiniteAlgebra/TranslationCover.lean).
Choose $u_i$ and $v_j$ once per distinct value of $F$ and $G$,
respectively. Write $A_k$ for a shifted representative and $B_b$
for a representative from the second list.

* The map $(i,j,k)\mapsto A_k F(u_i)v_j$ is injective.
  Applying $G$ identifies $j$. Cancellation recovers $k$ and $i$.
* The map $(i,j,b)\mapsto u_i B_b G(v_j)$ covers $R$.
  For $y\in R$ choose $i$ with $F(u_i)=F(y)$. The second list
  covers $y/u_i$ up to translation by $\mathrm{im}\,G$.

Cancel the two positive image sizes to obtain $nh\le m$.
[CyclicInclusion.index_of_unit_quotient](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderUnitQuotient.lean)
uses this inequality and the two lists. The
[unit quotient hypotheses](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitQuotient.lean)
include lifting equal tags to links and lifting kernel rows to
orbit-product-one columns. The finite count alone does not
establish those arithmetic properties.

## Lifting a finite norm computation

Suppose the [unit projection](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitProjection.lean)
$\pi$ has a section and respects multiplication, the orbit product
and changes of generator. A change of generator upstairs then
[projects to a translation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalProjectedRelation.lean)
by an element of $\mathrm{im}\,G$.

For fixed units $\eta,\theta$, let $z$ be a tentative unit with
$\pi(\eta Z_n(z))=\pi(\theta)$. Then
$\delta=\theta/(\eta Z_n(z))$ is fixed and belongs to $\ker\pi$.
Suppose a program $K$ gives $K(\delta)\in\ker\pi$ with
$Z_n(K(\delta))=\delta$ for such units. The
[correction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitCorrection.lean)
$w=zK(\delta)$ now satisfies both $\pi(w)=\pi(z)$ and
$\eta Z_n(w)=\theta$.

* For a row in $\ker F$, use its chosen lift as $z$ and take
  $\eta=\theta=1$. This gives a representative of orbit product one.
* For fixed units with the same label, assume that $H$ identifies
  their projections only if they differ by a value of $F$.
  A [bounded search](Lean/IPRADerivations/Algebra/FiniteAlgebra/TranslationPreimage.lean)
  supplies a row $i$ with $\pi(\eta)F(i)=\pi(\theta)$.
  Apply the correction to the lift of $i$.

[UnitProjection.quotient](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitQuotientLift.lean)
combines both programs. This reduces the lifting obligations to
the norm lift on the kernel and the stated condition on $H$
for projections of fixed units. Constructing the actual projection
and verifying those two properties remain arithmetic work.

## One unit supplies both the shifts and norm descent

Let $v$ be a unit whose class $g=\pi(v)$ is fixed by the induced
action, so $G(g)=1$. Set $J_i=\pi(Z_i(v))$ using the orbit product of
length $i$. The [internal induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalProjectedUnitPowers.lean)
proves $G(J_i)=1$. Indeed, $J_0=1$ and the orbit recursion gives
$J_{i+1}=J_i g$ whenever $J_i$ is fixed. In particular $J_n=F(g)$.

The [subgroup](Lean/IPRADerivations/Algebra/FiniteAlgebra/TranslationExtensionSubgroup.lean)
$H$ is enumerated by the $n|R|$ entries $J_i F(u)$ with $i<n$ and
$u\in R$. Repetitions are allowed. Reduction at $n$ absorbs $F(g)$
in the second factor. Assume the following single
[condition on fixed lifts](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedPowerGap.lean).

> If $i<n$ and $J_i$ has a lift to a genuinely fixed unit, then $i=0$.

The [image of fixed units](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedUnitImage.lean)
contains every $F(u)$ and is closed under division. Thus two equal
entries with different shifts would give a fixed lift for the power
at the positive difference of the two indices. Likewise, whenever
two fixed units differ modulo projection by $J_i F(u)$, division by
$F(u)$ exhibits a fixed lift of $J_i$. This proves
[norm descent](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPowerNormDescent.lean).

[CyclicInclusion.index_of_unit_powers](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderUnitPowers.lean)
combines these facts with the lift on the kernel. The unit $v$ need
only be fixed after projection.

## Constructing the finite quotient from an integral unit subgroup

[CyclicInclusion.index_of_unit_subgroup](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderUnitSubgroup.lean)
is the resulting conditional index theorem. Keep the cyclic inclusion,
separating coefficients and fixed original inclusion from the preceding
argument. Write $S$ for the transported action and $Z_i(v)$ for its
orbit product. The following data suffice on the enlarged upper order.

1. A [subgroup](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitSubgroup.lean)
   $\Lambda$ of integral units, stable under $S$, with a primitive
   recursive membership test on units.
2. A height $H$ such that for each unit $x$ of height greater than $H$
   some $u\in\Lambda$ has $\mathrm{ht}(ux)<\mathrm{ht}(x)$.
3. A primitive recursive bound $B(x)$ such that every fixed
   $x\in\Lambda$ admits $u\in\Lambda$ with $Z_n(u)=x$ and
   $\mathrm{ht}(u)\le B(x)$.
4. A unit $v$ with $S(v)/v\in\Lambda$. For $i<n$ and a fixed unit
   $w$, require that $w/Z_i(v)\in\Lambda$ implies $i=0$.

Here is how the proof obtains the finite programs.

* Test two units by [membership of their ratio](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitCosetTest.lean).
  To minimize height within the class of $x$, search all unit words
  up to the height of $x$. Assign a nonmatching row the height of
  $x$ itself. The [minimum](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitClassMinimum.lean)
  is realized in the class and no taller unit could improve it. Hence
  [one shortening step](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitHeightDescent.lean)
  forces this minimum to be at most $H$, also at nonstandard heights.
* The words of height at most $H$ now cover all classes. Retain the
  first representative of each class. The [lookup theorem](Lean/IPRADerivations/Foundations/GeneratedModels/ClassListLabels.lean)
  applies to arbitrary covered inputs. It gives
  [exact class labels](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitClassList.lean)
  even for units outside the search box.
* Compute multiplication, the action, the change $S(x)/x$ and
  the norm on representatives. [Stability of every prefix](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStableOrbit.lean)
  follows by bounded induction, giving the
  [unit projection](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitLabelProjection.lean).
  A [second bounded search](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitNormPreimage.lean)
  tests the subgroup predicate and orbit product on words of height
  at most $B(x)$. This supplies the required norm lift without choosing
  a preferred preimage in the arithmetic hypotheses.

## Building the subgroup from tables of exponents

At a model point, take a
[periodic action](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalActionNorm.lean)
$S$ with period $n>0$. Let
$V_0,\ldots,V_{q-1}$ be a family of unit columns given by a term.
For an $n$ by $q$ table $A$ of natural exponents define

$$
R_i(A)=\prod_{j<q}V_j^{A_{ij}},\qquad
P_0(A)=e,\qquad P_{i+1}(A)=R_i(A)\,S(P_i(A)).
$$

Write $P(A)=P_n(A)$ and $T(A)=\sum_{i<n}\sum_{j<q}A_{ij}$.
The [orbit product](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitMonomialProduct.lean)
is a unit and takes addition of exponent tables to multiplication.
Let $\rho$ move the first row to the end. The
[rotation laws](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitMonomialCycle.lean)
give $T(\rho A)=T(A)$ and $P(\rho A)=S(P(A))$, including when $n=1$.

A unit $v$ belongs to
[$\Lambda$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedOrbit.lean)
if two term tables satisfy $T(A)=T(B)$ and $P(A)=vP(B)$.
Adding pairs of tables gives multiplication and exchanging the two
tables gives inversion. This proves the
[subgroup laws](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedSubgroup.lean).
Rotating both witnesses gives
[stability](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedRotation.lean).
These facts require no independence hypothesis on the family.

The additional hypothesis
[OrbitGapBound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedRigidity.lean)
asks for a primitive recursive bound $H(v)$ on $|A_{ij}-B_{ij}|$
for **every** witness pair for $v$. Under this hypothesis, if the
tables have equal totals and equal products, they agree entrywise.
Indeed, [bounded induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitScaleInduction.lean)
preserves product equality after multiplying the tables by a common
factor. Use $H(e)+1$ as that factor. Any unequal entries would violate
the bound at the identity.

Now suppose a unit $v$ satisfies $S(v)=v$ and $P(A)=vP(B)$, with arbitrary totals.
The two tables $A+\rho B$ and $B+\rho A$ have equal totals and
[equal products](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedOrbitTables.lean).
Entrywise equality followed by induction down each column gives
[$A_{ij}+B_{0j}=B_{ij}+A_{0j}$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFixedOrbitDifference.lean).
Thus the exponent difference is constant down each column.

For membership in $\Lambda$, subtract $\min(A_{ij},B_{ij})$ from
both entries in each cell. This [cancellation](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedCompression.lean)
preserves the ratio and equality of totals. Now all entries are below
$b=H(v)+1$. Encode each row in base $b$, then encode the rows in base
$b^q$ and [pair the two tables](Lean/IPRADerivations/Foundations/GeneratedModels/BoxCodePair.lean).
The [bounded search](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitSearch.lean)
tests the totals and the product equation on the decoded tables.
Compression proves that every member has a word in the search range.

For fixed $v\in\Lambda$, the first rows of the two tables found by the
search have equal weight. Indeed the total difference is $n$ times
the first-row difference and $n>0$. Take the ratio
$\lambda=R_0(A)/R_0(B)$. Padding each row with zeros puts $\lambda$
in $\Lambda$. Repeating each row $n$ times gives $Z_n(\lambda)=v$.
The [lift program](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedKernel.lean)
uses the very same word as the membership test. This supplies the lift
directly and dispenses with a separate estimate on its height.

For $q>0$, the [distinguished unit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedOrbitGenerator.lean)
is the first seed. Its image under $S$ belongs to the same coset by
rotation. If a prefix of length $i<n$ represents a fixed unit modulo
$\Lambda$, appending its table to a balanced witness gives a fixed
ratio with total difference $i$. Constancy down each column forces
$n\mid i$, hence $i=0$.

Consequently [CyclicInclusion.index_of_balanced_units](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderBalancedIndex.lean)
reduces the unit hypotheses of the cyclic index bound to a nonempty
family of seed units, the bound on all exponent differences and a
single step of strict height descent above a threshold.

## A sufficient height inequality for descent

Write $r=nq$, let $E_i=P(\Delta_i)$ for the indicator of one cell
and let $W=P(\mathbf{1})$ for the whole table. We use
[$h(x)=d^2D\,\mathrm{ht}(x)$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitSize.lean),
where $D$ bounds the structure constants. This gives $h(xy)\le h(x)h(y)$
and $h(x)\ge1$ for units. In particular
[$h(a^k)\le h(a)^k h(e)$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitPowerHeight.lean),
where $e$ is the identity. We retain the factor $h(e)$ even at exponent zero.

Each [multiplier](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakMultiplier.lean)
$E_i^r/W$ belongs to $\Lambda$ because $r\Delta_i$ and $\mathbf{1}$
have the same total. To show that some multiplier works, suppose
$h(W^{-1})\le C$. Suppose also that for every unit $y$ there is a cell
$i$ with $h(E_i)\le A$ such that every unit $z$ satisfies

$$
  2C h(E_i z) \le h(z)+J h(zy).
$$

[SeedUnits.descent](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakDescent.lean)
then gives strict height descent above $L=J A^r h(e)$. Indeed, take
$y=x^{-1}$ and keep the selected cell fixed. At $z_k=E_i^k x$,
the error term is $J h(E_i^k)\le L$ for $k\le r$. If
$h(z_k)\le h(x)$ and $\mathrm{ht}(x)>L$, the inequality gives
$C h(z_{k+1})<h(x)$. Since $C\ge1$, this [induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitContractionPower.lean)
continues through step $r$. Multiplication by $W^{-1}$ then gives
$\mathrm{ht}((E_i^r/W)x)<\mathrm{ht}(x)$.

## Bounding all exponent differences by the height of the unit

The same $h$, $r$, $E_i$ and $W$ give a way to prove the search
bound. Assume $B\ge1$, $h(W^{-1})\le C$ and $T\ge2BC$. The other
[height hypotheses](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakGapBound.lean)
are as follows.

* Every cell satisfies $h(E_i)\ge T h(e)$.
* Distinct cells satisfy $h(E_i E_j)\le B$.
* For every unit $z$, some cell satisfies $h(E_j z)\ge T h(z)$.

Fix a cell $\ell$. Once $h(E_\ell z)\ge h(z)$, no other cell can
supply the last inequality at $E_\ell z$, since
$h(E_j E_\ell z)\le B h(z)<T h(E_\ell z)$. Thus
[bounded induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitGrowth.lean)
gives $h(E_\ell^N)\ge T^N h(e)$.

Suppose $P(A)=vP(F)$ with equal weights. Choose $\ell$ maximizing
the positive part $m$ of $A_i-F_i$. [Fill the table](Lean/IPRADerivations/Foundations/GeneratedModels/BoxComplementBound.lean)
by $D_i=m+F_i-A_i$. Its weight $N=rm$ bounds both signed differences
in every cell, and $D_\ell=0$. This holds even for $m=0$, when the
whole table has weight zero. Cancellation gives $vP(D)=W^m$.

Set $Z=E_\ell^N P(D)$. Each of the $N$ factors pairs $E_\ell$ with
a cell other than $\ell$. To [prove the bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitMixedTable.lean)
$h(Z)\le B^N h(e)$, induct on the number of cells already included.
The step adds $D_i$ pairs at cost $B^{D_i}$. A zero entry costs
nothing and requires no estimate on $E_\ell^2$.

Now $vZ=W^m E_\ell^N$. [Removing the power of W](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalUnitPowerUndo.lean)
and applying the previous inequalities yields

$$
  (2BC)^N h(e)\le T^N h(e)\le h(E_\ell^N)
  \le C^m h(v) B^N h(e).
$$

As $m\le N$ and $C\ge1$, [cancellation](Lean/IPRADerivations/Core/PowerGap.lean)
gives $N\le 2^N\le h(v)$. Hence the same reader $v\mapsto h(v)$
works for every representation of $v$.

[CyclicInclusion.index_of_peaks](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderPeakIndex.lean)
combines this estimate with the descent criterion. It is conditional
on the original cyclic inclusion and separation data, a nonempty
family of seed units, and the stated height inequalities. Constructing
these data in the required orders remains open.

## Testing the units at one precision

[CyclicInclusion.index_of_places](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderPlaceIndex.lean)
reduces both height arguments to tests with one fixed family of scaled
evaluations $s_i$ and a common denominator $Q$. The index $i$ runs
over the same rectangular array as the units $E_i$.

The [comparison hypotheses](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlaceSizes.lean)
are $R h(z)\le\max_i s_i(z)\le U h(z)$ and two inequalities at every
place. With $\delta=\eta h(z)h(y)$ they read

$$
 Qs_i(zy)\le 2s_i(z)s_i(y)+\delta,\qquad
 s_i(z)s_i(y)\le 2Q s_i(zy)+\delta.
$$

The [tests on the seeds](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlacePeaks.lean)
bound each $s_i(E_i)$ from below by $P$, all $s_j(E_i)$ from above
by $F$, and those with $j\ne i$ by $L$. They also bound $h(W)$ from
above and all $s_j(W)$ from below. The scalar inequalities in
`PlaceBudget` guarantee enough room for the multiplication error.

For example, $F\le RA$ gives $h(E_i)\le A$. Choose a place detecting
the height of $E_i E_j$ for $i\ne j$. At least one factor has
evaluation at most $L$ there, so
$QR h(E_i E_j)\le 2FL+\eta A^2\le QRB$.
For expansion choose a place with $s_i(z)\ge R h(z)$. Then

$$
 PR h(z)\le 2QU h(E_i z)+\eta A h(z).
$$

Thus $2QUT+\eta A\le PR$ gives the required expansion.
For [contraction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlaceContraction.lean)
choose the cell using $y$ alone. A place detecting $h(E_i z)$ either
sees a small value of $E_i$ or is the chosen place, where the second
product inequality controls $s_i(z)$ through $h(zy)$. This proves the
bound uniformly in $z$. All later iterations use exact height
inequalities, so they require no increase in precision.

## Explicit constants for rounded evaluations

For a Gaussian integer evaluation $g_i$, take $s_i(z)=\|g_i(z)\|_1$,
the sum of the absolute real and imaginary coordinates. The
[reverse product inequality](Lean/IPRADerivations/Analysis/RationalArithmetic/Complex/GaussianL1Product.lean)
follows by squaring and comparing with the multiplicative squared
Euclidean norm. Thus [one error bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGaussianPlaces.lean)
suffices for both product estimates,

$$
 2\|Q g_i(zy)-g_i(z)g_i(y)\|_1\le\eta h(z)h(y).
$$

Suppose the error coefficient satisfies $\eta\le QD_0$ with
$D_0\ge1$. Fix $K\ge1$ covering $h(e)$ and the normalized comparison
constants. Choose $X\ge 1+12CK^6$ with $C=4K^4$ and any $Y\ge1$.
The intended choice for $r\ge2$ places is $Y=X^{r-2}$. Set

$$
 A=K^2XY,\quad B=3K^3Y,\quad T=2BC,\quad J=8CAK^2.
$$

After choosing the units, let $H\ge h(W)$. The
[precision theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlacePrecision.lean)
proves all the scalar inequalities for

$$
 Z=(A+2H)KD_0,\qquad R=XZ,\quad Q=KR,\quad U=K^2R.
$$

In normalized units this leaves the comparison
$h(z)/K\le\max_i s_i(z)/Q\le K h(z)$ and the following tests.
The peak must reach $XY/K$, every evaluation of a seed must be at
most $KXY$, and off its peak it must be at most $K/X$. Every
evaluation of $W$ must reach $1/K$. The
[Lean definitions](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlaceSchedule.lean)
clear all denominators. Neither the exponent bound nor the descent
threshold depends on $H$ or $D_0$.

## Checking the error on pairs of basis vectors

Let $g$ consist of two integral rows evaluated on the coefficient
column, one for each Gaussian coordinate. It suffices to bound
$\|g(e_j)\|_1$ by $L_0$ and to test

$$
 \|Q g(e_j e_k)-g(e_j)g(e_k)\|_1\le QB_0
$$

on all pairs of standard basis columns. For fixed $z$, the two
coordinates of $Q g(zy)-g(z)g(y)$ are
[linear forms in $y$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGaussianDefectCoordinates.lean).
Bounding a row at $y$ costs at most $d\,\mathrm{ht}(y)$ times its
maximum on basis columns. By commutativity we can
[apply the same estimate again](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSymmetricRowBound.lean)
to $z$. Keeping the difference inside the linear form preserves the
cancellation between the two terms.

Since $d\,\mathrm{ht}(z)\le h(z)$ on units, the
[basis tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalGaussianRowTest.lean)
give $s(z)\le 2L_0h(z)$ and $\eta=4QB_0$. The two factors of two
come from summing the two coordinate bounds and paying for the
reverse product inequality.
[CyclicInclusion.index_of_rows](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderRowIndex.lean)
uses $D_0=4B_0$ and $2L_0\le U$. For the lower comparison, the next result
supplies a row pair detecting the height of each unit.

## A finite matrix test for the lower comparison

Choose an $m$ by $d$ matrix $A$ whose rows all occur as real or
imaginary coordinates of the evaluations. A row may occur more than
once. Supply matrices $T,E$ and a scale $S$ such that

$$
 S I = T A + E,\qquad
 |T_{ij}|\le B_1,\qquad |E_{ij}|\le D_1 .
$$

Let $F=d^2D$ be the factor in $h(v)=F\,\mathrm{ht}(v)$. Assume
$m B_1\ge1$ and $m B_1 R F+d D_1\le S$. Applying the identity to
$v$ gives the [height estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalHeightRecovery.lean)

$$
 S\,\mathrm{ht}(v)\le
 m B_1\,\mathrm{ht}(Av)+d D_1\,\mathrm{ht}(v).
$$

Canceling the error and the positive factor $mB_1$ yields
$R h(v)\le\mathrm{ht}(Av)$. A [row attaining this maximum](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlaceCoverage.lean)
supplies a place with $R h(v)\le s_i(v)$. The maximum is taken over
the internal range of rows. The proof uses no externally fixed dimension.

[CyclicInclusion.index_of_matrices](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderMatrixIndex.lean)
therefore replaces the comparison for every unit by tests on the
matrices and the basis. The reconstruction scale $S$ can be chosen
independently of the evaluation denominator $Q$. The cyclic inclusion,
separation and seed hypotheses remain.

## Constructing a unit with small transformed coordinates

Write $H_F(v)=\mathrm{ht}(Fv)$ for an integral $m$ by $d$ matrix
$F$. Suppose that for each basis vector $e_j$ we have
$F L(e_j)=T_j F$, with every entry of $T_j$ bounded by $C$ in
absolute value. Here $L$ is the regular representation.
[Commutativity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBoundedAction.lean)
identifies column $j$ of $F L(v)$ with $T_j Fv$, giving the
[product bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalImageHeightProduct.lean)
$H_F(vy)\le d m C H_F(v)\,\mathrm{ht}(y)$.

The unit construction uses only this last inequality, called
`ImageProduct`. An exact matrix for each multiplication is one way
to establish it.

Balance a nonzero integral $v$ by a unit $u$. Put $b=vu$,
$w=u^{-1}$ and $N=|\det L(b)|$. The
[cleared inverse](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBalancedAdjugate.lean)
$y$ satisfies $by=Ne$ and $\mathrm{ht}(y)\le JN\,\mathrm{ht}(e)$,
where $J$ is the transition bound for balanced elements and $e$ is
the identity. Since [the same factor occurs in $vy=Nw$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalAssociateAdjugate.lean),
we can cancel $N>0$ from the product bound. This gives

$$
 H_F(w)\le d m C J\,\mathrm{ht}(e)\, H_F(v).
$$

For square $F$ with $1\le|\det F|\le H^d$, take the
[short preimage](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalShortPreimage.lean)
with $H_F(v)\le H$. The primitive recursive term
[shortUnit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalShortUnit.lean)
then gives a unit with $H_F(w)\le d^2 C J\,\mathrm{ht}(e)\,H$.
No independent estimate of $N$ is needed.

## Concentrating the evaluation at one place

In dimension $d=2r$, put the selected real and imaginary rows at the
top of the integral matrix $G$. Form $F$ by multiplying all other rows
by $s=X^r$, with $X\ge1$. For $r\ge1$ the
[determinant multiplier](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakMatrix.lean)
is exactly

$$
  (X^r)^{2(r-1)}=(X^{r-1})^d .
$$

Thus if $G$ is nonsingular and its entries have absolute value at most
$L$, the budget for $F$ is $H=dL X^{r-1}$. This calculation allows
$r=1$, when the second block is empty.

To check the product estimate, give each place a pair of rows with
the same weight $t$, either $1$ or $s$. Require that every row belongs
to such a pair. The [two checks](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlaceLayout.lean)
give $t\,s_i(v)\le2H_F(v)$, and for each integral $v$ some pair
satisfies $H_F(v)\le t\,s_i(v)$. The latter pair may depend on $v$.
The reconstruction test above gives $R\,\mathrm{ht}(v)\le2H_F(v)$
[even before extracting a unit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalWeightedRecovery.lean).

Suppose the basis images have size at most $JQ$ and the basis
multiplication errors at most $\Delta$, with $s\Delta\le BQR$.
For $vy$ take a pair containing a maximal coordinate of $F(vy)$.
Use its weight also on $v$, and the ordinary basis bound on $y$.
The error term uses $t\le s$ and the reconstruction estimate for $v$.
This proves [ImageProduct with $C=8(J+B)$](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalWeightedCost.lean).
In particular $\Delta=QB$ is permitted when $R\ge X^r$.
The [resulting unit](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakUnit.lean)
has $H_F(w)\le\mathrm{unitCost}(p,C)\,dL X^{r-1}$.

## A program for the seed columns

Take $L=JQ$ for both the entries of $G$ and the basis evaluations.
Use basis error $QB$ and $R\ge X^r$. Write

$$
 C_0=2dJ\,\mathrm{unitCost}(p,8(J+B)).
$$

The [seed estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakEstimates.lean)
bounds $s_i(w)$ by $C_0 Q X^{r-1}$ at every place. For every other
place both coordinates occur in the second block. Canceling
$X^{r-1}$ gives $X s_i(w)\le C_0 Q$ there.

Supply a term $A(j)$ for the matrix with place $(n-1,j)$ selected.
The [family theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakFamily.lean)
constructs a single term for all $q$ seed units and proves these two
bounds for each column. The last row is selected because each later
row in the orbit product applies the action once. The argument below uses these upper bounds
to recover a lower bound at the selected place.

## Translating the seeds and recovering lower bounds

Choose one real and one imaginary row for each column $j$. Precompose
them with $S^k$ to obtain the rows at $(k,j)$. The
[single-cell product](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakCellPower.lean)
at $(i,j)$ is $E_{ij}=S^{n-1-i}V_j$. Reading it at $(k,l)$ gives
exactly the reading of $V_j$ at $((k+n-1-i)\bmod n,l)$. Only $k=i$
takes the first index back to the last row. Thus the
[two upper bounds](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakOrbit.lean)
hold for the entire array with the original constants.

Write $r=nq$, let $W$ be the product of the array, and fix one place
$m$ with its corresponding cell $E_m$. Use the flat index $m=iq+j$
for place $(i,j)$. Choose a comparison with $Q=cR$, $U=cQ$,
$\eta=QD$ and $c\ge\max(1,C_0,h(e))$. Choose a cell height bound
$A_0\ge1$ with $C_0 Q X^{r-1}\le R A_0$. For this calculation
require $X^r D c A_0^r\le Q$.

The [bounded induction](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlacePrefixTable.lean)
tracks the product $W_k$ of the first $k$ cells, starting at the
identity. With $b=2c+1$ it proves

$$
 h(W_k)\le c A_0^k,\qquad
 X^k s_m(W_k)\le b^k c^2
 \bigl(Q+X\max(k-m,0)s_m(E_m)\bigr).
$$

An [ordinary step](Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/PlacePrefixAway.lean)
uses $X s_m(E_k)\le cQ$. At the
[exceptional step](Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/PlacePrefixSame.lean)
$k=m$ the truncated difference changes from zero to one, so the
evaluation of $E_m$ enters just once. At both kinds of step the
scaled error is at most $Q^2$ by the precision inequality.

At $k=r$, set $A=b^r c^2$. The
[full product bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlaceProductBound.lean)
keeps the evaluation at the distinguished place,

$$
 X^r s_m(W)\le A\bigl(Q+rX s_m(E_m)\bigr).
$$

The [upper estimate on the seed](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalProductDetection.lean)
gives $s_m(W)\le A(1+rc)Q$ at every place and hence
$h(W)\le H=cA(1+rc)$. The
[inverse height estimate](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalInverseHeight.lean)
gives $h(W^{-1})\le I=\mathrm{inverseCost}(p,H)$.

If $X R>C_0 Q$, only $m$ can [detect the height](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakDetector.lean)
of $E_m$. Apply the product estimate for evaluations to
$E_m=W(W^{-1}E_m)$. Since $h(W^{-1}E_m)\le I h(E_m)$, we can
cancel $h(E_m)>0$. For $2DHI\le R$ this gives $Q\le Gs_m(W)$ with
$G=4c^2 I$. Finally $2GA\le X$ lets us absorb the constant term
and deduce $Q X^{r-1}\le 2GAr\,s_m(E_m)$.

## Choosing one precision

For $r=nq\ge2$ the [choice of constants](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakChoice.lean)
is independent of the units and the evaluation matrices. Write
$c=1+h(e)+2J+C_0+T$ and use $A,H,I,G$ above. Set $D=4B$ and
$B\ge1$. In the notation of the preceding section the recovery
scale is $R$, and the final peak tests use the smaller scale $XZ$.

$$
\begin{aligned}
 m &= 1+G+2GAr, & K &= cm,\\
 X &= \mathrm{minimum}(K)+2GA+c^2+1, & Y &= X^{r-2},\\
 A_0 &= c^2 X^{r-1}, &
 H' &= H+X^r+2DHI+X^r D c A_0^r+T,\\
 Z &= (K^2XY+2H')KD, & R &= mXZ,\\
 Q &= KXZ=cR.
\end{aligned}
$$

The optional term $T$ raises both $c$ and $H'$ so the decoder can
require a larger ratio $Q/R=c$ as well as a larger denominator. The [precision proof](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPeakPrecision.lean)
gives $H'\le R,Q$. Using $c$ for the full product lets us choose
$G$ before $K$. Using $K$ for the [final peak tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitPeaks.lean)
absorbs the two losses $G$ and $2GAr$ in the lower bounds.
Both comparisons use exactly the same integral rows.

The [cyclic index theorem](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderEvaluationIndex.lean)
`CyclicInclusion.index_of_evaluations` takes the cyclic inclusion,
separation, fixed inclusion and dimension data, and tests on the
basis, reconstruction and arrangement of the rows. The
[computed family](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPlannedPeaks.lean)
supplies all unit witnesses and peak bounds.

## Computing the evaluation matrix

The [matrix program](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalEvaluationMatrix.lean)
takes the rows of the orbit in order. The real and imaginary parts of
place $(i,j)$ have row numbers $2(iq+j)$ and $2(iq+j)+1$. The
[tests on standard columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalEvaluationMatrixBound.lean)
prove that the resulting square matrix $F$ is integral and has entries
of magnitude at most $JQ$.

A single [recovery test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSquareRecovery.lean)
asks for $SI=TF+E$ with entry bounds $b$ on $T$ and $e$ on $E$, where

$$
 db\ge1,\qquad dbR\,\mathrm{factor}(d,p.D)+de\le S.
$$

In particular $de<S$. To prove [nonsingularity](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRecoveryWeight.lean),
clear denominators in the kernel of $F$. A nonzero integral kernel
column $v$ would satisfy $Ev=Sv$, contradicting the height bound
$S h(v)\le de\,h(v)$.

For each seed, [exchange two pairs of rows](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStackedLayout.lean)
to put the selected place first. This preserves nonsingularity and
the entry bounds. The [resulting index theorem](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderRecoveryIndex.lean)
`CyclicInclusion.index_of_recovery` therefore needs only the row
programs, their basis tests and recovery on $F$ in addition to the
algebraic and numerical hypotheses. There are no layout witnesses
left to choose.

## Using a fixed pairing for recovery

Let $\tau$ be a nonzero rational functional on the upper field,
written as a row. Define $N_{ij}=\tau(e_i e_j)$ on the standard
basis. Applying $N$ to a column $v$ gives the
[transpose of the functional](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFunctionalApplication.lean)
$x\mapsto\tau(vx)$. If $v$ is nonzero then multiplication by $v$
is invertible, so this functional cannot vanish. Thus
[$N$ is nonsingular](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFunctionalNonsingular.lean).

Write $P=N^{-1}$ and bound its entries by the positive integer
$C=1+\mathrm{height}(P)$. Suppose $YF+E_0=Q^2 N$ with entries of
$Y$ bounded by $LQ$ and of $E_0$ by $QZ_0$, where $L\ge1$.
The [factored recovery proof](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalFactoredRecovery.lean)
uses $T=PY$, $E=PE_0$, $S=Q^2$. Multiplication gives the required
identity. To meet the size condition it suffices that

$$
 c\ge d^2 C\bigl(L\,\mathrm{factor}(d,p.D)+Z_0\bigr).
$$

The [choice of threshold](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPairingRecovery.lean)
imposes this before computing $Q$. The
[functional criterion for the cyclic index](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderFunctionalIndex.lean)
allows an arbitrary nonzero $\tau$. The dual matrix $Y$ and its
error estimate remain inputs.

## Recovering the pairing from a sum of real rows

Write $d=2r$. Stack the real and imaginary parts $u_a,v_a$ of the
$r$ evaluations as consecutive rows of $G$. Let $b$ select the even
rows and $Y=G^\mathsf{T}\operatorname{diag}(1,-1,\dots,1,-1)$.
Then $Y$ inherits the entry bound $JQ$ from $G$. Put
$\sigma=bG=\sum_a u_a$. It suffices to control one row,

$$
  |Q\tau-\sigma|\le F
$$

entrywise. To see this, write $N(\rho)_{ij}=\rho(e_i e_j)$.
By [linearity](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalFunctionalLinearity.lean),

$$
 Q^2 N(\tau)-YG
 = Q N(Q\tau-\sigma) + \bigl(Q N(\sigma)-YG\bigr).
$$

The first term costs at most $QdFD$ per entry when multiplication
by each $e_i$ has entries bounded by $D$. For the second term the
[contribution of a pair](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalPairDefect.lean) is

$$
 Q u_a(e_i e_j)-u_a(e_i)u_a(e_j)+v_a(e_i)v_a(e_j).
$$

This is the real part of the Gaussian multiplication error already
bounded by $QB$ in the basis tests. [Summing over pairs](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalStackedDefect.lean)
costs $rQB$, giving $Z_0=dFD+rB$. The
[real row criterion](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderRealIndex.lean)
`CyclicInclusion.index_of_real_sum` uses these constants to choose
the precision before testing the rows. The proof constructs both the
dual and the error matrix.

## Reducing to the original rows

The [base row criterion](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderBaseIndex.lean)
`CyclicInclusion.index_of_base_rows` only tests the first block
of $m$ places. Write $S'$ for the action on the enlarged upper
basis. For each $i<n$ the translated rows are obtained by multiplying
the original rows on the right by $(S')^i$. Let $D_*$ be $d$ times
[one plus the maximum height](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalShiftedHeight.lean)
of $(S')^i e_j$ over $i<n$ and $j<d$. If the original tests use
$JQ$ and $QB$, the
[translated tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalShiftedTest.lean)
use $J'Q$ and $QB'$ with $J'=2JD_*$ and $B'=2BD_*^2$.

Let $R$ be the sum of the real rows in the first block, $h$ the
lower degree, $B_0$ the upper basis numerator and $c_0$ its
denominator. With the original projection $P$ and inclusion $I$, put

$$
 A=\sum_{i<n}(S')^i,\qquad W=P B_0 A,\qquad K=B_0^{-1} I.
$$

The [two block inductions](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitRealSum.lean)
give $bG=RA$. The [relative trace](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRelativeTrace.lean)
satisfies $KW=A$ and maps the upper unit to $nc_0$ times the lower
unit. Take a lower functional $\beta$ nonzero on that unit. Then
$\tau=\beta W$ is nonzero, and

$$
 Q\tau-bG=(Q\beta-RK)W.
$$

Thus an entry bound $H$ on the **lower** row $Q\beta-RK$ supplies
$F=hH(1+\mathrm{height}(W))$ for the previous test. The constants
$D_*,J',B',F$ are fixed before choosing $Q$. The remaining
approximation concerns the original rows and the lower functional.

## The real cyclotomic trace at one precision

Let $L\ge 3$ be the conductor, $m=\varphi(L)/2$, and $a_i$ the
increasing list of unit residues. The
[rank identity](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ReducedResidueRank.lean)
counts the units in the suffix starting at $L-a_i$ by reflecting
it onto $1,\ldots,a_i$. Hence
[$a_{2m-1-i}=L-a_i$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/ReducedResidueReflection.lean).
This works for a variable conductor inside iPRA.

Write $S_k$ for the sum of the first $m$ samples of the powers
$\zeta_L^{ka_i}$ at precision $p$ and $c_L(k)$ for the signed
integer Ramanujan sum. At the original full trace precision
$p\ge\mathrm{phase}(L,t)$, the
[real trace estimate](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/RealTrace.lean)
gives

$$
  |2\operatorname{Re} S_k-c_L(k)|\le (mC+1)/2^t,
$$

where $C$ is `conjugateBudget`. The
[reversed second block](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ConjugateBlock.lean)
costs $mC/2^t$, even for $k=0$. The remaining $1/2^t$ comes from
the [full trace](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ObservedTrace.lean).
Its [Möbius expansion](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/Mobius.lean)
uses [finite Fubini](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/GaussianRationalFubini.lean)
to sum first over residues for each divisor.
This exchange is exact.

For $Q\ge 1$, take $t$ to be the binary length bound for
$(mC+1)Q$. Then
[`Ramanujan.real_trace_at`](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/RealPrecision.lean)
gives error at most $1/Q$ simultaneously for every $k$ at any
$p\ge\mathrm{realPrecision}(L,Q)$. The arithmetic target at
$k=0$ is [exactly the degree](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/Degree.lean).
To apply this to $Q\beta-RK$, we still need to relate the actual
rows restricted along $K$ to these samples, including the change
of basis, denominator and rounding errors.

## From primitive powers to the cyclic index

For the power basis starting at the unit, use the
[trace row](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceRow.lean)
$\beta_k=c_L(k)/(2c_0)$, where $c_0$ is the upper basis denominator.
Its first coordinate is $\varphi(L)/(2c_0)$, so it
[detects the unit](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceLive.lean).
Write $w_{jk}$ for the real coordinate of the sample of
$\zeta_L^{k a_j}$ and $U_j$ for the original integral real row.
Assume the following scalar estimate for $j<m$ and $k<h$ at a
common precision $p\ge\mathrm{realPrecision}(L,Q)$.

$$
   |Q w_{jk}-c_0(U_j K)_k|\le E.
$$

The [running sum estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/RationalIdentities/RationalRunningError.lean)
works even when a matrix operation changes the code of a rational
total. It gives error at most $mE$ after
[adding the first block](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrbitObservation.lean).
The [scaled trace estimate](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ScaledTrace.lean)
bounds $|Q(c_L(k)-2\sum_{j<m} w_{jk})|$ by one. Adding the
errors and using $2c_0\ge1$ now gives the
[required entry bound](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/TraceObservation.lean)

$$
   |(Q\beta-RK)_k|\le 1+2mE.
$$

The [cyclic index theorem for these samples](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderTraceIndex.lean)
`CyclicInclusion.index_of_observations` uses $H=1+2mE$ to choose
$Q$ internally. The hypothesis `TraceSamples` asks for the original
rows at every sufficiently large $Q$, with fixed $J,B,E$. The
Gaussian basis tests and the displayed scalar estimate must hold
for the same rows. This criterion still requires the arithmetic
hypotheses on the extension and the separating coefficients.

## Rounding after the basis change

Let $D/c_0$ be the upper basis change and $K=D^{-1}I$ for the
original inclusion $I$. Take rational real and imaginary evaluation
rows on the original upper basis. For the real row $X_j$ assume
$(X_j I)_k=w_{jk}$ as rational values. At scale $Q$, form $U_j$
by [rounding each entry](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMatrixRounding.lean)
of $Q X_j D/c_0$ to an integer. Round the imaginary row in the same way.
The [signed rounding estimate](Lean/IPRADerivations/Analysis/RationalArithmetic/Grids/RationalIntegerRounding.lean)
bounds the entries of $Q X_j D-c_0 U_j$ by $c_0/2$.
Using the looser bound $c_0$ and $DK=I$ gives

$$
   |Q w_{jk}-c_0(U_j K)_k|
      \le d\,c_0(1+\mathrm{height}(K)) = E.
$$

The [restriction proof](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrderRestriction.lean)
uses the same $E$ for every scale and precision. Thus
`CyclicInclusion.index_of_original` in the
[original sample criterion](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderOriginalIndex.lean)
requires only exact agreement on the lower powers before rounding
and the [size and multiplication tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalRoundedPlace.lean)
after rounding, in addition to the arithmetic hypotheses.

## Testing the original rational samples

The [sample criterion](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderSampleIndex.lean)
`CyclicInclusion.index_of_samples` derives both rounded tests from
estimates on the rational samples alone. At every sufficiently large
$Q$, choose the rows $R,S$ of real and imaginary coordinates at a common
precision meeting the trace requirement. The real row must still agree
with the prescribed lower powers. Write $z=R+iS$ and let $e_i$ denote
the original basis elements. The additional
[sample bounds](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalSampleBounds.lean)
are the following, separately for each coordinate.

- Each $z(e_i)$ has absolute real and imaginary parts at most $A$.
- Each $Q(z(e_i e_j)-z(e_i)z(e_j))$ has absolute real and imaginary
  parts at most $H$.

Both $A$ and $H$ must be fixed before $Q$ is chosen. The argument uses
three steps.

1. Write $L_0=D/c_0$ and $J_0=1+\mathrm{height}(L_0)$. For each
   coordinate the [error matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalComplexFormError.lean)
   transforms as $M\mapsto L_0^{\mathsf T}M L_0$. This gives
   [bounds on the enlarged basis](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBasisMapSamples.lean)
   $A'=d A J_0$ and $H'=d^2 J_0^2 H$.
2. Each rounded coordinate differs from the scaled coordinate by at most
   one. For two coordinates $x,y$ with rounded values $u,v$, expand
   $(Qx)(Qy)-uv=(Qx-u)(Qy)+u(Qy-v)$.
   With $D'$ the multiplication table bound in the enlarged basis,
   the [rounded residual](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalRoundedProduct.lean)
   in each coordinate is bounded by $Q Z$ where
   $Z=H'+d D'+2(2A'+1)$.
3. The [integer coordinate identities](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalResidualCoordinates.lean)
   identify these residuals with the two signed components in the
   Gaussian tests. Adding absolute values and allowing positive
   constants gives the [row test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalOrderSampleTest.lean)
   with size bound $(1+2(A'+1))Q$ and product bound $Q(1+2Z)$.

## Sampling a power basis

Fix a positive conductor $P$ and an error denominator $Q\ge1$.
For $h=\varphi(P)$ and $j<h$, write $O_j(G)$ for the observation of a
column of $h$ rational coefficients at primitive label $j$. The column
stores coefficients from highest to lowest power. The
[column evaluation identity](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/SampledPowerColumn.lean)
reads it in the opposite order to pair it with the basis $1,X,\ldots,X^{h-1}$.
For the column $B_b$ of $X^b$ this recovers the prescribed sample
$\lambda_{jb}$ exactly. Write $G\star H$ for the product reduced
modulo $\Phi_P$.

Consider the formal relation $Y^N=A$ with $N\ge1$ and $A$ a fixed
base column. Choose a [Gaussian rational root approximation](Lean/IPRADerivations/Analysis/Polynomials/RootFinding/Descent/Monic/GaussianApproximateNthRoot.lean)
$w_j$ with $|w_j^N-O_j(A)|\le 1/Q$. Define the sample of $Y^u X^b$
to be $w_j^u\lambda_{jb}$ for $u<N$. The coefficient bound
$M$ computed by `radius P A` bounds $|O_j(A)|$ uniformly. Hence
$|w_j|\le M+2$. The [power bound](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/ObservedRadical.lean)
uses $B=(M+2)^N$ for all the required powers. With $C$ the common
bound for $\lambda_{jb}$, the samples are bounded by $BC$.

Set $D=B_b\star B_c$. The [common precision](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicProductClock.lean)
covers the reductions for both $D$ and $A\star D$ for every $b,c<h$.
For two samples with exponents $u,v<N$ and indices $b,c<h$, the
[product estimates](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/ObservedRadicalProduct.lean)
give error at most $B(C^2+M+1)/Q$ against the following values.

| Exponent sum | Comparison value |
| --- | --- |
| $u+v<N$ | $w_j^{u+v}O_j(D)$ |
| $u+v=N+s$, $s<N$ | $w_j^s O_j(A\star D)$ |

In the second case the three contributions before scaling are the
root error times $C^2$, the first reduction error times $M$, and
the second reduction error. The [block calculation](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/BlockPowerObservation.lean)
connects such a comparison value to the actual matrix product when
its column has the indicated block form. The formal relation by itself
does not imply the algebra is a field.

## From products to the cyclic index

The [structure table](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalStructureTable.lean)
builds each multiplication matrix one column at a time. For basis indices
$i,k<N h$, divide both indices by $h$. The quotients give $u,v$ and
the remainders give $b,c$. The [product program](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRadicalMultiplication.lean)
inserts $D$ into block $u+v$ below the degree and $A\star D$ into
block $u+v-N$ otherwise. For the lower table take $N=1$, so every
product stays in block zero.

The [sample construction](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/MaximalOrderRadicalSamples.lean)
gives the two rational rows for every positive scale. The first block
recovers the lower samples exactly. Applying the [cyclic index criterion](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/RadicalOrderProgram.lean),
`CyclicInclusion.index_of_computed_radical` gives the lower bound $N$
on the quotient cardinality for conductor at least three. It assumes
a cyclic inclusion for these orders, separation in the enlarged order
and a generator fixing the original first block.

## Algebra of the computed tables

For $h=\varphi(P)$ write $M(G)$ for the
[coefficient operator](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/RationalPowerColumnAction.lean)
of multiplication by $G$ modulo $\Phi_P$. These operators commute.
Let $I_u$ include block $u$ and let $E_i$ be multiplication by the
basis monomial $Y^s X^b$ with $i=sh+b$. If $s+u=qN+r$ with $r<N$,
the [action on a block](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRadicalShift.lean) is

$$E_i I_u=I_r M(A)^q M(B_b).$$

For two successive shifts,
[uniqueness of division with remainder](Lean/IPRADerivations/Core/DoubleCarry.lean)
gives the same last block and the same sum of the two quotients in
either order. Thus the [full matrices commute](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalBlockShiftCommutation.lean).
The first basis vector is a right unit. Together these facts give
[associativity and both unit laws](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRadicalAlgebra.lean)
for every positive $P,N$, including reducible cases.

For an integral column $A$, the
[structure constants](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRadicalIntegral.lean)
are integral as well. The [order criteria](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/RadicalIntegralOrder.lean)
then require the field property. For each regular representation
matrix this means proving that it is zero or has nonzero determinant.

## Comparing the base table with a known field

The [power-basis calculation](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBasePowers.lean)
gives $E_i e_j=e_{i+j}$ when $i+j<h=\varphi(P)$. If $h>1$, the
[last column](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBaseLastColumn.lean)
$w=E_1 e_{h-1}$ has the coefficients of $X^h$ reduced modulo $\Phi_P$.

Suppose a known field of dimension $h$ contains a multiplication
operator $T$. From a starting vector $v$ form the
[Krylov matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKrylovMatrix.lean)
$J=[v,Tv,\ldots,T^{h-1}v]$. The identity $T^h v=Jw$ gives
$TJ=JE_1$ by [checking the last column](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalKrylovTransport.lean).
Taking powers yields $JE_i=T^iJ$ for every $i<h$.

Write $R(x)$ for multiplication by $x$ in the base table and $S(y)$
for multiplication in the known field. The
[scaled identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPowerTransport.lean)
is $S(Je_0)J R(x)=S(Jx)J$. It allows arbitrary $v$.
Assume $J$ is invertible. If $S(Jx)=0$, evaluation on the field unit
gives $Jx=0$, hence $x=0$. If $S(Jx)$ has nonzero determinant, the
right side does too, so $R(x)$ has nonzero determinant. Thus
[`base_field_of_lastPower`](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBaseField.lean)
requires the last-column identity and nonsingularity of $J$ for
the chosen comparison. The same file proves the field property
directly in dimension one.

### A single split prime suffices

Fix $T,v,w$ before choosing $q$. Take a prime $q=1+bP$ larger
than the [numerator bound](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalLargePrimeEquality.lean)
for $T^h v-Jw$. Suppose $H$ is a split table for $T$ at $q$ with
each unit row normalized to take value one on $v$. If these rows
give the same value modulo $q$ on both columns, the
[row inverse](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiRowDetection.lean)
gives agreement on each coordinate. The bound then forces
$T^h v=Jw$ over the rationals.

It follows that $HJ$ is itself a
[normalized split table](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiSplitTransport.lean)
for $E_1$ with starting vector $e_0$. A left inverse of $HJ$,
multiplied on the right by $H$, gives a
[left inverse of $J$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiTransportInverse.lean).
Thus [the split-row test](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBaseComparison.lean)
also supplies nonsingularity.

### The field law for factored conductors

Write $P$ for the conductor and $h=\varphi(P)$. At a generated
model point the [factor construction](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalConductorField.lean)
provides a trace order with a generator $T$ and a starting vector
$v$. They work at every prime. This uniformity lets us compute the
numerator bound before we choose a prime.

For a prime $q=1+bP$, let $g$ generate the nonzero residues modulo
$q$. Each unit label $u$ gives a primitive $P$th root $W=g^{bu}$ modulo $q$. Its normalized eigenrow
[reads the columns of $J$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/JacobiKrylovReading.lean)
as $1,W,\ldots,W^{h-1}$. When $h>1$, the
[Ramanujan reconstruction](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/ReductionPower.lean)
of the reduced column $w$ gives
[$\sum_{i<h}w_iW^i=W^h$ modulo $q$](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicRootReadings.lean).
This is exactly the unit-row test for $T^hv=Jw$.

Here is how to [choose $q$ above a bound $F$](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/SplittingPrime.lean).
Take a sufficiently large multiple $B$ of $P F!$, set $M=B^P-1$
and form $S=\sum_{i<P}c_P(i)B^i$ using the Ramanujan sums $c_P$.
Write $S=S_+-S_-$ using natural sums. Both are less than $M$ and
their difference modulo $B$ is $\varphi(P)$, so $M$ does not divide $S$. For every proper
positive divisor $e$ of $P$, [grouping exponents modulo $e$](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/PeriodicPowers.lean)
shows that $B^e-1$ divides $S$.

Choose a [prime factor](Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/PrimitiveDivisor.lean)
$q$ of $M/\gcd(M,M+S)$. It cannot divide $B$, so $q>F$ and
$q\nmid P$. If $B$ had proper order $e$ modulo $q$, the gcd would
contain $B^e-1$. Thus $q$ would divide the geometric quotient
$M/(B^e-1)$, which is congruent to $P/e$ modulo $q$. This
contradicts $q\nmid P$. Hence the order is $P$, and $P\mid q-1$.

The [comparison theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicFieldFamily.lean)
now gives the field law, with a separate rank-one argument.
Both [the field](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicConductorField.lean)
and [the integral order](Lean/IPRADerivations/AnalyticNumberTheory/HarmonicSums/PrimeReciprocals/CyclotomicConductorOrder.lean)
are established at generated points for a descending odd prime chain
or a conductor with the additional binary factor. This uses the given
finite factor construction. The exponents may vary with the point.

### Primitive roots acting on the base

Suppose $h=\varphi(P)>1$ and put $C=E_1$. The [same comparison](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBasePeriod.lean)
transfers $T^P=I$ to $C^P=I$, and it transports normalized rows
at every split prime. To test a return $C^j=I$, use the row at
label one. It reads $W^j=1$ for a primitive root of order $P$,
so $P\mid j$. This [order test](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicBaseOrder.lean)
quantifies over $j$ inside iPRA.

For $N\mid P$ the [matrix $U=C^{P/N}$](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicPrimitiveAction.lean)
therefore has order $N$. It is integral and acts by multiplication in
the base field. If $0<j<N$, then $U^j-I$ represents multiplication
by a nonzero element, so its determinant is nonzero. The
[conductor theorem](Lean/IPRADerivations/Analysis/Polynomials/SpecialPolynomials/Cyclotomic/CyclotomicConductorAction.lean)
packages these properties at the generated point. They apply to the
base blocks of the proposed action on the radical extension.

### A field test using a larger ambient field

Let $R(x)$ denote multiplication in a candidate commutative algebra
of dimension $d$, and $S(y)$ multiplication in a field of dimension
$r$. Suppose an $r\times d$ matrix $J$ has a left inverse $L$ and
$K R(x)=S(Jx)J$ holds for every $x$. The matrix $K$ need not equal
$J$. If $S(Jx)=0$, evaluation on the unit gives $Jx=0$, hence $x=0$.
Otherwise $L S(Jx)^{-1} K$ is a left inverse of $R(x)$.
This proves [the field test](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalSubfieldCriterion.lean).
A [computed left inverse](Lean/IPRADerivations/Analysis/LinearAlgebra/Local/RationalInjectiveRetraction.lean)
is available once the kernel of $J$ is trivial. For the radical
table the embedding and multiplication identity still need proof.

## Lean work remaining

1. Prove the field property for the radical table. Assemble the
   cyclic action from the base blocks and verify the fixed-axis hypotheses
   or supply the more general fixed-element laws. Supply integral
   separating coefficients.
   Construct the residue character and prove
   its principal norm law.
2. Verify splitting, the class and character tests on selected
   factors, the multiplicities and the treatment of exceptional
   primes. For larger indices, justify the required norm class
   without assuming equality of indices for every contraction.
3. Supply the arithmetic witnesses for the graph and the extra
   point.
