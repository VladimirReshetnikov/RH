# A finite count for the ordinary RH character estimate

[SpreadSplit.normalized_mass](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitNormalizedMass.lean)
proves the factor of two for the normalized split phase in iPRA
whenever $p$ is prime and $2s≤p-1$. The proof uses finite sums,
prime-field arithmetic and counts of ordered bases.

The [original character bound](../../grh/Lean/grh/src/New/Spanning/Unfolding/Moments.lean)
is `sum_norm_reducedCharMean_sq_le`. We treat each level prime
separately. The [ordinary RH application](GRH-CLAIMS.md#remaining-work-for-ordinary-rh)
still requires the identification of the actual reductions and
the projected characters.

## The finite problem

Fix a prime $p$, a positive flag length $r$ and an integer $k≥0$. Put
$n=2r+1+k$. Use the ordered blocks

$$
e_1,\ldots,e_r,\quad M=\langle z\rangle\oplus K,\quad f_1,\ldots,f_r
$$

of dimensions $1,\ldots,1,k+1,1,\ldots,1$, with $\dim K=k$.
In the split form the last $r$ vectors are in reverse order relative
to the dual basis. Let $W$ be the strictly block upper triangular
matrices and $a=\dim W=2r(r+k)+r$. The sum of the two
triangles, the corner and the two rectangles is
$r(r-1)+r^2+2r(k+1)=2r(r+k)+r$.

Let $L$ be the functional on $W$ specified by a chain of nonzero
coefficients on the consecutive steps of

$$
e_1,\ldots,e_r,z,f_1,\ldots,f_r.
$$

This means that $L(A)$ is a linear combination of the corresponding
entries just above the diagonal of the chain. All coefficients on entries
through $K$ are zero. The end of the first half and start of the second
half must use a vector and covector with **nonzero pairing**. This allows
the displayed choice of $z$ and $K$ after rescaling. The condition needs
checking when splitting the original unitary character at a level prime.

Use $s$ split places with this shape, allowing different coefficients,
and write $V=W^s$, $G=\mathrm{GL}_n(\mathbf F_p)^s$ and $L$ for the
sum of the local functionals. Assume $2s≤p-1$. Extend the function on
$1+V$ given by the additive character of $L$ by zero to $G$. Its class
mean is unchanged by averaging over scalar multiples of $L$, since a
block-scalar diagonal conjugation scales each first off-diagonal block
by the same prescribed nonzero scalar. Hence we use

$$
P(u)=\frac{p\,[u=0]-1}{p-1},\qquad
F(1+A)=[A\in V]P(L(A)).
$$

The [scalar table calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadClassTableTrace.lean)
works with any trace table having value one at zero and zero total.
Write $F^\natural$ for the mean over conjugations.

## Change the order of counting

On all $s$-tuples of matrices put $\langle X,A\rangle=\sum_j\mathrm{tr}(X_j A_j)$.
Extend $F$ by zero on singular tuples as well.
Let $H$ consist of the $X$ whose restriction to $V$ under this pairing
is $L$. Thus certain lower entries are prescribed and all remaining
entries are free. For any $B$,

$$
F(1+B)=\frac{1}{|H|}\sum_{X\in H} P(\langle X,B\rangle).
$$

For $B\in V$ this follows from the definition. Otherwise varying one
free entry of $X$ permutes all residues of the pairing and gives zero.
Use [the scalar identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadDualProduct.lean)

$$
(p-1)P(u)P(v)=\sum_{t\ne0} P(tu-v).
$$

For $u=0$ all terms agree. For $u\ne0$ the full sum over $t$ vanishes,
and the omitted term is $P(v)$. Expand the squared class mean as the
average of the correlations between $F$ and its conjugates, restrict
the first factor to $1+V$, and apply the two identities. This gives

$$
\sum_{h\in G}|F^\natural(h)|^2 =
\frac{|V|}{|G|}\,
\mathbf E_{X\in H,\ t\ne0}
\#\{g\in G\mid g^{-1} X g\in tH\}.
$$

Indeed the sum over $A\in V$ is the sum of $P$ on a linear functional.
It vanishes unless the functional is zero, in which case it equals
$|V|$. One nonzero coordinate suffices to witness the cancellation.
The same scalar $t$ is used at every place.

## Count admissible bases at one place

Fix $X$ and $t$ at one place. A basis is admissible if the matrix of
$X$ in that basis belongs to $tH$ at the place. Associate to a basis its
first vector $v$ and its last dual covector $w$. For $0≤j<2r$,

$$
w X^j v=0,\qquad w X^{2r} v=c\ne0,
$$

where $c$ is the product of the $2r$ scaled chain coefficients. In
each application of $X$ the block level increases by at most one, so
only the full chain contributes at the last step. Consequently
$v,Xv,\ldots,X^{2r}v$ are independent. In a dependence, apply
$w X^{2r-j}$ with $j$ the greatest nonzero index. The leading
coefficient times $c$ would vanish.

There are at most $p^n$ choices for $v$. For fixed $v$ there are
at most $p^k$ choices for $w$. For a proof by injection, if the fibre
is nonempty choose one $w_0$ in it and map

$$
(w,b_0,\ldots,b_{2r})\longmapsto
w+\sum_{i=0}^{2r} b_i w_0 X^i .
$$

Evaluating two equal outputs on $X^j v$, in increasing order of $j$,
recovers $b_{2r},\ldots,b_0$, then $w$. Hence the size of the fibre
times $p^{2r+1}$ is at most $p^n$.

The [covector bound](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovCount.lean)
`SpreadKrylov.count` is checked in iPRA. In dimension $L+1+k$ it
bounds the size of a labelled family by $p^k$. The hypotheses require
distinct covectors modulo $p$ at distinct list positions, common evaluations
of the covectors, and the prescribed pairings between the probe rows
and test vectors. The [injection](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovInject.lean)
uses the probe rows in reverse order. For the application above take
$L=2r$. The [basis version](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovBases.lean)
`SpreadKrylov.count_bases` now derives the bound from the matrix
conditions. Write $U$ for the coordinate reader (the inverse basis
matrix) and $Y$ for the matrix of $X$ in this basis. The
[coordinate calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovCoordinates.lean)
uses $UX=YU$ and a starting vector with coordinates $(1,0,\ldots,0)$.
Number the chain from $0$ to $L$, placing the extra $K$ coordinates
at level $r$. The [cut condition](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovCut.lean)
requires that from levels $≤j$ to levels $>j$ the only possible
entry of $Y$ is the chain entry in row $j+1$, column $j$.
The proof uses a common orbit, its coordinates in each basis, and
the reverse row recurrence for a reference basis. It computes the
moments internally. For the normalized chain, the construction
below supplies the matrices, orbit tables and enumeration.

### Count bases with both endpoints fixed

Fix $v,w$ and choose one reference basis in this fibre if nonempty.
Use the following $n$ test vectors, the same for every basis in the
fibre.

* Take $q_j=X^j v$ for $0≤j≤2r$.
* Take the $k$ vectors $b$ belonging to $K$ in the reference basis.

These vectors form a basis. In reference coordinates, $q_j$ has
the prescribed nonzero product on chain coordinate $j$ and zero
on the rest of that level and all higher levels. In order of levels
the test matrix is triangular with units on the diagonal. In any
admissible basis each $Uq_j$ has precisely the same restrictions.
Record only the earlier levels. This takes $j$ scalars, plus $k$
more if $j>r$.

For each auxiliary vector $b$, the values $wX^j b$ vanish for
$0≤j≤r$. Indeed in the reference basis $b$ has level $r$ and
cannot reach level $r+1$ in the first step. Its subsequent steps
increase the level by at most one. These same zero values constrain
$Ub$ in every basis because the last dual row is fixed.

To recover the forced zeros directly, write $u_j=UX^j b$.
The coordinate $2r$ vanishes for $0≤j≤r$. Descend from $t=2r-1$
to $t=r$. If $0≤j≤t-r$, all coordinates above level $t$ of
$u_j$ vanish by induction. The chain coordinate $t+1$ of
$u_{j+1}=Yu_j$ is therefore the unit chain entry times coordinate
$t$ of $u_j$. The former vanishes by the previous step of the
descent, so the latter vanishes too. This includes $t=r$ since
the cut at $r$ has no entry from $K$ into the next level.
Consequently $Ub$ needs only $r+k$ scalars.

The [auxiliary vector calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovAuxiliary.lean)
`SpreadKrylov.auxiliary` is checked in iPRA. It uses a single orbit
and its coordinates in both bases. The
[forward calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovSilent.lean)
uses only support through level $r$ and vanishing of the chain
coordinate there at time zero in the reference basis. The
[descending induction](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovWedge.lean)
works for $L=r+R$ with any $R$, provided each level above $r$
has just its chain coordinate and the chain entries are units.

**Checked fixed-endpoint count.** [`SpreadKrylov.count_fixed`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovFixedCount.lean)
bounds a list of distinct relative coordinate matrices modulo $p$ by
$p^{a+k^2}$. The common reference frame supplies $X$, its orbit
columns, the levels and unit chain coefficients. Each member supplies
$U,Y$ with $UX=YU$, the coordinates of the orbit starting at the first
chain vector, the same levels and the same chain coefficients modulo
$p$. Its last row must vanish off the last chain position. These
hypotheses even allow singular readers and composite $p≥2$.

The proof [descends directly through the matrix equation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovVanishing.lean).
For $t$ from $L$ down to $r$, the chain rows $t$ through $L$ of $U$
vanish on every column $j$ of level at most $t$ except $j=t$.
At $L$ this follows from the last row. For the induction step the
column $X e_j$ lies at levels at most $t$ by the cut condition.
Row $t+1$ of $U$ kills these levels. In $(YU)_{t+1,j}$ all entries
of $U$ above level $t$ vanish by induction, so only the term
$Y_{t+1,t}U_{t,j}$ can survive. The chain coefficient is a unit.
Thus $U_{t,j}=0$ as required. The case $t=r$ gives the omitted
block for all $k$ auxiliary columns at once.

The [record](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovRecord.lean)
packs exactly

$$
r(2r+1)+k(2r+k) = a+k^2
$$

residues. [Pairing columns](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovFold.lean)
of lengths $j$ and $2r+1-j$ for $1≤j≤r$ gives the first rectangle.
[Each extra coordinate](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovPanel.lean)
contributes $r$ early entries of its column of $U$, its values
at the $r$ late orbit columns and $k$ extra entries of its column
of $U$. Equal records give equal orbit columns and complementary
columns. [Row recovery](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovUnique.lean)
uses the leading units successively, so the two coordinate readers
agree everywhere. Bounded pigeonhole proves the count.

### Count the entire list

The [joint injection](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovJointInject.lean)
pairs the short record with the displaced covector. When the first
vector is fixed, the [resulting bound](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovJointCount.lean)
is $p^{k+a+k^2}$. The list may contain the same last covector many
times. The short record distinguishes its occurrences.

For a variable first vector, prepend its word. A collision identifies
the common orbit data, so the triangular probe argument recovers
the last covector and the $L+1$ probe digits. Use the last covector
word to select the same reference frame for both relative matrices.
The short record recovers that matrix, and pairwise separation in
the fibre identifies the original list index. Thus a list of length
$B$ satisfies

$$
p^{L+1} B ≤ p^n p^n p^{a+k^2}, \qquad p^a B ≤ p^{n^2}.
$$

[**`SpreadKrylov.count_matrices`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovPlaceMatrices.lean)
proves the latter inequality in iPRA. It uses the following data.

* The first-vector word indexes the original orbit, the reference
  for the probes and its reverse row recurrence. The actual matrices
  give the observations and have the prescribed chain product.
* Each endpoint pair indexes a reference frame for relative
  coordinates. The relative matrices have to satisfy the hypotheses
  of `count_fixed`. In particular they must have the individual chain
  coefficients of this frame modulo $p$.
* Within each endpoint pair, equality of relative matrices modulo $p$
  must imply equality of indices. It suffices to establish this for
  the actual list. The first and last labels need not be unique.

## Recover the bound

[**`SpreadKrylov.count_places`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovPlaces.lean)
multiplies the local estimates for lists of lengths $B_j$, giving
$p^{sa}\prod_j B_j ≤ p^{sn^2}$. For a global count $H$ at fixed
$X,t$, the theorem `level_bound` gives $|V|H ≤ 2|G|$ assuming
$H ≤ \prod_j B_j$, the local hypotheses above, $2s≤p-1$ and the
following two inequalities for a count $D$ of bad tuples.

$$
p^{sn^2} ≤ |G|+D, \qquad (p-1)D ≤ s p^{sn^2}.
$$

[**`SpreadSingular.count`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCount.lean)
proves the second inequality for a list of distinct tuples. For each
tuple, supply a place with a kernel vector whose first nonzero entry
modulo $p$ equals one. No uniqueness of the place or vector is needed.

Pair the tuple with a free digit $0 ≤ a < p-1$. At the designated
place, replace the first unit of the kernel vector by $a+1$. Store
this vector instead of the column at that position. Its first nonzero
entry identifies the omitted column and recovers $a$. Restore the
unit and use the [kernel equation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularKernel.lean)
in each row to recover the missing entry. The other matrices are
unchanged. Recording the designated place costs the factor $s$.
This injection works for every $p ≥ 2$, since a normalized pivot
needs no division. When $s=0$, the list is necessarily empty.

[**`SpreadSingular.level_of_badList`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularLevel.lean)
combines this with the product bound and the first inequality.

[**`SpreadSingular.level_of_filter`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularFilter.lean)
also discharges the covering inequality when the two lists are
computed by a test and its complement. The ambient words below
$p^{sn^2}$ each contain $s$ matrix digits in base $p^{n^2}$. The
[entry comparison](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularWords.lean)
shows that the matrices determine their word. Selecting the words
where the test is nonzero thus gives a list of distinct tuples.
If each selected tuple supplies a normalized kernel vector at one
place and $2s ≤ p-1$, at least half the words have test value zero.

## Which tuples survive the test?

[**`SpreadSingular.volume_bound`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularDetection.lean)
uses a concrete bounded search. It rejects a word if some matrix
has a kernel vector whose first nonzero digit is one. The search
itself returns the place and vector used in the injection. For
$p≥2$ and $2s≤p-1$ it gives

$$
p^{sn^2} ≤ 2\,\mathrm{survivors}(p,n,s).
$$

At a prime, [**`SpreadSingular.criterion`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularCriterion.lean)
shows that a word passes exactly when every kernel is trivial.
Here primality matters because normalizing a nonzero vector uses
the inverse of its first nonzero digit.

To [compute an inverse image](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularPreimage.lean)
under a surviving matrix, prepend the desired target to the list
of images of the $p^n$ vector words. Two of the $p^n+1$ entries
agree. Injectivity rules out a collision between two images, so
the later index gives the desired preimage. The
[permutation laws](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularPermutation.lean)
include both inverse identities on the vector words.

Finally, [**`enumerate` and `locate_tuple`**](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularEnumeration.lean)
show that selection and rank are inverse maps between the survivor
indices and all bounded tuples acting by permutations at each place.
Thus the count in the volume bound uses exactly these tuples.

## From the tuple list to the level test

[Multiplication](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularProduct.lean)
acts on each column of the right operand. The
[composition law](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularComposition.lean)
uses the finite adjoint identity to exchange the two sums.
To [compute the inverse tuple](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularReciprocal.lean),
use the preimages of the coordinate vectors as columns.
Both inverse products are the identity.

The first row of a projection is reserved for the identity.
Let $A$ be the first tuple in the filtered list. The
[group enumeration](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularOrigin.lean)
sends the tuple $B$ at each index to $BA^{-1}$ and recovers the
index of $C$ by ranking $CA$. The list size is unchanged and
index zero now represents the identity. The
[`onWords` program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitOrigin.lean)
reads the original matrix table in this order. The conjugation
program fixes zero and reads the conjugated word at every index.

[Conjugation and right translation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitPermutations.lean)
permute this interval. Applying conjugation by $g$ and then by
$j$ gives conjugation by $jg$. The
[class mean](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitAction.lean)
is invariant under conjugation, and
[`correlation_formula`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitCounting.lean)
expresses its squared norm as $C/|G|$, where

$$
C=\sum_{g,h\in G}\overline{F(h)} F(ghg^{-1}).
$$

The [trace pairing](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularPairing.lean)
satisfies $\langle X,AYB\rangle=\langle BXA,Y\rangle$ on all
matrix tuples. In particular $X$ may be singular. The
[affine calculation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSingularAffine.lean)
shows that conjugation sends $I+A$ to $I+gAg^{-1}$. Fix $A$
on the support and a group element $g$. The
[scalar calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDual.lean)
uses the same $t$ across all places. Summing it over a list of
$X$ and [reading the actual correlation entry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitAffine.lean)
gives

$$
(p-1)|H|\overline{F(I+A)} F(I+gAg^{-1}) =
\sum_{X\in H}\sum_{t\ne0} P(tL(A)-\langle g^{-1}Xg,A\rangle).
$$

This step assumes the stated value of $F(I+A)$ and the Fourier
formula at $gAg^{-1}$. The latter must also hold when the
conjugated matrix falls outside $V$.

## Compute the count in the correlation formula

Index the $D=(p-1)|H|$ pairs $(X,t)$ with $X\in H$ and
$t\in\mathbf F_p^\times$ by $i<D$. At a fixed $i$ the
[restriction test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitAdmissible.lean)
accepts $g$ when

$$
tL(A)=\langle g^{-1}Xg,A\rangle\qquad\text{for every }A\in V.
$$

Let $B_i$ be the [number of accepted indices](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitTally.lean)
in the group list. Given the support indices, vanishing off the
support, the support values and Fourier inversion, the
[reordered sum](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitReorder.lean)
expresses $DC$ as a sum over $i$, then $g$, then $A\in V$.

For accepted $g$ the innermost sum is $|V|$. Otherwise
[bounded search](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDisagreement.lean)
chooses the first $A_0$ where the two functionals disagree.
Assume that $A\mapsto A+jA_0$ permutes the support indices for
each $j\in\mathbf F_p$ and that the two functionals on this line
have their prescribed affine values. Their slopes differ, so
they [agree at one residue](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitSlope.lean).
For fixed $A$ the [sum over $j$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitSweep.lean)
is $1+(p-1)(-1/(p-1))=0$. Summing first over $A$ instead
[repeats the original sum](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitOrbit.lean)
$p$ times. Hence the original sum vanishes.

Under these hypotheses the [correlation identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitPrice.lean)
and, given the local basis lists and global comparison, the
[aggregate bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitCounting.lean)
give

$$
DC=|V|\sum_{i<D} B_i \le 2D|G|.
$$

The [level theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitTallyLevel.lean)
takes the computed counts as the global sizes in the basis test
and transfers the estimate to the original character under the
phase-trace and projection hypotheses.

## From digit addresses to Fourier inversion

The [support program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLayoutPrograms.lean)
uses $m=as$ digits. An address table sends each matrix entry
(place, row, column) to a digit of the input word $i<p^m$.
An address at or above $m$ gives zero. Write $A(i)$ for the
resulting tuple. Given a fixed tuple $B$, the program evaluates
$L(A)=\langle B,A\rangle$. The [translations](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLayoutCancellation.lean)
on these words satisfy the permutation and affine laws in the
counting argument for any address table.

If entries on and below the diagonal read zero by construction,
[$I+A(i)$ belongs to the group](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitUpperLayout.lean).
A second table names an entry reading each digit. With these
two checks the [reverse lookup](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLayoutSlots.lean)
recovers the index on the list. It reconstructs the matrix before
reporting a hit, so the [extension](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDualLookup.lean)
has value zero on a miss.

Use [another layout](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDualLayout.lean)
$J(j)$ on words $j<p^q$ for the free part of the dual list.
For an arbitrary bounded tuple $A$, consider

$$
\sum_{j<p^q} P(\langle B+J(j),A\rangle).
$$

If every $\langle A,J(j)\rangle$ vanishes, the
[constant sum](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDualConstant.lean)
is $p^q P(\langle B,A\rangle)$. If one pairing is nonzero,
[translation in that direction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDualSweep.lean)
makes the sum zero. This works with repetitions, counting each
word with its multiplicity. For the [Fourier formula](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDualInversion.lean)
it therefore suffices to show that all listed $A(i)$ pair to
zero with all $J(j)$, and that any bounded $A$ with this property
passes the lookup. The [level test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDualLevel.lean)
takes these two conditions and uses $D=(p-1)p^q$.

## The block layout and its dual

Use zero-based coordinates. For each $b<r$, pair two sets of entries
of the strict upper blocks.

* In column $j=r+k+1+b$, take rows $r,\ldots,j-1$.
* In row $b$, take columns $b+1,\ldots,n-1$.

The two lengths add to $n+k$ independently of $b$. These disjoint
sets exhaust the allowed entries, so the [index](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBlockIndex.lean)
has $r(n+k)=a$ positions. Interleave the $s$ places at each
position. Lean checks the addresses [from digits to entries](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBlockAddresses.lean)
and [back](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitBlockReturn.lean).

Give the [dual layout](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitComplement.lean)
a digit for every matrix position at every place, $q=sn^2$ in all.
At $(j,i)$ use zero if $(i,j)$ belongs to the support, and the
corresponding free digit otherwise. This transpose is required by
the trace pairing. Each omitted entry of the support can now be
[tested individually](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDetection.lean).
Unused digits give repeated dual matrices with the same multiplicity.
The sum uses all $p^q$ words. For any prime $p$ and any functional
matrix $B$, [block_inversion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBlockFourier.lean)
proves the Fourier formula with these layouts.

## From an accepted basis to the local count

The [chain functional](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitChainForm.lean)
has coefficient one along each consecutive chain edge in each
place. For this normalization the [acceptance test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBlockRestriction.lean)
forces the lower blocks of the transformed matrix, one entry at
a time. In chain order, [the flag](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitChainFlag.lean)
has just one possible edge across each cut. The middle level also
contains the $k$ extra coordinates. All the edges use the
[same nonzero scalar](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitChainUnits.lean)
for a given dual test.

For an original orbit $v_t$, the [new columns](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovOrbit.lean)
are computed as $U_i v_t$. The first vector and a matrix intertwining
identity suffice to transfer the recurrence. Given a reference
index $b$, the [relative coordinates](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/Krylov/SpreadKrylovOrbitChange.lean)
follow for every column from $U_i=R_i U_b$ modulo $p$.
The [list test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitChainItem.lean)
uses one reference selected by the first vector and another by
both endpoints.

### Recovering a basis from local data

For a fixed dual test and place, the [local list](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitImageList.lean)
contains the distinct matrices obtained by projecting accepted
group elements. Two elements that agree here may differ elsewhere.
A local rank counts the distinct matrices before the given one.
The [decoder](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitImageDecode.lean)
recovers the projected matrix from its rank. Reading the ranks at
all places therefore recovers the entire group word. With the
local list lengths as radices, the [product bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitImageProduct.lean)
follows by the finite pigeonhole principle. This argument also
covers the case of an empty list.

The [representative search](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitChainImages.lean)
returns an accepted group index for each local rank. The
[reference searches](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitChainEndpoints.lean)
have the current index as a witness, so both references are
in range. In a fibre with the same first vector and last row,
the pair reference $b$ is common. Use the relative matrix
$R_i=g_i^{-1}g_b$ in [chain order](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitTurnTable.lean).
If two such matrices agree at the selected place, then
[cancellation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitLocalCancel.lean)
recovers equal projections of $g_i$ and $g_j$. Equal projections
have equal ranks. This [proves separation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitTurnSeparation.lean)
without requiring the two global representatives to agree elsewhere.

## The normalized estimate in iPRA

For each local representative $g_i$ use $U_i=g_i^{-1}$ to read the
[coordinates](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitCoordinate.lean)
in its basis. Write $Y_i=U_iXg_i$ and $R_i=U_i g_b$ for the change
from the pair reference $b$. Only the output of $U_i$ uses chain
order. Both axes of $R_i$ use it. After [reindexing the products](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitViewProduct.lean)
we obtain the [matrix identities](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitCoordinateAction.lean)

$$
U_i X=Y_i U_i,\qquad R_i Y_b=Y_i R_i,\qquad R_i U_b=U_i.
$$

The last row of $U_i$ agrees with the last row of $U_b$. Applying
it to the columns of $g_b$ gives the [last unit row](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitCoordinateFixed.lean)
of $R_i$. The [orbit recursion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitWalkOrbit.lean)
starts the forward columns at the first column of $g_i$ and the
reverse rows at the last inverse row of the first-vector reference.
The initial column [has coordinates](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitWalkStart.lean)
$e_1$ and the [terminal covector](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitWalkLast.lean)
is recovered exactly.

[All list tests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitComputedCharts.lean)
now follow at every prime. Under $2s≤p-1$ the
[aggregate and mean-energy bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitNormalizedMass.lean)
follow with no witness for the matrices, orbits, local lists or
their sizes. In particular the normalized rational phase satisfies

$$
\sum_{g\in G}|F^\natural(g)|^2\le 2.
$$

## Scalar conjugations

For a nonzero scalar $t$ put the [diagonal](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitDiagonal.lean)
entry $t^{2r-j}$ at chain position $j$, numbered from zero.
All extra coordinates in $K$ use the middle weight $t^r$.
The same diagonal $D_t$ works at each place. Its powers are units,
so the [kernel is trivial](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitDiagonalUnit.lean).
The [selector](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDiagonalRank.lean) computes its index
from the parameters already stored with the character.

If $Y=D_t X D_t^{-1}$, the equation $D_t X=Y D_t$ gives
$w_i X_{ij}=w_j Y_{ij}$ for the diagonal weights $w_i$.
Zeros are preserved in both directions. We
[recover the new support code](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitDiagonalSupport.lean)
from the free entries and [exclude a hit from outside](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitDiagonalOutside.lean)
by applying the inverse change. Along each chain edge the weights
differ by one factor of $t$. Summing over the diagonal entries
and all places gives the [trace identity](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitDiagonalTrace.lean)

$$
L(D_t A D_t^{-1})=tL(A)\pmod p.
$$

Thus the [sample tests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitDiagonalTests.lean) follow from
the original trace rule at each group element. All $p-1$ scalar
indices and the corresponding trace identities are derived.

## The projection and its rank

[SpreadSplit.level_of_generators](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFrameLevel.lean)
takes a list of seed columns at each prime. For a seed $f$, the
[orbit](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFrameOrbit.lean) consists of the functions
$i↦f(uiv)$, with both multipliers running over the group $G$.
The [orthogonal projection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFrameIdeal.lean) onto
their span fixes [each seed](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFrameSeed.lean).
Left and right translation permute the generating columns.
Thus conjugation preserves the [scaled first row](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFrameCentral.lean)
and all diagonal entries are equal. With $R$ the rank of the span,
the [trace calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFrameDiagonal.lean) gives
$|G|P_{00}=R$. For $K=2b^4$ the first entry test follows from
$K^2R≤2|G|$.

### A sufficient rank estimate

The [level calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelLevel.lean)
works with the polynomial labels from the reference
[bad type estimate](../../grh/Lean/grh/src/New/Spanning/MainTerm/BadTypes.lean).
Use $N$ for the matrix dimension, $B=p^N$, $D=pB$, $w=p-N$,
and $M≥1$ for the order parameter in the test on roots of unity.
The candidate words encode monic polynomials of degree $N$ over the prime field.

**Allowed words.** The [selector and rank](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelCriterion.lean)
enumerate exactly the squarefree monic words without a root at
zero or at any $M$-th root of unity in the field. There are $p^{N-1}$
slots in each [block](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelList.lean). The factor $X$
uses one block. The other forbidden linear factors use
[at most $M$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelRoots.lean). For a product $P^2Q$
with $P,Q$ monic of degrees $e,d$ and $e>0$, the two words fit
[one block for $e$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelSquare.lean) since
$e+d≤N-1$. There are at most $N$ such blocks. Counting
[distinct products](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelBound.lean)
gives the [estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelCount.lean)
for the computed number $a$ of allowed labels,

$$
p^N≤a+(1+M+N)p^{N-1}.
$$

**Good tuples.** Fix a test for primitive labels and let $g$ count
its hits among all $B$ words. A tuple of $s$ allowed labels is good
when at least one passes the test. Write $j$ for the computed number
of good tuples and $c=B-g$. On a failed tuple each entry has an
ordinal among the $c$ nonprimitive words. These ordinals
[recover the tuple](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelTupleInjective.lean), so
[the count](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelTupleBound.lean) satisfies
$a^s≤j+c^s$.

**Unit orbits.** Put $m=B-1$. The [unit enumeration](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelUnits.lean)
has exactly $φ(m)$ entries. For each unit $a$ define its leader to be
the least residue of $a p^j$ modulo $m$ for $0≤j<N$. Two units have
[the same leader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelLeader.lean) exactly when they are
rotations of one another. The $N$ rotations are
[distinct](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelPeriod.lean) since a collision between
slots $i<j<N$ would give $p^i$ and $p^j$ equal modulo $m$, although
$p^i<p^j<m$. Every rotation [remains a unit](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelUnitOrbit.lean).

Let $o$ count the distinct leaders. Coding an exponent by the
rank of its leader and a slot gives an
[injection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelOrbitBound.lean). Each slot of each
leader [occurs](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelExhaust.lean). Thus the
[exact identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelOrbitCount.lean) $φ(m)=No$ holds
for all $p≥2$, $N≥1$, including the case $m=1$.

**From orbits to words.** The [root test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelRootTest.lean)
accepts a word $v<B$ if the supplied evaluation program $E(a,v)$
returns zero at some unit $a<m$. Each accepted word contributes
[its least such exponent](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelRootTags.lean) to a list
of length $g$. The [realization condition](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelRootCover.lean)
asks for a program $W$ such that for every leader $a$,

* $W(a)<B$ and $E(a,W(a))=0$,
* $E(b,W(a))≠0$ for every unit $b<a$.

Then every leader occurs in the list. The
[word count](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelRootCount.lean) gives $o≤g$ and
$φ(m)≤Ng$. The [level criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelRootLevel.lean)
uses the root test and this local condition.

**Primitive fraction.** The [Euler product calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelEuler.lean)
proves $2^k≤m≤(k+1)φ(m)$ when $m≥1$ has $k$ distinct prime divisors.
Use $b_2(x)=1+⌊\log_2 x⌋$ for positive $x$. For $m=p^N-1$, the
[block length](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelTotient.lean)
$t=2N(Nb_2(p)+1)$ gives $B≤tg$ under the realization condition.

The [block estimate](Lean/IPRADerivations/Analysis/Inequalities/NonnegativeArithmetic/TupleCoverage.lean) then halves
the relative weight of nonprimitive tuples every $t$ places.
For $u=b_2(K^2)$, $tu≤s$ and $K^2s(1+M+2N)≤p$,
[the rank bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitLabelRank.lean) follows from
the primitive count above and the retained dimension inequality

$$
R D^s+|G|j w^s≤|G|D^s.
$$

### From a polynomial field to the root test

Fix a prime $p$ and an accepted irreducible monic polynomial $H$
of degree $N$. The field elements are the $B=p^N$ words for
residues modulo $H$. The [multiplication program](Lean/IPRADerivations/Algebra/FiniteFields/Words/Product.lean)
admits cancellation by each nonzero residue. Multiplication by
such a residue permutes the $m=B-1$ nonzero words. Summing
the power indices within the cosets of its cyclic subgroup
[proves](Lean/IPRADerivations/Algebra/FiniteFields/Words/Fermat.lean) $x^m=1$ for each nonzero $x$,
and $x^B=x$ for all words.

**Constructing the generator.** The [bounded maximum](Lean/IPRADerivations/Algebra/FiniteFields/Words/Maximum.lean)
selects $ζ$ of order $e$ as large as possible. For each prime $q$,
combine the $q$-part of any order with the prime-to-$q$ part of
$e$. The two parts are orders of powers, and [their product](Lean/IPRADerivations/Algebra/FiniteFields/Words/CoprimeOrder.lean)
divides the order of the product of those powers. Hence every
$q$-part fits inside that of $e$. The [valuation comparison](Lean/IPRADerivations/Algebra/FiniteFields/Words/Exponent.lean)
gives $x^e=1$ for every nonzero word $x$.

For such an $x$ form the finite sum

$$
\sum_{j=0}^{e-1}\sum_{i=0}^{e-1}(xζ^j)^i.
$$

[Adding one column at a time](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitColumns.lean) gives
$e\bmod p$, since $ζ^i≠1$ for $0<i<e$. This is nonzero because
$e$ divides $p^N-1$. If no $xζ^j$ were one, [every row](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitRows.lean)
would sum to zero. Thus each $x$ has a distance $j<e$ to one.
Cancellation makes these distances distinct and the
[pigeonhole argument](Lean/IPRADerivations/Algebra/FiniteFields/Words/Generator.lean) gives $m≤e$. Since
$e≤m$, the chosen $ζ$ has order $m$.

**Recognizing coefficients.** For a $k$-th root of unity, $m$
divides $kj$. The [exact quotient](Lean/IPRADerivations/Algebra/FiniteFields/Words/RootIndex.lean) is less
than $k$ and determines the root. For $k=p-1$, all slots
are occupied by the nonzero constants. Including zero gives
[the fixed-point criterion](Lean/IPRADerivations/Algebra/FiniteFields/Words/PrimeField.lean) $x^p=x$ if
and only if $x<p$ for field words $x$.

**Evaluating the orbit polynomial.** [Horner evaluation](Lean/IPRADerivations/Algebra/FiniteFields/Words/Horner.lean)
computes $E(a,v)$ at $ζ^a$ for the monic polynomial with lower
coefficients encoded by $v$. For a leader $a$ consider

$$
F_a(X)=\prod_{j=0}^{N-1}(X-(ζ^a)^{p^j}).
$$

The [product](Lean/IPRADerivations/Algebra/FiniteFields/Words/ConjugateProduct.lean) vanishes at $ζ^a$.
If a factor vanished at $ζ^b$ for $b<a$, [reading the exponent](Lean/IPRADerivations/Algebra/FiniteFields/Words/Frobenius.lean)
would give $b=a p^j\bmod m$, contradicting minimality.
Thus the [first-root test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldTest.lean)
holds for any monic word whose evaluations agree with $F_a(ζ^b)$
for $0≤b≤a$. The [bounded search](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldSearch.lean)
for $W(a)$ tries all $v<B$ until the first-root test succeeds.
[Existence of such coefficient words](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldCover.lean)
therefore supplies both programs in the [level criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldLevel.lean).
This argument only needs agreement through $a$. The
[search version](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldSelection.lean)
uses the first accepted modulus and the computed generator.

**Frobenius and descent.** [Binomial expansion](Lean/IPRADerivations/Algebra/FiniteFields/Words/Binomial.lean)
gives $(1+x)^p=1+x^p$. Factoring out a nonzero summand
[proves additivity](Lean/IPRADerivations/Algebra/FiniteFields/Words/FrobeniusAdd.lean) for arbitrary field
words. Applying this to each linear factor and [rotating](Lean/IPRADerivations/Algebra/FiniteFields/Words/Rotation.lean)
the product gives [the identity](Lean/IPRADerivations/Algebra/FiniteFields/Words/FrobeniusProduct.lean)
$F_a(x)^p=F_a(x^p)$ for every field word $x$. In particular,
the values on constants are constants.

For coefficient descent we [store the monic polynomial](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicCode.lean)
of degree $k$ as $k$ digits in base $p^N$, starting just below
the implicit leading one. [Multiplication by a linear factor](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicPadding.lean)
uses two adjacent coefficients. Consecutive factors
[commute](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicCommute.lean), so [rotating the orbit](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicRotation.lean)
preserves the code even if the orbit repeats. Applying
[Frobenius to the digits](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicTwistFactor.lean) has exactly
this effect on the full product. Thus each coefficient
[is fixed and lies below $p$](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicFixed.lean).

[Reversing the lower digits](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicDescent.lean) gives the
base-$p$ word used in the root test. The [prefix calculation](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicPrefix.lean)
proves that adjoining $X+c$ replaces the next partial value
$V_{i+1}$ by $V_{i+1}+cV_i$. At the last step the padded
coefficient is zero, so the new value is $(x+c)V_k$.
[Horner evaluation](Lean/IPRADerivations/Algebra/FiniteFields/Monic/MonicCompare.lean) of the resulting word
therefore agrees with $F_a(x)$ at every field element $x$.
This [supplies the descent witness](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldDescent.lean)
and removes it from the [level criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldRealization.lean).

### Finding the field in iPRA

The [closed existence theorem](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/Existence.lean)
proves that the first monic irreducibility search succeeds for
every prime $p$ and positive degree $d$. Here is how the
witness is constructed without first assuming a field of size $p^d$.

Set $m=p^d-1$ and work in the cyclic quotient
$R=\mathbf F_p[X]/(X^m-1)$. Form

$$
A=\prod_{1≤i<d}(X^{p^i-1}-1).
$$

Its [degree is below $m$](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorNonzero.lean),
so it is nonzero in $R$. For $d=1$ the product is one.
[Choose the least nonzero polynomial code](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorWitness.lean)
annihilating some nonzero multiple $C$ of $A$ in $R$.
The modulus itself is a candidate. [Normalize](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorNormalize.lean)
the leading coefficient to one, obtaining $F$ of degree $e≥1$.
Every polynomial of lower degree has smaller code.
If $F=UV$ with both factors of positive degree, either $V$ kills
$C$ or $U$ kills the nonzero multiple $VC$ of $A$. Both contradict
minimality. Thus [$F$ is irreducible](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorIrreducible.lean).
[Division with remainder](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorRemainder.lean)
shows that $F$ divides $X^m-1$, since the remainder also kills $C$.

* **Upper bound.** In the field defined by $F$, the class $x$ of
  $X$ satisfies $x^m=1$. Hence $x^{p^d}=x$. The $d$-fold Frobenius
  [fixes every word](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorSpan.lean) by induction on its
  digits. In particular it fixes the generator of order $p^e-1$,
  which [gives $e≤d$](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorUpper.lean).
* **Lower bound.** Since $x^{p^e-1}=1$, multiplication by
  $Z=X^{p^e-1}$ [fixes $C$](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorInvariant.lean)
  in $R$. If $e<d$ the factor $Z-1$ occurs in $A$, so
  [$C=(Z-1)D$](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorMultiple.lean) for some $D$.
  Then $Z^i D=D+iC$. Take $i=m+1$. Since $Z^m=1$ and $p$
  divides $m+1$, [this gives $ZD=D$](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorDisjoint.lean),
  contradicting $C≠0$. Hence [$d≤e$](Lean/IPRADerivations/Algebra/FiniteFields/Annihilators/AnnihilatorLower.lean).

The degree is exactly $d$. The [split comparison at a prime](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldPrime.lean)
now computes its field, generator and coefficient words internally.

### Which polynomials does the test select?

The [closed counting theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldCensus.lean)
uses the computed field and generator. For every prime $p$ and
positive degree $d$, the number $g$ of accepted words satisfies
$d g=φ(p^d-1)$. Every accepted word defines a field in which the
class of $X$ generates the multiplicative group.

To see primitivity, take a monic $W$ of degree $d$ with root
$x=ζ^a$ at a unit exponent. Then [$x$ has order $m=p^d-1$](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitGenerator.lean).
Work in the quotient by $W$, which at this point could have zero
divisors. [Evaluate the residue words](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitRead.lean) at $x$.
Multiplication by $X$ raises the degree to at most $d$, so
[division by $W$](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitReduction.lean) only subtracts a
constant multiple of $W$. Evaluation is unchanged. Hence the
[successive powers of the class of $X$](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitPowers.lean)
evaluate to the corresponding powers of $x$.

The first $m$ powers are [nonzero and distinct](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitRegular.lean).
Append any nonzero residue to that list and index all the entries
by their predecessors. The [pigeonhole principle](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitCover.lean)
forces a match with the appended entry. Every nonzero residue
is therefore a power, and the product of two nonzero residues
is nonzero. This supplies the [irreducibility certificate](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitField.lean)
and the [order of the class of $X$](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitPrimitive.lean).

Evaluation detects every nonzero lower word. By linearity it
[separates any two lower words](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitFaithful.lean).
Cancel the leading term of two monic relations at $x$ to see
that both [equal the conjugate product word](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitUnique.lean).
Since [every rotation of a root is a root](Lean/IPRADerivations/Algebra/FiniteFields/Orbits/OrbitConjugate.lean),
the least unit root is its orbit leader. The polynomial search
at that leader [returns the original word](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldLeader.lean).
Thus the list with [one search per leader](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldCatalog.lean)
contains every accepted word. Together with the earlier lower
bound this [gives $g=o$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldCount.lean).

### How do the good tuples affect the rank?

The [coefficient criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenCriterion.lean)
applies for $N ≥ 2$. Write $B=p^N$, $F=B^s$ and
$U=(∏_{0≤i<N}p^i)^s$. The [staircase identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenStaircase.lean)
gives the number of all matrix tuples as $V=U^2 F$. Let $G$
count the invertible tuples. For $2s ≤ p-1$ and $w=(p-N)^s$
with truncated subtraction, [the singular count implies](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/SpreadSplitGreenDensity.lean)
$Vw ≤ G p^s$. This follows by multiplying the loss estimate
$(p-1)(V-G) ≤ sV$ by $p^s$ and using
$(p-1)w+s p^s ≤ (p-1)p^s$. This argument avoids an exact
formula for $G$.

For each of the $j$ good tuples, [select its polynomial words](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenDegree.lean).
For a word $H$ at one place, count the units of the quotient by
the corresponding monic polynomial. [Searching for inverses](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenUnits.lean)
gives a count between $1$ and $B$, and [at a primitive place](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenFieldUnits.lean)
the count is $B-1$. The [product](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenDenominator.lean)
$C_i$ over the tuple therefore lies between $1$ and $F$.
Compute $t_i=⌈G/(U C_i)⌉$. [Upward division](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenRounding.lean)
recovers any degree satisfying $G=U C_i t_i$. Even before
establishing the character formula we have $G ≤ t_i U F$.
Squaring this inequality and using $Vw ≤ G p^s$ gives
[$G w ≤ t_i^2 (pB)^s$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenWeight.lean).

Let $P$ be the projection onto the span of the translates of
the seed columns and $R$ its rank. The remaining coefficient
identity is

$$
 P_{00} + \frac{1}{G}\sum_{i<j}t_i^2=1.
$$

Only the sum at the identity needs a rational encoding.
Since $G P_{00}=R$, the [dimension calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenComplement.lean)
yields $R+∑_{i<j}t_i^2=G$. The [sum of the lower bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenSum.lean)
then proves the required estimate $R(pB)^s+G j w ≤ G(pB)^s$.

### Normalizing the trace at a split prime

Write $z_i$ for the rounded additive roots at the common sampling
precision and $c=\sum_{i=0}^{p-1} z_i$. The [phase table](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPhase.lean)
sets $Z(1)=z_1-c$ and leaves every other entry unchanged. Since
$p\ge 2$, this gives $Z(0)=1$ and $\sum_{i=0}^{p-1}Z(i)=0$ exactly.
For $W\ge 1$ the [clock](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselError.lean)
ensures $|c|\le 1/W$.

On a support word $1+A$ put $v=Z(L(A))$. Put $v=0$ outside the
support. Given a positive dimension $d$ and any off-diagonal
entries, the [matrix](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselMatrix.lean)
with diagonal $v/d$ satisfies the [original trace rule](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselCharacter.lean).
For $2s\le p-1$ this bounds the mean energy of the averaged
character by two. Each [diagonal entry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselReadback.lean)
differs from the corresponding supported $z_{L(A)}/d$ by at
most $1/(dW)$. Given that diagonal on the original data and
coefficients of norm at most $K$, the [pairing estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselReplacement.lean)
bounds the change to each entry of the weighted sum over $G$
group elements by $GK/(dW)$.

For this construction [`Bessel.tests`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselLevel.lean)
combines the trace estimate and the closed field count. Given
primality, the basic dimension and positivity assumptions,
the identity coefficient formula and the two size inequalities,
it proves the single-level test.

The [energy bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselCoefficients.lean)
gives a norm bound of two for each scaled projection coefficient.
Take $W=1+2dG$. Each entry of the [Hermitian correction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselModel.lean)
divided by 32 has norm at most $1/d$. Summing the squares over
all $d^2$ entries costs [at most one](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/Frobenius/GaussianFrobeniusBound.lean).

Write $A$ for the Gram matrix, $B$ for the original Hermitian model
and $C$ for the model with the corrected diagonal. The
[midpoint bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselConvex.lean) gives

$$
\left\|\frac{A-C}{64}\right\|_F^2
\le \frac12\left\|\frac{A-B}{32}\right\|_F^2
  + \frac12\left\|\frac{B-C}{32}\right\|_F^2.
$$

Consequently [`Bessel.at_prime`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselResidual.lean)
proves both the level test and its scale-64 residual when the original
diagonal agrees with the supported samples and the first squared
norm on the right is at most $d$, in addition to the assumptions above.

### The original moment estimate

Write $K=2b^4$, $a=8b^2$ and $c=16d$. Let $S$ be the original
weighted combination, so $B=c(S+S^*)$. The [ordered residual](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselOrbit.lean)
is $Y=(A-2cS)/a^2$. Since $a^2=32K$, we have

$$
\frac{A-B}{32}=\frac{KY+(KY)^*}{2}.
$$

Suppose a table $F$ on the group index satisfies
$\|F\|_F^2\le Jd/b^{12}$. Apply an orthogonal projection and then
a coisometry onto $J\ge1$ rows. Suppose those rows are the flattened
entries of isometric translates of $Y$, one translate per row.
The [contraction and scaling estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProjection.lean)
then gives $J\|Y\|_F^2\le\|F\|_F^2$ and
$\|KY\|_F^2\le d$ since $K^2=4b^8\le b^{12}$ for $b\ge2$.
The [Hermitian part](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPart.lean) satisfies the
same bound. Thus `Bessel.before_of_orbit` gives the scale-32
comparison needed above. The [reference argument](../../grh/Lean/grh/src/New/Spanning/Unfolding/Moments.lean)
uses the restriction to translates of the reduced Bessel subgroup.

### Reading the translated rows

The [product-index calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProducts.lean)
proves the translated-row identity under the following conditions.
Let $w_g$ be the conjugate of the first row of the level projector.
Write $H_g$ for the amplitude matrices and $U_g$ for the Bessel
translates divided by $d$. The [two amplitude identities](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselNormalize.lean)
needed here are

$$
T_g=H_g-dU_g,\qquad A=a^2\sum_g w_gH_g.
$$

Since $S=K\sum_g w_gU_g$ and $2cK=a^2d$, the
[weighted error](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselMoment.lean)
satisfies $\sum_g w_gT_g=Y$.

Write $Q$ for the projection acting on the rows of $F$. For each
reduced group element $i$, let $r(i)$ be its address and $m(i,g)$
the address of its product with the image of $g$. The product
law requires an isometry $V_i$ and the two identities

$$
Q_{r(i),j}=\sum_{g\, :\,m(i,g)=j} w_g,
\qquad F_{m(i,g),:}=\operatorname{vec}(V_i T_g).
$$

The [selection matrices](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselIndices.lean)
read these entries in column-major order. The [finite sum interchange](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselSweep.lean)
then gives $(QF)_{r(i),:}=\operatorname{vec}(V_iY)$.
Only $r$ needs a left inverse. Product addresses from different
translates may overlap because the norm estimate is applied to
the original table.

### Projecting a frame at a split prime

The [split-prime theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeFrame.lean)
now computes $A$ in the preceding identities from a single frame
$Z$ with $M$ rows and $d$ columns. Let $P$ be the projection onto
the two-sided ideal of the coded group, indexed with the identity
at zero. For a unitary representation $D$ put

$$
L=\sum_g P_{g,0}D_g,\qquad H_g=Z^*D_gZ,\qquad X=aLZ.
$$

Self-adjointness of $P$ gives $w_g=P_{g,0}$. The
[inverse-column calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselIdealRows.lean)
uses right translation by $k$ to show
$P_{gk,0}=P_{g,k^{-1}}$. Reindexing $h=gk$ in $L^*L$ and using
$D_g^*D_{gk}=D_k$ gives

$$
L^*L=\sum_k\left(\sum_g P_{0,g}P_{g,k^{-1}}\right)D_k
=\sum_k P_{0,k^{-1}}D_k=L .
$$

The [finite sum proof](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselCorrelation.lean)
works with variable dimensions. Since a Gram matrix is self-adjoint,
this also proves that $L$ is an [orthogonal projection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTransfer.lean).
The [rectangular product calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPull.lean)
and the [column scale](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProjected.lean) give

$$
A=X^*X=a^2Z^*LZ=a^2\sum_g w_gH_g .
$$

These steps settle the second amplitude identity for the computed
columns.

### Projecting the error table

Number the allowed blocks at the other prime from $0$ to $C-1$.
Write $G$ for the size of the split group at this prime. On the
$CG$ addresses the [translation program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselBlocks.lean)
keeps the quotient by $G$ and translates the remainder on the right.
For a function $v$ on the rows this gives

$$
(E_gv)(c,j)=v(c,jg).
$$

Here $jg$ means multiplication of the decoded group elements
followed by ranking. The [inverse calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselBlockPerm.lean)
and the [product calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTranslateProduct.lean)
give permutation matrices with $E_gE_k=E_{gk}$. Thus the same
ideal calculation that constructed $L$ gives an [orthogonal
projection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselErrorProjection.lean)
$Q=\sum_g w_g E_g$ on the row space. Evaluating one row of this
sum gives the [coefficient identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselReadProjection.lean)
for $Q$ above. In particular one may index just the allowed
blocks, since a translation never leaves its block.

Write $R_j$ and $S_j$ for the two original matrix families on
the full product of the allowed blocks and the split group. The
[error program](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRaw.lean)
stores $F_{j,:}=\operatorname{vec}(R_j-dS_j)$. Suppose the
selected addresses $r(i)$ have a left inverse and each has an
isometry $V_i$ satisfying

$$
R_{m(i,g)}=V_i H_g,\qquad S_{m(i,g)}=V_i U_g.
$$

Then [left multiplication through the difference](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRawLinear.lean)
gives the second product identity for $F$. The
[split-prime estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeEquivariant.lean)
combines both constructions. The moment input is on $F$ itself,
before applying $Q$ or selecting the rows.

### Testing one class at a time

The [unfolding calculation](../../grh/Lean/grh/src/New/Spanning/Unfolding/Moments.lean)
suggests evaluating the tables in the inverse orientation.
Store $\widehat R_j,\widehat S_j$ at the same addresses and take
their adjoints on readout. It suffices to check

$$
\widehat R_{m(i,g)}=H_{g^{-1}}V_i^*,\qquad
\widehat S_{m(i,g)}=U_g^*V_i^* .
$$

[Unitarity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselInverseAction.lean)
gives $D_{g^{-1}}^*=D_g$. The [rectangular calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAmplitudeInverse.lean)
therefore gives $H_{g^{-1}}^*=H_g$ for the same $Z$.
[Taking adjoints](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselReverseAction.lean)
recovers the two left multiplication laws without having to
invert the product addresses. Since $d$ is real, the [sum of squares](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselAdjointMoment.lean)
of the entries of $\widehat R_j-d\widehat S_j$ is unchanged
on taking adjoints. This applies before projection and selection.

Write $d=T\ell$ with $T$ classes of width $\ell$. If column $j$
of a matrix $B$ vanishes outside class $c$, the [short product](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselColumnProduct.lean)
is

$$
(AB)_{ij}=\sum_{k<\ell} A_{i,c\ell+k} B_{c\ell+k,j}.
$$

Use this once for $V_i^*V_i$ with the class selected for each
column of $V_i$. Use it twice more for the two products above,
sharing the chosen class of each column of $V_i^*$. The
[class test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselClassAction.lean)
requires support in the chosen blocks and equality of these three
short sums to the corresponding entries. The class selectors need
no separate permutation proof.

### Allowing cancellation on the diagonal

Write $U'_g$ for the normalized matrix used by the trace test.
The [weighted comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselWeightedDiagonal.lean)
asks for just one inequality per coordinate $j<d$,

$$
\left|K\sum_g w_g\big((U'_g)_{jj}-(U_g)_{jj}\big)\right|
\le \frac{2G}{dW},\qquad W=1+2dG.
$$

This allows discrepancies at different $g$ to cancel. Off the
diagonal the weighted combinations agree exactly. Passing to
the [Hermitian model](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselWeightedModel.lean)
still bounds each entry of $(B-C)/32$ by $1/d$ in norm, so
the same squared error budget of one applies. The theorem
[`Bessel.prime_weighted`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeWeighted.lean)
combines this bound with the class test, moment estimate and
projection calculation. It gives both conclusions at one prime.

### Combining the class and moment computations

When the classes are permuted there is a shorter test. Supply a
permutation $\pi_i$ with its inverse and an isometry $M_{i,c}$ of
width $\ell$ for each selected address $i$ and class $c$. The
[generated matrix](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTile.lean) has blocks

$$
(V_i)_{c,b}=
\begin{cases}
M_{i,c} & b=\pi_i(c),\\
0 & \text{otherwise}.
\end{cases}
$$

Two columns from different classes have disjoint supports. In
the same class their inner product reduces to one of the small
Gram entries. This gives [$V_i^*V_i=I$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTileColumns.lean).
Write $A[c]$ for the $d\times\ell$ slice of columns of $A$ in
class $c$. The [short product](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTileLaw.lean)
gives $(AV_i^*)[c]=A[\pi_i(c)]M_{i,c}^*$. Applying this to both
inverse tables gives the [two slice tests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeTiles.lean).

One can instead store just their difference
$\mathcal E_j=\widehat R_j-d\widehat S_j$ at every address $j$.
At the addresses of the split group, define

$$
U_g=(H_g-\mathcal E_g^*)/d.
$$

The [calculation with the remainder](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRemainder.lean)
gives $T_g=\mathcal E_g^*$. It now suffices to prove **one** slice law

$$
\mathcal E_{m(i,g)}[c]=\mathcal E_g[\pi_i(c)]M_{i,c}^* .
$$

[Taking adjoints](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRemainderOrbit.lean) gives
$\mathcal E_{m(i,g)}^*=V_i T_g$. The
[second moment](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRemainderMoment.lean) is unchanged.
For $J$ selected addresses the required bound on the full table is
$\sum_{j<CG}\|\mathcal E_j\|_F^2\le Jd/b^{12}$.
With the preceding representation, projection and selection data,
[before_remainder](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeRemainder.lean) gives
$\|(A-B)/32\|_F^2\le d$ for $A=X^*X$ and the original Hermitian
model $B=16d(S+S^*)$.

### A single trace test

Let $C'$ denote the corrected Hermitian model built from the
normalized matrices $U'_g$. The coefficient identity and the
two size inequalities give $\operatorname{tr} C'\le64d$.
The [extra test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTraceCost.lean) is just

$$
\operatorname{tr} B-\operatorname{tr} C'\le32d.
$$

In scalar notation, for positive $d$ this says
$\operatorname{Re}(K\sum_g w_g\operatorname{tr}(U_g-U'_g))\le1$.
Discrepancies can cancel across both coordinates and group elements.
Only an upper bound is needed.

The [one-prime theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeTrace.lean)
keeps the approximation to $B$ at scale $32$ and allows
$\operatorname{tr} B\le96d$. [Equality of Gram tables](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTracePaid.lean)
transfers the two estimates to the actual removed columns, even
when the ambient dimensions differ. The approximation contributes
at most $32d$ to the trace. Thus [both levels](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTraceLevels.lean)
still cost at most $2(96+32)d=256d$ in total. This argument makes
no claim about the squared error for $C'$.

[Full.traceTests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalTraceAction.lean) uses these estimates
alongside the remaining action and Gram hypotheses. For ordinary RH,
[rh_of_traces](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryInvolutionTraceEndpoint.lean)
requires a program at each of the base and doubled cutoffs. Each
program must prove the tests, positivity of its log scale and the
corrected height checks under the corresponding cofinal guard.
The two guarded derivations are still open.

### Comparing with the rational phase

Write $Y_g=\operatorname{tr}U_g$, $a_g=K P_{0,g}$ and
$\langle a,Y\rangle=K\sum_g w_g Y_g$. For a group of size $G$
the [reference table](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRationalRead.lean) has entries

$$
R_g=\begin{cases}
0 & \text{off the prescribed support},\\
1 & \text{on the support with chain phase zero},\\
-1/(p-1) & \text{on the rest of the support}.
\end{cases}
$$

The [rank and mass bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRationalPrice.lean)
give $32d\operatorname{Re}\langle a,R\rangle\le64d$.
Thus [prime_rational](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeRational.lean)
requires just

$$
\operatorname{Re}\langle a,Y-R\rangle\le1.
$$

This bounds $\operatorname{tr}B$ by $96d$ directly. No entries of
a corrected matrix need to be chosen.

Let $M$ average a table over conjugations by the $p-1$ nonzero
scalar dilations. Centrality gives
[invariance of the pairing](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselScalarMean.lean),
$\langle a,MY\rangle=\langle a,Y\rangle$. For a supported table given on the support by a function $Z$ of the
chain phase, suppose $Z(0)=1$ and $\sum_{t\bmod p}Z(t)=0$.
At a nonzero phase the dilations run over all nonzero residues
once, so the sum there is $-1$. The average is exactly the reference table $R$.
This proves [equality of the complex pairings](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselScalarCycle.lean)
even for a cycle with no multiplicative law.

### A squared error budget

For $\Delta=MY-R$ it suffices that
$\sum_g|\Delta_g|^2\le1/2$. Indeed the
[coefficient estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselSquareCost.lean)
gives $\|a\|^2\le2$. The [pairing inequality](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTraceSquare.lean)
then gives

$$
4\operatorname{Re}\langle a,\Delta\rangle
\le\|a\|^2+\|2\Delta\|^2\le4.
$$

The sum permits uneven errors. A
[uniform bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselUniformSquare.lean)
$|\Delta_g|\le B_0/W$ also suffices if $W\ge1$ and
$2G B_0^2\le W^2$.

For a test before averaging, let $W=\lfloor\sqrt{8G}\rfloor+1$
and use the original rounded samples $z_g$ at `precision p W`,
extended by zero off the support. The [trace identity](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselRemainderTrace.lean)
is $dY_g=\operatorname{tr}H_g-\overline{\operatorname{tr}\mathcal E_g}$.
The alternative test is

$$
\left|\operatorname{tr}H_g-\overline{\operatorname{tr}\mathcal E_g}
-d z_g\right|\le d/W\quad\text{for every }g.
$$

[Dividing by $d$](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselTraceDivision.lean)
costs $1/W$ in the error budget. The
[cycle correction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselSquareNative.lean)
costs at most another $1/W$. Apply the pairing inequality directly
to the difference between $Y$ and the corrected cycle. Its squared
norm is at most $4G/W^2\le1/2$, and the cycle has the same pairing
as $R$. [prime_square](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeSquare.lean)
accepts either test. This relaxes the earlier
[pointwise tolerance](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselPrimeComparison.lean)
$d/(4G+1)$ while keeping the class and moment hypotheses and the
two-level bound $256d$.

### What the two primes remove

Use the same identity translate $Y_0$ at both primes. At one
prime, write $Z$ for the frame above and check $Y_0=aZ$.
The [retained projector](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselKeptProjection.lean) is
$P_1=I-L$. Its [removed columns](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselKeptColumns.lean)
are exactly the table in the trace estimate,

$$
Y_0-P_1 Y_0=L Y_0=aLZ=X.
$$

The [one-prime result](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselKeptAction.lean) uses the unitary
split action and the paid estimate for $X$. If the translating
matrices commute with the split action, they commute with the
[weighted sum](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselKeptCommute.lean) and with $P_1$.
This gives stability, orthogonality and
$\|Y_0-P_1Y_0\|_F^2\le128d$. Repeat with $P_2$. The
[ordinary comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalRetainedAction.lean) uses a compression
$R$ with $RR^*=I$ and $R^*R=P_1P_2$. Its stability follows from
the two commutation results. The general [energy test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadLevelEnergy.lean)
only requires

$$
\|Y_0-P_1Y_0\|_F^2+\|Y_0-P_2Y_0\|_F^2\le256d.
$$

Consequently the two costs can be unequal. A character estimate
at one prime and a trace estimate at the other also suffice.

For commuting split actions we can [compress in stages](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselKeptCompose.lean).
Choose a first matrix $S$ of size $K\times M$ with $SS^*=I_K$ and
$S^*S=P_1$. At the second prime use $S D_g S^*$ in the weighted
sum with the original coefficients. The [resulting projector](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselKeptCompress.lean)
is $SP_2S^*$. Choose a second matrix $T$ with $TT^*=I$ and
$T^*T=SP_2S^*$. Then $R=TS$ works, since

$$
R^*R=P_1P_2P_1=P_1P_2.
$$

The second Gram identity now has size $K\times K$.
Both energy estimates still apply to the original $Y_0$.

### A scalar correction at a split prime

[The scalar observation theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProbePrime.lean)
offers another way to pay the same $128d$ at one prime. Its purpose
is to let the arithmetic construction approximate a scalar sum
without transporting a local isometry at every selected address.

Keep $D_g$, $Z$, $Y_0=aZ$, $K=2b^4$ and the same split-prime and
commutation hypotheses. Let $E_g$ be the regular action on each
of $C$ disjoint blocks of $G$ rows. Choose $J,\lambda\ge1$ and two
Gaussian rational matrices $V,F$ of size $CG\times\ell$ with

$$
\|V\|_F^2\le\lambda Jd,\qquad
\lambda K^2\|F\|_F^2\le Jd.
$$

The [old moment allowance](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProbeAllowance.lean)
$b^{12}\|F\|_F^2\le Jd$ suffices for $4\lambda\le b^4$.
For example, $\lambda=4$ works from $b=2$ onward.
Consider the scalar function

$$
Y_g=\frac{J\operatorname{tr}(Z^*D_g Z)
             -\operatorname{tr}(V^*E_g F)}{Jd}.
$$

Use the squared error test on $MY-R$ above, or check
$|Y_g-z_g|\le1/W$ against the same rounded samples. To see why
this suffices, put $Q=\sum_g w_g E_g$. This is an orthogonal
projector. The [weighted square inequality](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProbeBound.lean)
applied to $V-\lambda K QF$ gives

$$
K\operatorname{Re}\operatorname{tr}(V^*QF)\le Jd.
$$

In fact the [trace calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProbeEnergy.lean)
gives the following identity for the removed frame $X$,

$$
J\|X\|_F^2=32Jd\operatorname{Re}\langle a,Y\rangle
           +32K\operatorname{Re}\operatorname{tr}(V^*QF),
\qquad a_g=K P_{0,g}.
$$

The rational reference costs at most $64Jd$, the error in the
scalar comparison at most $32Jd$, and the correction at most
$32Jd$. Division by $J$ gives the required bound.

When $D_g$ and $E_g$ read rows by $f_g$ and $t_g$, respectively,
the [undivided test](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProbeEntries.lean)
uses only entries of two fixed products,

$$
\left|J\sum_{i<M}(ZZ^*)_{f_g(i),i}
      -\sum_{j<CG}(FV^*)_{t_g(j),j}-Jd z_g\right|\le Jd/W.
$$

It also suffices to check that every translating matrix $U$ satisfies
$U_{f_g(i),f_g(j)}=U_{i,j}$. [Simultaneous invariance](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitBesselProbeTranslate.lean)
gives commutation even if the entries use different rational codes.
The proof still needs the split action law on the ambient rows.

### A prime dimension for the marked packet

For the canonical marked function $f$ on $GL_n(\mathbf F_p)$, let
$U_b$ be the unipotent radical of the stabilizer of the first $b$
coordinates. For **prime** $n$, [`prime_dimension_radical`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimeRadical.lean)
proves in iPRA that for $0<b<n$ and any $i,j$ in the group,

$$
\sum_{u\in U_b} f(iuj)=0.
$$

The proof needs no idempotence hypothesis. After duality, it suffices
to consider $b\le n-b$. For a translate $g$ start with the coordinate
space $W$ and append $gW,g^2W,\ldots$ until the first dependence.
Write $P$ for the last independent prefix. The intersection
$W\cap gP$ has positive dimension. If its dimension is less than $b$,
[transfer](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnMixedTransfer.lean)
reduces the rank. Otherwise $P$ is invariant. If $P$ is proper,
[sum over its radical too](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnInvariantCoset.lean).
Every row has the original sum $S$, and every column has sum zero in
a basis adapted to $P$. [Finite Fubini](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalFiniteFubini.lean)
equates the two totals. Since $U_P$ contains the identity,
[`constant_rows_zero`](Lean/IPRADerivations/Analysis/RationalArithmetic/FiniteSums/Reindexing/RationalConstantRows.lean)
cancels the positive count in $|U_P|S=0$ and gives $S=0$.

The only remaining case has $n=bk$ independent
columns in $k$ full blocks. Primality forces $b=1$, covered by
[line cancellation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnLineRadical.lean).

**Application to the ordinary query.** At cutoff $x$, the
[determinant construction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Windows/PrimeRemainderAdmissibleRanks.lean)
uses a [bounded search](Lean/IPRADerivations/AnalyticNumberTheory/Primes/Bertrand/BertrandRank.lean)
for an odd prime $n$ with $x^5<n\le 3x^5$. The independent period
used to select the places remains a power of three.

Under the supply guard, [`query_span_dimension`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPrimeRank.lean)
identifies the actual matrix dimension with $n$. At **both** level
primes, `query_marked_radicals` proves the cancellation formula for
all proper widths and both translates of the marked function.
For each exceptional prime $\ell$, the two level primes include a
$q\ne\ell$ satisfying

$$
1+q+\cdots+q^{n-1}\nmid\ell^u\qquad (u\ge 0).
$$

The choice works for **all** $u$ at once. A collision among
$\ell^u q^i$ modulo $q^n-1$ for $0\le i<n$ would give a fixed point
of multiplication by $q$, contradicting this divisibility test.
The theorem `query_powered_orbits` makes this quantifier order explicit
in iPRA. The choice between the two primes is outside the universal
quantifiers over $u,i,j$. These facts supply cancellation and separation
at the same dimension. The representation and determinant estimates
listed below remain open.

### From the marked function to the seed matrices

Let $X$ be the table of translates of the marked function, $C$ the
orthogonal projector onto its columns and $S$ the sum of the action
matrices of $U_b$. The [entry formula](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTupleCosetSum.lean)
gives $(SX)_{ij}=\sum_{u\in U_b} f(i^{-1}u j)=0$. Consequently
[$SC=0$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnVanishingProjector.lean).
This uses only the image of $X$, so it does not require an identification
of $C$ with a particular scalar multiple of $X$.

For $k$ places and allowed projector $A$, the columns with at least
one marked factor use $A^{\otimes k}-(A-C)^{\otimes k}$. Since
$SA=S(A-C)$, [the tensor test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTensorSeedAnnihilation.lean)
annihilates this difference. The test on the actual seeds first undoes
the permutation from tensor order to tuple order. Under the supply
guard, [`query_marked_cancellation`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMarkedCancellation.lean)
applies to both seed matrices of the ordinary query for every $0<b<n$.
It uses the same width in all tensor factors.

### From the seed matrices to the regular product

Translate the rows and columns by the same pair of tuples. The
[canonical projector](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnVanishingMotion.lean) is invariant under this action.
For the [marked tensor seeds](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTensorSeedMotion.lean), the columns are numbered
in tensor order. With that numbering, translating the rows permutes
the columns. The same holds [after lifting to the product](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitLiftMotion.lean).

Let $P_1,P_2$ be the projectors onto the two lifted ideals and
$S_1,S_2$ the lifted tests. Each test acts by the identity on the
other factor. The [ideal tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalOrbitLiftAnnihilation.lean) give $S_1P_1=S_2P_2=0$.
The [retained kernels](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalKernelIdealTest.lean) equal these projectors and
commute. Hence $P=P_1P_2=P_2P_1$ satisfies

$$
P^2=P,\qquad S_1P=S_2P=0.
$$

Under the supply guard, [`query_marked_product`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMarkedProduct.lean) gives
these identities for the `regularProduct` of the extended marked seeds
at each $0<b<n$. Each test uses one common width across its slots.
The identities alone give no lower bound on the rank of $P$.

### A slot comparison sufficient for the restricted determinants

For two regular witnesses, let $U_g,V_g$ be the action matrices and
$A,B$ the test operators. For $0\le j\le a$, where $a$ is the first
selected dimension, form the [trace difference](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedTraceColumn.lean)

$$
d_j(g)=\operatorname{tr}(U_g A^j)-\operatorname{tr}(V_g B^j).
$$

Write this as a row in tensor order on the first level prime. The
[slot condition](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSlotTraceComparison.lean) asks that $d_j X_t=0$ for each
position $t$, where $X_t$ acts by the original marked translate table
$X$ in that position and by the identity everywhere else. It suffices
to test the first level prime.

Let $C$ project onto the columns of $X$. Then $d_j C_t=0$ by
[passing to the image](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSlotImage.lean). Multiplying the factors $I-C_t$
fixes $d_j$. [Undoing the permutation](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSlotSpan.lean) expresses the
trace difference in the row span of a [test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTensorComplementTest.lean) that
annihilates the symmetric regular product $P$. Thus the two trace
columns have the same image under $P$.

Under the supply guard, [`query_marked_determinants`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMarkedDeterminant.lean)
uses the zeroth power for the selected dimensions and the remaining
powers for the restricted determinants. This implication requires no
prior moment estimates. The slot condition is still an open input.

### Testing row membership at one prime

At the first level prime $q$ and dimension $d$, let $R_b$ be the
radical sum of width $b$ and $L_g$ the tuple action. The local
[test matrix](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalTestMatrix.lean) is

$$
S(q,d)=\sum_{1\le b<d}\sum_g (R_bL_g)^{\mathsf T}R_bL_g.
$$

It depends only on $q,d$. The marked translate table $X$ commutes
with the tuple action and $R_b X=0$, so $S(q,d)X=0$. For each $j$
and slot $t$ above, it suffices to write $d_j=v_{j,t}S(q,d)_t$.
The [row test](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSlotRowWitness.lean) computes coefficients using an inner
inverse. Under the supply guard, [`query_determinants_of_radical_rows`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRadicalRows.lean)
reduces the determinant comparison to these tests.

A separate [counting lemma](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSylvesterDistribution.lean) works modulo any integer
at least two. If $P(W)=0$ and $P(T)=hI$, the equation $ZT-WZ=hX$
has as many solutions as $ZT=WZ$ for every $X$, even when $h$ is a
nonunit. The [Horner recurrence](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedHorner.lean) gives one solution
and translation counts the others. Finding compatible finite
specializations, choosing the polynomial and proving row membership
for the actual global trace weights remain open.

### Radical cancellation with shear counts

Work modulo $M\ge 2$. Assume $P(W)=0$ and $DP(T)=hI$. By
[`multiple_affine_count`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedSylvesterDistribution.lean), applying the polynomial
identity with $XD$ gives the homogeneous solution count at $hX$.
For each residue matrix $R$ modulo $q$, let $X_R=W\widetilde R$
using the [entrywise lift](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedShearLabel.lean). Then

$$
c_R=\#\{Z\mid ZT-WZ=hX_R\}=\#\{Z\mid ZT=WZ\}>0.
$$

The [common count](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedShearDistribution.lean) gives
$\sum_R c_R a_R=c_0\sum_R a_R$ for [rational summands](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedShearSum.lean).
For the two-sided translates of a packet with vanishing radical sums,
[`vanishing_shear_sum`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnShearCancellation.lean) therefore gives zero for
each proper width. Separately, if $M=hq$, $h\ge1$, $q\ge2$ and $W$
has a left inverse modulo $q$, the targets are distinct. This follows
by [reducing the scaled equality](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedScalarPrecision.lean) modulo $q$.

The remaining application requires compatible finite specializations,
a polynomial and a left multiplier for the chosen blocks, and a proof
relating these finite counts to the global trace weights.

### Varying the width and translate within a sum

Fix a power $r$ and a position $j<f$ above the first prime. For each
proper width $b$ and translate $g$, [the rows of $R_bL_g$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalTestRows.lean)
belong to the row space of $S(q,d)$. To see this, test on the kernel
of $S(q,d)$. The [nonnegative squared norms](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalRowEnergy.lean)
$\|R_b L_g V\|^2$ sum to zero there, so each vanishes.

Write $[X]_j$ for insertion of $X$ at position $j$, with identities
on the remaining factors. A sufficient decomposition of the reordered
trace difference is

$$
d_r=\sum_i v_i [R_{b_i}L_{g_i}]_j,
\qquad 1\le b_i<d.
$$

Each term may have a different width $b_i$, translate $g_i$ and
coefficient row $v_i$. Theorem [`rows_of_radical_contributions`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalContributions.lean)
gives membership in the rows of $[S(q,d)]_j$. Constructing these
decompositions for the ordinary trace differences remains open.

### Entries and weights of the translated rows

For radical parameter $U$, write $u(U)$ for the radical element.
The [entry formula](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalTranslateEntries.lean) for the ordinary translate is

$$
(R_bL_g)_{xy}=\sum_U \mathbf{1}_{u(U)^{-1}x=gy}.
$$

Suppose $P(W)=0$ and $DP(T)=hI$ at the chosen modulus. The shear
multiplicities are constant, so the [weighted matrix sum](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedShearMatrixSum.lean)
is the ordinary sum times the number of intertwiners. Right
multiplication by $L_g$ preserves this factorization.
Consequently [`shearTranslate_rows`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnShearTestRows.lean) puts the
weighted rows in the same space of $S(q,d)$ at each proper width.
The test matrix stays independent of the polynomial and precision.
The decomposition of the ordinary trace differences remains open.

### Mixed tests for transported marks

Let $H,J$ be the [ordinary marked projectors](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMixedRows.lean) in
dimensions $r,s$. Transport them to dimension $m$ as $CHD$ and $EJF$.
For $0\le i\le 2m^4$ and $1\le j\le m^2$, the
[trace identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMixedTraceTransport.lean) gives

$$
\operatorname{tr}((DA^iT^jC)H)=\operatorname{tr}(T^j(CHD)A^i).
$$

Use $FA^iT^jE$ and $J$ on the second space. At each first-prime
slot $t$, the [row condition](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSlotMixedTests.lean) asks that the reordered
difference of the two action trace columns lie in the rows of $S(q,d)_t$.
Assuming the supply guard, cut system and both mark laws, these $T$
rows and the corresponding $S$ rows imply the cut comparison. If $GS=\delta T^{\mathsf T}G$
and the transported marks are self-adjoint, the
[one-family criterion](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryMixedCut.lean) uses only the T rows.

The direct sum construction below supplies the transport maps
once the two local cuts are given.

### Products on the original spans

For the first [placement](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCutGeometry.lean), let $H_1$ be the original
metric and $G$ the common metric. Require $DC=I$, $GC=D^{\mathsf T}H_1$,
and commutation of $CD$ with $A,T$. The compressions $DAC,DTC$ must
commute with the original action. Impose the corresponding conditions
on $E,F$ for the second span.

The [product tests](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSlotProductTests.lean) use $(DAC)^i(DTC)^j$ and
$(FAE)^i(FTE)^j$ over the same ranges as above. With the ordinary
guard, $TS=I+ce$ and the other cut system laws, $GS=\delta T^{\mathsf T}G$
and both placements, these rows give
[equal dimensions and restricted determinants](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCutDeterminant.lean) on the cut.
Identification with the coarse arithmetic operators is a separate step.

### Returning to the coarse operators

Let $X$ be a mark on the cut and $P$ the corresponding orthogonal
projector on the coarse space.
The placement of a full cut summand requires its projector to commute
with $T$. The [coarse inclusion](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSphericalTrace.lean) $V$ with retraction $L$
satisfies $LV=I$ and $VPL=eX$. Commutation of $e$ with $T$ is not assumed.

For a rational coarse test operator $B$, [symmetrize its powers](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalTraceSymmetrization.lean)
as $U_i=B^i+(B^i)^\dagger$. Given $A_iV=VU_i$, cycling
gives $\operatorname{tr}(eXA_i)=2\operatorname{tr}(B^iP)$.
The [ordinary query theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCoarseDeterminant.lean) requires the supply guard
and a common cut comparison with lifts on both sides for each degree
through the first marked dimension, including zero.

### A local count at a prime

Over $\mathbf{F}_p$ in dimension $t\ge 2$, let $W(Z)$ count linear forms
taking value one at both $e_i$ and $Z$. The [total](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameIncidenceTotal.lean) is
$p^{2t-2}$ and the [count off the line](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameLineIncidence.lean) is $p^{t-2}$.
For a natural weight $F$ vanishing at zero with constant value $a$ on
the nonzero multiples of $e_i$, [weighted incidence](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameWeightedIncidence.lean) gives

$$
\sum_Z W(Z)F(Z)=p^{t-2}\left(a+\sum_Z F(Z)\right).
$$

Let $C(k)$ count nonzero vectors sent to $k$, with all nonzero
multiples of $e_i$ sent to $j$. Route each form with $Ue_i=1$ to an
intermediate vertex $\ell$ in a bounded range. Let $T(j,\ell)$ count
these forms and let $R(\ell,k)$ count returns to $k$. If return
destinations agree with
the original destinations [under the shear on $UZ=1$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameSliceTransport.lean),
the [forward row and return column](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FramePathChart.lean) satisfy

$$
\sum_\ell T(j,\ell) R(\ell,k)=p^{t-2}\left([j=k]+C(k)\right).
$$

Here the counts retain multiplicities. For bounded destinations the
[forward and return totals](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameChartMass.lean) are each $p^{t-1}$ and
$\sum_k C(k)=p^t-1$. These local identities require compatible charts.

### The line cut from finite charts

Suppose these path conditions hold at every vertex. Let $C(j,k)$ be
the chart count from $j$ to $k$. With $c=p^t-1$, $S=R/p^{t-2}$ and
$e=C/c$, [the product relation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameLineShift.lean) becomes

$$
TS=I+ce.
$$

Assume the chart maps have bounded range. At every nonzero vector,
suppose the chart at its destination agrees with the original chart
on nonzero vectors after a left-invertible linear change of coordinates.
Then [the reached rows agree](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameChartMean.lean), so $C^2=cC$ and $e^2=e$.

For a positive symmetric metric $G$, balance of the unscaled counts
$GR=T^\top G$ gives [orthogonality of $e$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameLineCut.lean).
Theorem `line_cut_system` further assumes a $G$-self-adjoint operator
commuting with $T$.

For positive stabilizer sizes $s(j)$, take
$G=\operatorname{diag}(1/s(j))$. Suppose each pair $j,k$ admits
a [bijection of labelled choices](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameEdgeMatch.lean) between return moves
$j\to k$ with a label at $k$ and forward moves $k\to j$ with a label
at $j$. Counting gives $R(j,k)s(k)=T(k,j)s(j)$, hence
[metric balance](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameStabilizerCut.lean) $GR=T^\top G$. The arithmetic instance
still needs these reversal maps.

### Recovering the coarse space

For compatible charts, assume a bounded class map with chosen
representatives. Each nonzero vector must stay in its starting class,
and every vertex must reach its representative. Let $V$ pull back
class functions and let $L$ read the line mean $e$ at representatives.
Then the [chart retraction](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameChartRetraction.lean) gives $LV=I$ and $VL=e$.

At degree $i$ put $Q_i=B^i+(B^i)^{\dagger_H}$. Given
$AV=VQ_i$, $XV=VP$ and $Xe=eX$, [`powerLift_of_mean`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMeanPowerLift.lean)
gives `powerLift` for $eX=VPL$. In a larger direct sum the weaker
condition $XVL=Xe$ suffices in place of $VL=e$.

The path and chart hypotheses make $C(j,k)\ne 0$ an
[equivalence relation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameChartRelation.lean). Numbering the classes by
their [least representatives](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameChartQuotient.lean) computes $V$ and $L$
from the chart support and mean. With the cut system and mark laws,
[`chart_powerLift`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameChartPowerLift.lean) reduces the remaining action tests to

$$
LAV=Q_i,\qquad LXV=P.
$$

Because the retraction factors as $L = S e$ where $S$ reads the least
representatives, [section compression](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSectionCompression.lean)
and [`FrameSectionPowerLift`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameSectionPowerLift.lean)
eliminate the mean average $e$ for every operator commuting with it, reducing
both `chart_powerLift` and `chart_meanRestriction` (including the generator
form `chart_meanRestriction_of_generator`) to direct evaluations $SAV = Q_i$ / $SKV = B$
and $SXV = P$ at least representatives. For deterministic maps and pulled-back
diagonal marks, [quotient compression](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalQuotientAction.lean)
evaluates these restrictions directly on representatives.

The [summand transport](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCutSummand.lean)
passes a local lift to a common cut space given a split inclusion
intertwining $A,T,S$, a common shift coefficient and a transported mark.

Realizing the full line action, including the change of lattice, and
proving the required mixed trace rows remain open.

### The direct sum comparison

For two local cuts with common $c$ and $\delta$, take the
[block diagonal cut](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCutDirectSum.lean) and its [coordinate maps](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDirectPlacement.lean).
For $m=r+s$, the [comparison](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDirectComparison.lean) requires self-adjoint
cut marks, the slot comparison data and product rows on the two
original spaces for $A_1^iT_1^j$ and $A_2^iT_2^j$ with
$0\le i\le 2m^4$ and $1\le j\le m^2$.

At a given degree, [`coarseTest_of_direct_sum`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalDirectCoarse.lean)
uses this comparison and both local power lifts.

### A fixed generator on each side

On each cut fix $K$ commuting with $T,S$ and an orthogonal mark $X$
commuting with $K,T$. Under the cut laws with $\delta\ne 0$, both
commute with $e$. For $LV=I$ and $VL=e$, [one restriction](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalMeanRestriction.lean)
$LKV=B$, $LXV=P$ gives

$$
\operatorname{tr}(K^i eX)=\operatorname{tr}(B^i P)
$$

for every $i$. With the ordinary supply guard and common $c,\delta$,
the [determinant comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratorDeterminant.lean) needs no separate lift
of each coarse power. Its [row hypotheses](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalGeneratorRows.lean) still test
the products $(K^i+(K^i)^\dagger)^a T^b$ on the two cut
spaces for $0\le a\le 2m^4$, $1\le b\le m^2$ and all $i$ from zero
through the first selected dimension. Here $m$ is the sum of the cut
dimensions and each adjoint uses its own cut metric.

For prime $p$ and $t\ge 2$, the [frame lemmas](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameGeneratorCut.lean) give a
generator cut under the path, chart, stabilizer, reversal and
commutation hypotheses. Applying this
model to the query still requires the arithmetic realization, preservation
of the actions by $K,T$, the two restriction identities on each side
and the product rows.

### Shifted diagonal sums for the two smaller tests

On each cut space form $A_i=K^i+(K^i)^\dagger$ before extending it
by the inclusion $B$ and reader $L$, with $LB=I$. In the ranges above,
$M=(BA_iL)^a(BTL)^b=B(A_i^aT^b)L$ [because $b\ge 1$](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalExtensionProduct.lean).
For each group index $g$, let $\pi_g$ act within each regular copy.
The [trace column](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalExtendedTrace.lean) of the smaller product has entries

$$
s_g=\sum_t M_{\pi_g(t),t},
$$

where $t$ runs over all ambient indices. Compute [both columns](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalShiftedColumn.lean)
and test their reordered difference for slot row membership using the
radical Gram matrix. With the supply guard,
[`query_generatorRows_of_shifted`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryShiftedRows.lean) supplies the rows
for [the determinant comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratorDeterminant.lean). This still requires
the arithmetic path interpretation and the estimates or cancellations
for the radical and irreducible contributions.

### Paired expansions at each slot

Fix a product pair and a slot $j$. For a tensor coordinate $t$, let
$g(t)$ be its [simultaneous index](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalSlotOrderLookup.lean). It suffices to show

$$
s_{g(t)}=C_j(g(t))+\sum_{r<k_j}F_{jr}(t),\qquad
s'_{g(t)}=C_j(g(t))+\sum_{r<l_j}G_{jr}(t).
$$

The column $C_j$ is arbitrary and common to the two sides. The lists
of weighted rows are independent. For each list,
[`ShearFamily.expansion`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnShearFamily.lean) takes the scalar identity
and the bounds, weighted shear factorization and two matrix identities
$H(W)=0$, $D H(T)=hI$ for each term. The [common column cancels](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnShiftedRadicals.lean).
Supplying both expansions at every slot gives the
[shifted row test](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPairedExpansions.lean). Finding the actual expansions
of the global sums remains open.

### Determinants from finite shear presentations

For a fixed product pair, choose a common column $C$ and two lists
of residual rows in tensor order. Use the same $C$ and lists at
all slots. The [expansions](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnShearExpansion.lean) must give both shifted
sums entry by entry. For each term $D$ at each slot, assume a
[finite presentation](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnShearPresentation.lean) exists. Its code can vary
with the term and slot. It must give balanced counts, a reversal
of decorated moves, the shear action on raw values and
$D=W^\top F$, where $F$ divides each raw row by its ordinary
arrow count. These hypotheses give the row tests after cancelling
$C$.

Use these expansions for the [generator products](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnShearGenerators.lean) in
the ranges above, through the first selected dimension. With
the ordinary supply guard, the two generator cuts with common
$c,\delta$ and both mean restrictions,
[`query_determinants_of_shears`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryShearDeterminant.lean) gives equality of
the selected dimensions and of the projected test determinants.
Constructing the cuts and their restrictions, splitting the actual
arithmetic traces and realizing every required presentation remain
open.

### Determinants from residue expansions

For each pair of shifted columns $X,Y$ in the [generator ranges](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueGenerators.lean)
above, take the row $(X-Y)^\top$ in left slot order. At each
tensor slot, assume a [finite expansion](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueExpansion.lean) of that
row into left multiples of trace-weighted residue sums inserted
at the slot. The length and parameter of the list may depend on
the slot and the three exponents. The polynomial, operator and
record readers stay fixed.

Each [record](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueFactor.lean) requires coefficients integral at $q$.
For an occupied piece, its operator reader $V$ must preserve the
identity and satisfy $V(GZ)=V(G)V(Z)$ and $V(ZG)=V(Z)V(G)$ for
every label unit $G$ and every code $Z$ at the scaled precision.
The outside operator $O$ must commute with each $V(G)$.
An [empty piece](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnResidueSlot.lean) contributes zero.

Assume the ordinary supply guard, two [generator cuts](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratorDeterminant.lean)
with common $c,\delta$ and preservation of the actions by $K,T$,
and both mean restrictions. Given these expansions through the
first selected dimension, [`query_determinants_of_residues`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryResidueDeterminant.lean)
equates the selected dimensions and the projected test determinants.
It remains to construct the cuts and restrictions and prove the
expansion identities and record conditions for the arithmetic traces.

### Determinants from finite trace approximations

Let $m$ be the sum of the two cut dimensions and $k$ the
first selected dimension on the coarse side. For every
degree $0 \le n \le k$, extend $K^n+(K^n)^\dagger$ and $T$
separately on both sides. For their [power products](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTraceProducts.lean)
with $0 \le i \le 2m^4$ and $1 \le j \le m^2$, give each
section of each tensor slot a valid residue list meeting
the [computed trace tolerance](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTraceApproximation.lean) throughout that section.
The lists can vary across sections and exponents.

Under the ordinary supply guard, two [generator cuts](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratorDeterminant.lean)
with common $c,\delta$ and both mean restrictions,
these [generator tests](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnTraceGenerators.lean) imply equality of the selected
dimensions and of the projected test determinants by
[`query_determinants_of_traceApproximations`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTraceDeterminant.lean).
Constructing these inputs for the arithmetic traces remains open.

### Determinants from shared multiplication tables

For the two [generator cuts](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGeneratorDeterminant.lean), choose paired families on
the selected spans. Give them the same [three tables](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPowerTestTables.lean) for
right multiplication by $K,K^\dagger,T$ on one side and the
corresponding operators on the other. Expand $T$ and its
counterpart with the same coefficients. The cuts provide the
commutation required to [build both slot models](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotSpanModel.lean).

For two actions with the same group multiplication, it suffices to
expand $K$ and $T$ with common coefficients if the same permutation
$\sigma$ pairs the generators with their adjoints in both actions.
Indeed, if $F_i^\dagger=F_{\sigma(i)}$ and $K=\sum_i a_iF_i$, then
$K^\dagger=\sum_j a_{\sigma^{-1}(j)}F_j$. The
[weighted adjoint identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalWeightedAdjoints.lean)
holds as a pairing of the two sums even for a singular form. With a
nonsingular metric, [translation of the three coefficient vectors](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalActionAdjointTables.lean)
supplies all three tables.

At every slot, prefix and tail, weight both regular actions
by any common column with vanishing sums on all translates
of proper radicals. Compress each weighted action to its
selected span. The [slot tests](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSlotFamilyTests.lean) require the resulting
traces on corresponding generators to agree. This one
family of tests covers every degree and exponent pair.

Under the ordinary supply guard, with common $c,\delta$ for
the cuts and both mean restrictions,
[`query_determinants_of_tables`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTableDeterminant.lean) equates the selected
dimensions and projected test determinants. The arithmetic
application still needs these data and the slot identities.

### Choosing auxiliary cuts for each correspondence

At a model point satisfying the supply guard, fix the two coarse
marked spaces. For each degree from zero through the first
selected dimension, let $x,y$ be the target projected moments.
Seek paired matrices with common weights whose two weighted
projected traces approximate $x,y$, each with error at most
$1/D$ for $D=2\,\mathrm{den}(x)\,\mathrm{den}(y)+1$.

After choosing a degree and a list index, choose two auxiliary
generator cuts. They must share $c,\delta$ within that pair.
Give both mean restrictions to the coarse matrices and the
[shared tables and slot tests](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTableDeterminant.lean) for those cuts. The
degree-one trace comparison for each index makes the two
weighted traces equal. [Rational separation](Lean/IPRADerivations/Analysis/RationalArithmetic/PrimeDivisibility/RationalCommonApproximation.lean) now
equates the target moments.

[`query_determinants_of_correspondences`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCorrespondences.lean) uses
[these moment comparisons](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalProjectedMomentModels.lean) to equate the selected
dimensions and projected test determinants. Constructing the
paired approximations for the arithmetic query remains open.

### One projected product for all primes

Fix a dominant generated model and the ordinary query at the cutoff.
Choose positive rank $r$, dimension $v$, degree $e$ and mesh parameter $M$.
The rank must satisfy $r\le v$ and the ordinary rank fraction test.
Let $g$ be the projected determinant of one marked test, $y$ a nonzero
rational factor, $Q=gy$ and $Z$ the prescribed lift.

For the real estimate, present $g$ as the Gram determinant of a
nonsingular frame with positive weights. Bound the squared column
norms by the short ratio $S$ on the first $er$ columns and the
auxiliary ratio $A$ on the remaining $e(v-r)$ columns. Both ratios
are determined by the query. Hadamard and $|y/Z|\le 1$ give
$$
  0 < |Q/Z| \le S^{er} A^{e(v-r)}.
$$

Let $N=1+\mathrm{far}+\operatorname{den}(Q)$ and let $X$ be the
product with the least sampled order $o_p$ at each prime below $N$.
Only primes below $N$ dividing
$|\operatorname{num}(X)|\operatorname{den}(Q)$ need a local check.
Among those, a prime outside the small nonsplit set is automatic
if it does not divide $\operatorname{den}(Q)$.

At each remaining prime use the original projected matrix or
choose a new one $B$ with the correspondence comparisons above.
In either case $\det B=g$. Find two nonsingular matrices $U,V$
such that $UBV$ is integral at $p$ and
$$
  o_p + v_p(\det U)+v_p(\det V)\le v_p(y).
$$
Taking determinants gives $o_p\le v_p(Q)$. Thus $Q/X$ is a nonzero
integer and $|X/Z|\le |Q/Z|$. The prescribed pair $(X/Z,Z)$ now
has both the required real estimate and the sampled prime estimates.

The theorem [`rh_of_integral_products_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryIntegralProduct.lean) combines these steps.
It still requires the ranks, the real frame and multiplier, and the local
matrices with their comparison and integrality proofs in every such model.

For diagonal changes of basis, [`MarkedTest.changes_of_entries`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryEntryOrders.lean)
checks the two lists of multipliers directly. Each nonzero entry
of $B$ must offset the combined valuations of its row and column
multipliers. The cost only uses the sums over the lists.

### Keeping the metric and basis in the comparison

The projected determinant can also be one factor of a larger Gram
determinant. Write $m=ev$, let $A$ be the marked operator of size $m$
and choose a metric factor $H$. Require $HA$ to be symmetric positive
definite. Give $er$ independent columns of squared length at most $S$
in this form and bound its diagonal by $A_{\rm aux}$. Complete the
columns with coordinate vectors to obtain $Y$. The real product is now
$$
  Q=y\det(Y^{\mathsf T}HAY)
   = y\det H\det A(\det Y)^2.
$$
The two column bounds and $|y/Z|\le 1$ give the required estimate.

At a comparison prime replace $A$ by a marked operator $B$ of equal
determinant and $H$ by a nonsingular $K$. Set $G=Y^{\mathsf T}KBY$.
In each row take the least valuation of a nonzero entry and scale by
the inverse prime power. Repeat on the columns of the resulting matrix.
Write $c$ for the sum of the valuations of the scaling factors.
The scaled matrix is integral, so $v_p(\det G)\ge -c$. One can first
replace $G$ by $UGV$ and add $v_p(\det U)+v_p(\det V)$ to $c$.

The local inequality becomes
$$
  o_p + v_p(\det K) + c \le v_p(\det H) + v_p(y).
$$
Both Gram determinants contain the same squared basis determinant.
Cancelling it and using $\det A=\det B$ gives $v_p(Q)\ge o_p$.
Theorem [`rh_of_gram_products_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGramProduct.lean) makes this reduction.
The ranks, marked operator, metric, short columns, multiplier and
local cost bounds still have to be supplied.

### Prescribing the multiplier from the entries

There is also a construction without local choices. Take the Gram
matrix $B$ of the completed basis in a fixed positive definite form.
For $N=1+\mathrm{far}+\operatorname{den}(\det B)$ form
$$
   y = \prod_{p<N,\ p\ \mathrm{prime}} p^{o_p+c_p(B)},
$$
where $c_p(B)$ is the signed row and column cost above.
Below $N$ the scans prove $v_p(\det B)+v_p(y)\ge o_p$.
Above or at $N$ the determinant has nonnegative order, $v_p(y)=0$
and $o_p\le 0$. Thus all local inequalities hold by construction.

In [`rh_of_scan_estimates_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryScanProduct.lean) it remains to find the ranks,
metric and initial short columns meeting the same real bounds and
prove $|y/Z|\le1$. This last estimate depends on the entries of
the completed Gram matrix. The scans can lose divisibility that
would only be visible after a change of coordinates.

### Signed orders of the selected lattice

For a grid, let $W$ be the measured matrix of selected columns,
$r$ its rank, $v$ the ambient dimension, and $c$ its common clearing.
Let $\mu_p$ be the sum of the signed Smith orders of $W$.
Writing $W=S_p R_p$ with $R_p$ a square row lattice basis and
$S_p$ integral at $p$ gives
$$
 g=\left(\frac{\det(W^t W)}{c^{2r}}\right)^e,\qquad
 v_p(g)=e\left(2(\mu_p-r v_p(c))+v_p(\det(S_p^t S_p))\right).
$$
The last determinant is nonzero and its order is nonnegative.
It need not be a unit. The cyclic cap gives $|g|\le 4^{fer}$,
where $f$ is the number of places. With $N=1+\mathrm{far}+\operatorname{den}(g)$,
take
$$
 y=\prod_{p<N,\ p\ \mathrm{prime}}p^{o_p-2e(\mu_p-rv_p(c))}.
$$
Then $gy$ meets all sampled orders. The sufficient scalar test in
[OrdinaryQueryCosetProduct](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCosetProduct.lean) asks for a grid and a positive
degree in each dominant generated model such that
$$
 |y/Z| \le (k S)^{er} A^{e(v-r)},
$$
where $k$ is the source allowance before cyclic differences,
$S$ the sampled short ratio, $A$ the auxiliary ratio, and $Z$ the chosen lift.
This bound is open. The source lattice by itself does not give the
local divisibility of the lifted columns.

#### Using the local inverse on the lift

The alternative [`rh_of_coset_stacks_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCosetStacks.lean) keeps the lifted
polynomial tables. Each short coefficient slice factors as $E_j W$
with $p^{-w}E_j$ integral. The same $R_p^{-1}$ on the right works
for every slice on both sides since $W R_p^{-1}$ is integral at $p$.
Its determinant has order $-\mu_p$. The paired norm identity now
gives order at least $2m(rw+\mu_p)$ for degree $m$. For threshold
$t$ and scheduled graph allowance $b_p$, it suffices that
$$
 r t-b_p \le r w+\mu_p.
$$
One may always use $w=t$ since $\mu_p\ge-b_p$.
When the inequality has slack one may lower the exponent in the
coefficient tests. The orbit, rank, and graph allowance come from
the grid. Constructing compatible trace and polynomial data, checking
the real column and correction bounds, and proving the local factor
and coefficient tests are still necessary for this criterion.

### Testing the two coefficient costs

In [`rh_of_coefficient_costs_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryCoefficientCosts.lean), pack all the short coefficients of each polynomial table into one matrix. At a requested order t use s = t + σ, where σ is the last Smith order of the measured source. Write c for the scheduled fee and k for the selected rank. Accept when the two least determinant costs at s sum to at most 2c + 2kσ. The two changes may differ.

The earlier map test implies this comparison. If the maps have order w ≤ t, clear the source at σ + t − w. Above σ the net gain is constant, so the signed surplus pays for the difference. If w ≥ t, clear at σ. This leaves the auxiliary coefficient tests, the field, the three nonzero factors and the real column estimates to verify.

### A volume row determined by the prime threshold

For [`rh_of_exact_volume_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryGlobalFees.lean), let e be the degree, P the positive power, h = eP, r the selected rank, u the auxiliary rank and Q = U^P. For each prime take the threshold t from the existing two-branch program, the index allowance i, and gamma row G. The volume fee is

    2hr t − 2e i − u G − νₚ(Q) − h(u νₚ(g) + νₚ(v)).

Substituting this value gives equality in the multiplier comparison at the requested threshold. In particular no rounding or choice of a local polynomial lift enters that comparison. This only settles the prime tests. The real logarithm bound and the weighted sums for both rows must still hold at the same parameters.

### Six parameters for the ordinary determinant test

The equivalence in [`six_iff_multiplier`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQuerySixParameters.lean) keeps the base mesh B = m + 1, power p = P + 1, selected rank r, nonzero rational U, degree e and column count k. The parameters must satisfy the original rank fraction and real logarithm bound. The remaining finite condition is one signed prime sum.

Write h = ep, u = k − r and Q = U^p. With the full number of copies at width one, take threshold t and index allowance i at each prime. The combined row there is

    R = 2hr t − 2e i − νₚ(Q).

For the original weights w, put a = K·scale.U and b = K·h·H, where K is the denominator and H is the gamma allowance. Write J for the volume allowance. The gcd d of w gives the attainable gamma total X = d·⌊b/(ad)⌋ when ad is positive. A signed Bézout row realizes X. All weights zero give X = 0, and when a = 0 the allocation drops out. The finite condition becomes

    a Σ w R ≤ K h J + u a X.

Both directions keep the original range and precision. To apply `rh_of_six_at_cutoff` one still has to find the six witnesses satisfying these inequalities at the same time in every dominant generated model.

### The rational unit at full rank

The theorem [`rh_of_eventual_unit_class`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUnitEndpoint.lean) uses the diagonal query with base mesh, rank, width, degree and norm all one. The price fixes the observation mesh and horizon. The remaining natural inequality is

    E D H (m X + S a c p) ≤ D S H m c J + E D Y + E S H F (4 ℓ + 9 U).

Here m is the lift count, c the total place count, a the cutoff times the base, and p the logarithm numerator of the exceptional prime. E is the level power and J is the scaled period jet. D is the clearing denominator, S and F are the factorials of the far cutoff and horizon, and H is the squared base logarithm denominator. X is the class-one sum up to the far cutoff. Y retains the weighted loss through the exceptional prime. The level and loss allowances are ℓ and U.

The extra two units of U come from using full rank. The conversion from the signed inequality preserves the slack. This choice gives a sufficient condition for ordinary RH. The inequality still needs a proof beyond one primitive recursive bound in the query coordinate.

The [single-list reduction](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFirstCover.lean)
and its [simultaneous version](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryStageCovers.lean)
allow the proof to use exhaustive lists of representatives. In the
generated model the first projection supplies the query, and the
second supplies a common cutoff for the lists. At the
[selected level](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRankData.lean)
the [rank comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRankCovers.lean)
allows all ranks from one through the seventh power of the query cutoff. The theorem
`eventual_unit_iff_rank_covers` proves equivalence to the eventual
unit inequality above. The extra cutoff can be used to construct the lists
and query them. The inequality itself still refers only to the
original coordinate. In particular, counting these representatives
does not by itself bound the prime sum X in the displayed inequality.

### The phase table gives a positive integer

The theorem [`phase_gram_integer`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPhaseIntegral.lean) applies to the selected columns of the phase table under the supply hypothesis. Write f for the number of places, r for the selected rank and A for the source allowance. If g denotes the Gram determinant of the measured columns, then

    denominator(g) = 1,     1 ≤ numerator(g) ≤ (A · 4^f)^r.

The upper bound includes the square of the group order times the grid denominator. Integrality uses the zero cost of the level map and zero augmentation precision, then the divisor bound for that same selection. This does not establish the larger prime orders required in the signed comparison.

### Removing the two special residue classes

By [`unit_class_of_ordinary`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryUnitOrdinary.lean), the rational unit test follows if its inequality holds after deleting primes congruent to 1 or −1 modulo the lift count from both sums up to the far cutoff. The loss from the exceptional prime is retained in full. Each deleted prime has a nonpositive signed contribution. Controlling the signed contribution of the remaining primes is still open.

### Prime orders of the phase determinant

Under the supply hypothesis the phase selection has graph divisor one, so its row lattice order is nonnegative at every prime. By [`phase_orders`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPhaseOrders.lean), a multiplier supported below the far cutoff then suffices at every prime. The sum of its order and the order of the powered Gram determinant exceeds or equals the prescribed order plus the power times the residual Gram order. The remaining size comparison must control the multiplier as well as the determinant.

### A bound for primes near the cutoff

The inequality [`pay_cutoff_exact`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalPrincipalCutoffLoss.lean) compares the principal contribution and the loss at a single prime. Its sufficient condition includes the truncated difference between the far cutoff and the prime. Each partner has a minimum weight, which gives this same factor for every power of the prime. It can therefore be kept through the sum over places. Applying the bound to enough primes to settle the full comparison remains open.

### A single size comparison for the phase product

Let g be the measured phase Gram determinant, e a positive power, T the product of the three allowed level factors, X the prescribed multiplier and Y the chosen lift. The product used in [`rh_of_phase_price_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPhaseProduct.lean) is (g^e/T)·X. Its rank and local comparisons follow from the supply hypothesis. For grid scale C, the reserve R satisfies C² R ≤ A, where A is the source bound. Write s and a for the sampled short and auxiliary ratios, r for the selected rank and v for the number of columns. The remaining sufficient inequality is

    |X/Y| ≤ T · (R s)^(e r) · a^(e (v−r)).

The grid and the positive power may depend on the dominant generated model. The implication leaves the existence of such choices open.

### Paying the phase comparison on a common mesh

The theorem [`rh_of_phase_balance_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPhaseBalance.lean) fixes the power and compares the signed sum over the remaining primes with the column costs. The reciprocal estimates preserve the savings from the level factors and the unused grid power. The hypothesis still asks for a grid and sampling parameters satisfying this inequality in each dominant generated model.

### A full-rank product with one free mesh

The implication [`rh_of_divided_balance_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryDividedBalance.lean) uses the prescribed product divided by the level factors. Set both rank and dimension to the denominator of the sampled base logarithm. The auxiliary exponent then vanishes and the entire cyclic allowance remains. It suffices to exhibit a positive mesh satisfying the stated arithmetic inequality in every dominant generated model. No such choice is assumed to exist unconditionally.

### An ordinary frame and its reductions modulo prime powers

In [`rh_of_frame_tests_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryFrameProduct.lean) the real estimate concerns the Gram form of WᵀV for the span table W and the marked inclusion V. At a prime p where W is integral, a factorization through s columns modulo pʲ contributes at least 2j(k − s) to the order of the frame determinant on k marked columns. The estimate also accounts for the original Gram volume and the chosen completion of the short columns. The existence of a table and columns satisfying all these estimates remains a hypothesis.

### Proportional pairings on the short columns

In [`rh_of_paired_tests_at_cutoff`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryPairedProduct.lean) the real product uses a single completed basis and a multiplier from a compressed operator. At each comparison prime p one may choose a different lift Z and form D. The pullback ZᵀDZ must equal the reference pairing times a scalar ρ. The local estimate then uses only Z on the initial short columns X, a denominator for Z, the cost of D on the saturated span, and a scalar correction for ρ. The proof still needs inputs that meet the real estimates and all of these prime tests simultaneously.

### Weighted evaluations at a comparison prime

The construction in [`pairedPrime_of_twisted_evaluations`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryTwistedEvaluations.lean) keeps the reference lift V and its ambient form G. Each column of the reference map B is a weighted sum. Its evaluation against GV factors through a common source L. In each summand table the second factor is shared by both real coordinates of a complex coordinate. Once complex scaling makes the first sums agree, the local pairing can be computed on the weighted evaluations Z with the scaled inverse of the common metric H. The correction ρ is the quotient of the squared norms of the two scalars.

The local test needs scaled dual columns for H, a denominator for Z, and table congruences after restricting L to the short columns X. All congruences use the same right matrix with u rows. A row whose weights need pᵃ to clear their denominators needs a + l digits for a final comparison modulo pˡ. The integral comparison matrix then gives the gain 2l(er − u). The test still needs arithmetic data satisfying these conditions, including the normalization of the first sums. It does not establish the real bounds or the existence of such data for all comparison primes.

### Real bound for a weighted comparison map

In [`short_basis_of_assembly`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryAssemblyEstimate.lean) the same column lists used for the prime tests define a map B. At position j take the j-th term of each column, using zero past the end of a list. If all lengths are at most N and every resulting map has squared operator norm at most t, the sum has squared operator norm at most N²t. The proof compares each mixed term with the two corresponding diagonal terms. The estimate also holds for the metric adjoint.

The comparison operator cBB* therefore has norm at most cN²t for positive c. With a nonsingular pairing the corrected determinant on k columns is nonzero and its absolute value is at most (cN²t |R|)ᵏ. The logarithmic test charges twice the logarithm of N per column and one rounding unit for the entire reciprocal ceiling. The two length caps can be checked on V and VX in the ambient metric.

The test for individual components allows an empty slot or a map from a single tuple component to a single weighted class. Such a map can be bounded after fixing its first factor. This avoids a dimension factor for the other components. The application still needs a common indexing of the actual terms, bounds on their number and norms, the two ambient length estimates and a verification of the scalar inequality for the same data as the prime tests.

### One representative per term

The construction used in [`reference_estimate`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryQueryRepresentativeEstimate.lean) places each contribution in a single class. Suppose the stabilizer has order q and the class metric has weight 1/q. Multiply the transported contribution by q. When paired against an equivariant value, the weight cancels q and the isometry cancels from the two arguments. For squared lengths the factor is q²/q = q. The proof only needs this pairing and a norm bound, so it does not require a sum of all transporters to produce an invariant vector.

The tensor construction computes the first table by fixing a vector and inserting its contraction into one tuple component. The input test on the full tensor map is independent of that vector. The second factors depend on the component and the second tensor coordinate. These factors survive contraction and insertion. Normalization is checked on the sum of the first tables. If there are N terms, the orders are at most g and the squared norm of each local map is at most t, the squared norm bound for the sum is N²gt.

To use the result for the ordinary query one must still supply the actual class and tensor data, equivariant values, the uncontracted evaluation identities, the common normalized sum and its rank test, and the numerical bounds. The corresponding comparison primes require their own local arithmetic and congruences.

### A local obstruction to a power annihilator

Over $\mathbf F_p$ with $p$ prime, consider a reduced matrix
$C=A_k\cdots A_0 B$ in prime dimension $n=1+t$ with $t\ge 1$.
The [nonempty word](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLineWord.lean) allows a different factor at each
step. Every $A_i$ kills the first coordinate line, $B$ preserves it
and all factors act invertibly on the tail quotient.

For a monic $H$ of degree $d$ over $\mathbf F_p$, the conditions
$j\ge 2$ and $jd=n$ force $H(C)=C+aI$. With $a\ne 0$ the line
action is invertible. With $a=0$ the quotient action is invertible.
Thus [the reduced matrix satisfies $H(C)^j\ne 0$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedPrimeAnnihilator.lean).

### From a finite modulus to the line word

Let $M$ be a square matrix modulo $Q\ge 2$ and $p$ a prime divisor
of $Q$. Suppose $(M\bmod p)R=RC$ and $LR=I$ for the word $C$ above.
[Reduction](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedHornerReduction.lean) and [restriction to this frame](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedHornerIntertwine.lean)
give

$$
H(M)^j=0\bmod Q \quad\Longrightarrow\quad H(C)^j=0\bmod p.
$$

Thus [`reduced_word_no_power_annihilator`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedReducedLineWord.lean) excludes
the left side for monic $H$, $j\ge 2$ and $j\deg H=n$, where $n$ is
the prime dimension of the frame. The other coefficients can use
arbitrary natural representatives.

### Rational Cayley–Hamilton in variable dimension

The [integer schema](Lean/IPRADerivations/Algebra/CayleyHamiltonGeneral.lean) fixes the size in Lean.
The [closed rational theorem](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCayleyHamilton.lean) quantifies over $A$ and $m$
inside iPRA. Write $\bar A$ for the Gaussian rational embedding of $A$.
Let $c_i$ be the real part of the coefficient of $X^{m-i}$ in
$\det(XI-\bar A)$. Then $c_0=1$ and the [matrix Horner evaluation](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalHornerTrace.lean)
satisfies

$$
H_0=0,\qquad H_{i+1}=H_i A+c_iI\quad(0\le i\le m),\qquad H_{m+1}=0.
$$

The last equality follows by [testing the trace against every matrix](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCharacteristicIdentity.lean).

Over $\mathbb{Q}(i)$, the [column-replacement recurrence](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/GaussianCharacteristicColumnRecurrence.lean) yields variable-size Cayley–Hamilton directly without trace pairing in [`cayley_hamilton_cell`](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/GaussianCharacteristicCayleyHamilton.lean). For integer-cell tables, [`isIntCell_polynomial`](Lean/IPRADerivations/Analysis/Polynomials/CompanionMatrices/GaussianCharacteristicInteger.lean) proves all characteristic coefficients are integer cells, and [`packed_cayley_hamilton`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedCayleyHamilton.lean) descends directly to packed matrices modulo any $Q \ge 2$ (prime or composite), giving `liftedPath_not_intertwined_power`.

### Reduction at a prime power

Let $p$ be prime. If the entries of $A$ have denominators prime to $p$,
the same holds for [all characteristic coefficients](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCharacteristicIntegral.lean).
For $k\ge 1$, [entrywise reduction modulo $p^k$](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedRationalEntries.lean)
preserves addition, multiplication and scalar matrices. It therefore
commutes with [each Horner step](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedRationalHorner.lean). In particular,
[`local_cayley_hamilton`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedRationalCharacteristic.lean) gives

$$
c_0\equiv 1,\qquad \sum_{i=0}^m c_i\, A_k^{m-i}\equiv 0\pmod{p^k},
$$

where $A_k$ is the packed matrix and each coefficient is read modulo
$p^k$. The same reduction works for any monic annihilator with
$p$-integral coefficients at any positive precision.

### Checking the raising steps separately

For $C=A_k\cdots A_0 B$ modulo $Q\ge 2$, fix a prime divisor $p$
and $V=e_i$. Assume $BR=I$ modulo $Q$ and $BV=VD$ modulo $p$.
Each [individual step](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameRaisedReduction.lean) must satisfy, modulo $p$,

$$
U_rV=1,\qquad A_r=(I-V(U_r-V^\top))(I-VV^\top)=I-VU_r.
$$

The rows may vary. The [nonempty product](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedResidualWord.lean) before $B$
equals $I-VU_k$ modulo $p$. A coordinate row other than $V^\top$
detects nonzero powers [without a quotient basis](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameRaisedWord.lean).
In prime dimension $m=j\deg H$ with $j\ge 2$ and $H$ monic,
[`raisingSteps_no_power_annihilator`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameRaisedAnnihilator.lean) gives
$H(C)^j\ne 0\bmod Q$. The application still needs these step identities
for the arithmetic matrix.

### Explicit lifts from the row test

Fix $V=e_i$ and let $\Delta=I-VV^\top+pVV^\top$ modulo $Q$.
For a prime divisor $p$ of $Q$, each bounded row $U_r$ with
$U_rV=1\bmod p$ determines a [lifted shear](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameShearLift.lean) $J_r$
using the least residues of its entries. The [path](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameLiftedPath.lean) uses
$A_r=J_r^{-1}\Delta$, so $A_r\bmod p=I-VU_r$ follows from the row test.

The [adjacent-lattice square](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedResidualIntertwine.lean) $\Delta B=C\Delta\bmod Q$
implies $(I-VV^\top)BV=0\bmod p$, hence $B$ preserves the line modulo $p$.
If $BR=I\bmod Q$, $W=A_k\cdots A_0 B$, $H$ is monic and $m=j\deg H$
is prime with $j\ge 2$, [`liftedPath_no_power_annihilator`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameLiftedObstruction.lean)
gives $H(W)^j\ne 0\bmod Q$.

For scalar translates it suffices that $m\ge 2$. Keep the path, square
and right inverse above at $Q=p^t$ with $t\ge 1$. If a $p$-integral
rational matrix $A$ reduces to $W$, [`liftedPath_translate_nonzero`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameRationalPath.lean)
gives $(A+aI)^j\ne 0$ over the rationals for every $p$-integral $a$
and every $j\ge 0$. Indeed, [reduction of a zero power](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedRationalTranslation.lean)
would contradict the scalar shift test modulo $p$.

If $m$ is prime, [`liftedPath_no_proper_power`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameCharacteristicPower.lean)
therefore excludes [a coefficientwise identity](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalCharacteristicPower.lean)
$\chi_A=H^e$ with $H$ monic over $\mathbb{Q}$, $e\ge 2$ and $e\deg H=m$.
Indeed $H=X+a$ and $e=m$, so [`prime_power_shift`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPrimeCharacteristic.lean)
gives a $p$-integral $a$ with $(A+aI)^m=0$. Applying this test still
requires identifying the arithmetic path and square and showing that
the factorization under consideration yields such a power.

### A translated determinant over a field

Let $E/\mathbb{Q}$ have degree $h\ge 1$. Take $A\in M_m(E)$ and $Z\in E$.
In the regular representation, take $T=tI_h-Z$. Assume
$\det_E(TI_m-A)=(T+Z)^m$ at the $mh+1$ rational grid points $t$.
The [rational determinant](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockCharacteristic.lean) of the
[translated pencil](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockTranslation.lean) then equals
$(t^m)^h=t^{mh}$ there. Interpolation and Cayley–Hamilton yield
$(A+I_m\otimes Z)^{mh}=0$ by [`fieldPower_nilpotent`](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldPower.lean).

For $m\ge 2$ put $X=A+I_m\otimes Z$, let $b$ be its clearing exponent
at a prime $p$, and work modulo $Q=p^{1+\ell+bmh}$.
The [cleared projection](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedClearedProjection.lean) uses
$HJ=p^\ell I_m$ and $p^bYH=H(r\,\widehat X)$, where $\widehat X$
is the reduction of $p^bX$. The matrix $X$ may have denominators
divisible by $p$. If $X^{mh}=0$ then $Y^{mh}=0$ modulo $p$.

The [path test](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FramePrimitivePath.lean) requires the lifted path
and closing square above and $Y\equiv rW+sI_m\bmod p$ with
$(r,s)\not\equiv(0,0)\bmod p$. This precludes a zero power, so
[`no_fieldPowerGrid`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameProjectedPower.lean) excludes the grid
identity.

At the same precision, let $L$ be a common left eigenrow of the basis
multiplication matrices with $Lu\equiv1\bmod Q$ for the unit column $u$. Both must
be $p$-integral. Set $F=I_m\otimes L$, $G=I_m\otimes u$ and
$C_0=F\widehat XG$ modulo $Q$. The construction
[`evaluation_projection`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedEvaluationProjection.lean) uses

$$
UV=p^\ell I_m,\qquad p^bYU=U(rC_0)
$$

to take $H=UF$ and $J=GV$. With the path hypothesis,
[`evaluation_no_fieldPowerGrid`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameEvaluationPower.lean) rules out
the grid identity.

For $h=sd>1$ and $s\ge 1$, a root of exact period $s(d+1)$ modulo $p$
gives a [normalized cyclotomic row](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPowerEvaluationFactors.lean)
at every precision. The negacyclic case uses period $2h$.
[Tensoring the rows](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalTensorEigenrow.lean) preserves normalization
for integer multiplication tables. Given a factored conductor $M$,
[`Conductor.split_field_precise`](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalConductorField.lean) fixes a field and generator.
If $q$ is prime and $M \mid q-1$, [`PreciseRows.at_split_prime`](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalPreciseSplitting.lean)
supplies a normalized common eigenrow modulo $q^k$ at any precision.

For the original action $A$, let $T=FAG$. Give $p$-integral $U,V,W$
satisfying $UV\equiv p^\ell I$ and $WU\equiv UT$ at precision $Q$.
The matrix $T$ itself can have denominators. If $z=LZu$ is the scalar
evaluation of the shift, take the least power $r$ of $p$ with $rz$
integral at $p$. The pair $r,s$ with $s\equiv rz\pmod Q$ is primitive.
Then [`reading_translate`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedEvaluationReading.lean) constructs the
comparison for $Y=rW+sI$. A raising path for $W$ modulo $p$, with an
invertible closing map preserving the distinguished line, suffices for
[`reading_no_fieldPowerGrid`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameRationalPowerGrid.lean).
The precision may depend on $Z$.

For the ordinary level $q$ at $x$ and any bound $F$, choose a
prime $p>F$ by [`split_at_level`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceSplitPrime.lean) with
$p\equiv 1\pmod{4\cdot9239\cdot q}$. At this same prime the
[ordinary trace tables](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceEvaluation.lean) have a normalized
common eigenrow modulo $p^k$ at each precision $k$. The quadratic
factor uses a [lift of a square root](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/QuadraticLift.lean) of $-9239$.
The [closed theorem](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceSplitSentence.lean)
quantifies over $x,F$ in iPRA and places the prime before the precision
in the [row condition](Lean/IPRADerivations/Analysis/LinearAlgebra/Gram/RationalEvaluationPrecision.lean).

For a field quotient $KX=XA$ of dimension at least two with a rational
right inverse $Y$ of $X$, [transfer a vanishing power](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalBlockSimilarity.lean)
to the quotient before reduction. Given a normalized row at the
required precision, [`quotient_no_fieldPowerGrid`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameLocalRepresentative.lean)
excludes the grid for $A$ if the evaluation of $K$ is integral at $p$
and satisfies the path condition modulo $p$. The matrices $X,Y$ can
have denominators at $p$.

The [pointwise presentation](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalFieldPowerPresentation.lean)
assumes $b=ed$, $e\ge 2$ and $\det(TI-A)=C(T)^e$ at every field
element $T$, with $C$ monic of degree $d$. For prime $b$ this forces
$d=1$ and $e=b$. Write $Z=C(0)$. The substitution $T=tI-Z$ gives
the grid for the [quotient test](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FrameFieldPowerPresentation.lean).

Given such a quotient and section,
[`level_power_test`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTracePowerTest.lean) supplies a prime above
the chosen bound and a row at the precision determined by the quotient
and the proposed factor. The exclusion remains conditional on integrality
of the evaluated quotient and the path modulo that prime. Constructing
the quotient, identifying its local action and verifying both conditions
remain open. A formal coefficient identity in $E[X]$ still needs a proof
of the degree relation and an evaluation argument to give this presentation.

There is also a direct splitting test for $A$ of prime dimension $b$.
Give a nonzero proper field projector $P$ with $PAP=AP$. The
[prime-dimensional descent](Lean/IPRADerivations/Analysis/LinearAlgebra/Matrices/RationalPrimeSplitting.lean) selects one scalar $Z$.
For an exact field quotient $KX=XA$ of dimension at least two with
$XY=I$, [`quotient_prime_split`](Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/FramePrimeSplitting.lean) tests
the evaluation of $K$ at a normalized row for the precision determined
by $K + I \otimes Z$ and exponent $bh$. If that evaluation is
$p$-integral and satisfies the path modulo $p$,
then $A$ has a nonzero proper commuting projector.

On the ordinary trace order, [`level_split_test`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/OrdinaryTraceSplitting.lean)
supplies $p$ above the given bound and a normalized row at that precision.
The arithmetic construction still has to provide the quotient and
section and verify both conditions at the supplied row. The resulting
conjugacy of radical translates still needs an averaging argument.

### Open inputs

* Realize the good tuples as types in the actual representation.
  Prove the degree formula and orthogonality, or establish the
  displayed coefficient identity directly for the chosen seeds.
* Verify both numerical thresholds at the chosen primes and
  construct the coisometries for the
  [level comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalLevelAction.lean).
* Split the actual reductions, verify the nonzero pairing at the
  middle block and identify the functional after rescaling the chain.
* For the normalized matrix route, choose the off-diagonal entries
  and relate the matrices to the projected columns. At each prime, supply
  the unitary representation and frame, the allowed blocks and the
  selected addresses with a left inverse. For the trace route,
  construct the class permutations and local isometries, prove the
  slice law and the full moment bound, and check the frame scaling
  and commutation laws. Prove the one-sided trace comparison, for example
  by bounding the total squared error on scalar means or testing
  the original traces. The weighted diagonal criterion above
  remains an alternative.
* For the scalar correction, construct $Z,V,F$ and the split action.
  Prove the two norm bounds, the scalar comparison, the commutation
  and the identity-translate scaling. This route removes the selected
  addresses and their class laws from the hypotheses.

The unprojected Gram and second-moment bounds also remain open.