# A finite count for the ordinary RH character estimate

This is a mathematical proof plan for one of the [remaining estimates](GRH-CLAIMS.md#remaining-work-for-ordinary-rh).
The [original character bound](../../grh/Lean/grh/src/New/Spanning/Unfolding/Moments.lean)
is `sum_norm_reducedCharMean_sq_le`. Here we seek the factor of two
**at each level prime separately**. The argument uses only prime-field
arithmetic, finite sums and counts of ordered bases. The identification
of the actual reductions and the full iPRA counting argument are open.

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

The [covector bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadKrylovCount.lean)
`SpreadKrylov.count` is checked in iPRA. In dimension $L+1+k$ it
bounds the size of a labelled family by $p^k$. The hypotheses require
distinct covectors modulo $p$ at distinct list positions, common evaluations
of the covectors, and the prescribed pairings between the probe rows
and test vectors. The [injection](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadKrylovInject.lean)
uses the probe rows in reverse order. For the application above take
$L=2r$. We still need to derive these hypotheses from the entries of
the admissible bases.

For fixed $v,w$ compare two admissible bases. In either basis, $X^j v$
for $0≤j<r$ has the same prescribed leading coefficient on $e_{j+1}$
and no later coordinates. This fixes the first flag with all successive
generators. The dual argument with $w X^j$ fixes the last flag and its
successive generators. The change of basis is block upper triangular
with diagonal entries one outside the middle block. Modulo the first
flag, $X^r v$ fixes the vector $z$ up to a prescribed nonzero factor.
Likewise $w X^r$ on the middle quotient fixes the functional extracting
the $z$ coordinate. The middle diagonal block therefore fixes $z$ and
preserves $K$, with at most $p^{k^2}$ choices. The strict upper blocks
have at most $p^a$ choices. In total the number of bases is at most

$$
p^{n+k+k^2+a}=p^{n^2-a}.
$$

## Recover the bound

Over $s$ places the count for fixed $X,t$ is at most $p^{s(n^2-a)}$.
Multiplying by $|V|=p^{sa}$ leaves $p^{sn^2}$. A singular $n$ by $n$
matrix kills at least $p-1$ nonzero vectors. Each nonzero vector is
killed by exactly $p^{n(n-1)}$ matrices, by solving for one column.
The fraction of singular matrices is therefore at most $1/(p-1)$.
A union bound over the places shows $|G|≥p^{sn^2}/2$. Substitution
gives the desired bound of two for the squared class mean.

[The volume calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadDualVolume.lean)
in iPRA uses the vector and covector together with the two blocks as
labels, cancelling the probe multiplicity only after counting. It takes
the injection bound and the singular count as hypotheses.

The construction needs a finite enumeration of the split matrix
groups, the actual trace and action identities, the two cancellations
and the indicated injections in iPRA. It addresses only the character
term in the level tests. The Gram, residual and moment estimates have
separate hypotheses.
