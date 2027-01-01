# Single-place character packets by elementary matrix counts

Back to the [proof roadmap](README.md) and [progress log](progress.md).

## Scope and Lean status

This note gives a finite calculation of the two rational functions needed at one split prime using matrices over finite fields, weighted sums over flags, and cyclic Fourier sums. As of commit `d839a1135` (25 December 2026), the cyclic Ramanujan norm and invariance, the rational cyclic Ramanujan projector, the **primary norm identity** ([`ColumnPrimaryNorm.primary_norm`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryNorm.lean)), **companion strict-block cancellation** ([`ColumnCompanionCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompanionCancellation.lean)), the **unit-exponent marked Ramanujan packet budget** ([`ColumnPrimaryPacket.packet_budget`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryPacket.lean)), and **conditional two-sided radical annihilation** ([`ColumnRadicalCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalCancellation.lean)) are proved in iPRA. **Still open in iPRA:** proving `normalization p N` in `ColumnRadicalCancellation`, the multi-block allowed-packet flag pairing against `PlacePackets.tests`, and the Galois/representation-theoretic label obligations. [Primary norms by ordered frames](primary_frames.md) gives the prime-field proof of cancellation and the primary norm.

The following Lean results connect the calculation to the existing proof.

* `SpreadSplitFieldCensus` proves `Labels.Primitive.census_at` and `primitive_at` for the bounded root test. `SpreadSplitLabelCriterion.allowed_of_free` turns the intrinsic exclusion tests into acceptance by the computed list. [Primitive.allowed_of_selected](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitFieldAllowed.lean) proves inclusion for degree at least two and positive exclusion exponent.
* `SpreadSplitGreenDegree` defines `Green.table` using a rounded quotient. `Green.degree_formula` gives the exact value once a natural quotient witness is supplied. [`GaussianBinomial`](../../../Derivations/Lean/IPRADerivations/Combinatorics/GaussianBinomial.lean), [`QuotientUnits`](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/QuotientUnits.lean), [`ChineseRemainder`](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/ChineseRemainder.lean), and [`SquarefreeUnits`](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/SquarefreeUnits.lean) supply `Q`-factorial product divisibility via `[d + e choose d]_Q`, polynomial CRT unit-count multiplicativity `units p N H ≐ (p^d − 1) * units p e E`, and general squarefree unit divisibility `units p N H ∣ qFactorial p N` together with its `s`-tuple product factorization into `pw (qFactorial p N) s`.
* `Analysis.RationalTranslatedRank.budget` tests the identity value and an upper bound on the sum of squares. `Analysis.RationalOrthogonalPackets.budget_of_grouping` derives this budget for a sum of rational rows with prescribed weights and diagonal Gram matrix.
* `SpreadSplit.LabelPackets` and `OrdinaryInvolutionBounded.PlacePackets` specialize this result to the two lists of labels. `PlacePackets.function_tests` supplies `PlaceFunctions.tests`. The translate and tensor arguments use these budgets to build nested projectors with the required rank bounds.

The list and packet files are in `AnalyticNumberTheory/GRH/Completion`, and the rational matrix files in `Analysis/LinearAlgebra/Matrices`, relative to `pra/Derivations/Lean/IPRADerivations`.

The target here is the **rank estimate**. The proposed calculation also identifies the functions with the class functions used in the reference argument, given compatible finite-field choices. Other uses of the label types, including the Galois and base-level conclusions, require separate proofs.

## Inputs and normalization

Let $k=\mathbf F_p$, $p$ prime, and let $G_n=\mathrm{GL}_n(k)$ have order $m_n$. Use positive dimensions $n$, with $n\ge 2$ for the primitive selector. Write

$$
 m_n=p^{\binom n2}\prod_{i=1}^n(p^i-1),\qquad
 \langle f,h\rangle_n=\frac{1}{m_n}\sum_{g\in G_n}f(g)\overline{h(g)}.
$$

The order formula follows by choosing independent columns in order. The group enumeration used by the translate test puts the identity at index zero.

A label $c$ is a monic squarefree polynomial of degree $n$ with nonzero constant term. The **allowed** list excludes roots $x\in k^\times$ with $x^M=1$, for a positive integer $M$. The **marked** list further requires a root generating $\mathbf F_{p^n}^\times$. Such a root has full Frobenius orbit, so its monic degree-$n$ polynomial is irreducible. When $n\ge2$, it has no linear factor and hence every primitive label is allowed. The two selectors correspond to `one` and `Labels.Primitive.rootTest WordField.evaluation`.

For a label $c=\prod_i P_i$ with distinct irreducibles of degrees $n_i$, put

$$
 D_c=\frac{m_n}{p^{\binom n2}\prod_i(p^{n_i}-1)}.
$$

For either list $\mathcal S$ the desired identity value is $u=\sum_{c\in\mathcal S}D_c^2$. We seek the **unnormalized** rational function

$$
 F_\mathcal S(g)=\sum_{c\in\mathcal S}D_c\,\overline{\Xi_c(g)},\qquad
 F_\mathcal S(1)=u,\qquad \sum_{g\in G_n}F_\mathcal S(g)^2=m_nu.
$$

The reference group-algebra coefficient is $F_\mathcal S(g)/m_n$. The budget uses $F_\mathcal S$ itself. Each list may use just one packet, even when empty. Alternatively any partition stable under the unit actions described below gives orthogonal rational packet rows.

## A function supported on primary matrices

Fix a monic irreducible $P\ne X$ of degree $d\mid n$. Write $Q=p^d$ and $r=n/d$. A matrix is $P$-primary if $P(g)^n=0$. On this support $E_g=\ker P(g)$ is a nonzero vector space over $K=k[X]/P$, with $X$ acting by $g$. Define

$$
 a_b(Q)=\prod_{i=1}^{b-1}(1-Q^i)\quad(b\ge1),\qquad
 A_P(g)=
 \begin{cases}
 a_{\dim_K E_g}(Q)&g\text{ is }P\text{-primary},\\
 0&\text{otherwise}.
 \end{cases}
$$

In particular $a_1=1$. Distinct primary supports are disjoint by the polynomial Bézout identity. A matrix is $P$-primary exactly when its characteristic polynomial is a power of $P$, by Cayley–Hamilton and the fact that the characteristic and minimal polynomials have the same irreducible divisors. The direct kernel tests suffice for the count below.

### Cancellation on strict upper blocks

For invertible diagonal blocks $S,T$ of positive size summing to $n$, we claim

$$
 \sum_X A_P\begin{pmatrix}S&X\\0&T\end{pmatrix}=0.
$$

Both diagonal blocks must be $P$-primary, or every term vanishes. Conversely, when both are primary the whole block matrix is primary. Nilpotence of a block triangular matrix with nilpotent diagonal blocks follows by adding their nilpotence bounds.

Write $U=\ker P(T)$, $V=\ker P(S)$, of respective $K$-dimensions $c,j\ge1$. If $P(X)=\sum_i p_i X^i$, the upper-right block of $P(g)$ is

$$
 B_X=\sum_{i\ge 1}p_i\sum_{h=0}^{i-1}S^hXT^{i-1-h}.
$$

Projection of $\ker P(g)$ to the second coordinate has kernel $V$ and image the kernel of

$$
 D_X:U\longrightarrow \operatorname{coker}P(S),\qquad
 y\longmapsto B_Xy\bmod\operatorname{im}P(S).
$$

The cokernel is a $K$-space of dimension $j$ by rank-nullity. **The target is a cokernel** for general $S$. It is the first block itself if $P(S)=0$. The relation $SB_X-B_XT=P(S)X-XP(T)$ makes $D_X$ $K$-linear. Given an arbitrary $K$-linear $D$ to this cokernel, lift $P'(\alpha)^{-1}D$ on $U$ and extend it to a $k$-linear map $X$ on the entire second block, where $\alpha=X\bmod P$ denotes the field generator. Then $D_X=D$ by the displayed polynomial formula, since the projected restriction of $X$ intertwines the actions. The inverse exists by separability. The map $X\mapsto D_X$ is $k$-linear and onto, hence has equal fibers.

It remains to average $a_{j+c-\operatorname{rank}D}$ over $j\times c$ matrices over $K$. Fix the first $c-1$ columns $D'$ of rank $t$ and set $s=j+c-1-t$. Exactly $Q^t$ last columns lie in their span. Their total contribution together with the others is

$$
 Q^t a_{s+1}+(Q^j-Q^t)a_s
 =Q^j(1-Q^{c-1})a_s.
$$

Iterate this identity down to $c=1$, where the factor is zero. This proves cancellation, including the case when the diagonal blocks have arbitrary nilpotent parts. The `q`-falling factorials, rank-`r` finite-field matrix counts (with boundary values, transpose symmetry, column/row recurrences, and total count), last-column primary-weight identity, column-reduction recurrence, strict-block cancellation (`primaryRankAvg_strict_block_cancellation`), and fiber-weighted cancellation (`primaryRankAvg_weighted_fiber_cancellation`) are proved in iPRA in [`Combinatorics/FiniteFieldMatrixRank.lean`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FiniteFieldMatrixRank.lean).

### Norm of a primary function

Write ${b\brack j}_Q$ for the number of $j$-dimensional subspaces of $K^b$. Separating subspaces contained in a hyperplane from the others gives the recursion ${b\brack j}_Q={b-1\brack j}_Q+Q^{b-j}{b-1\brack j-1}_Q$. Thus by induction

$$
 \prod_{i=0}^{b-1}(1-Q^i z)=
 \sum_{j=0}^b(-1)^jQ^{\binom j2}{b\brack j}_Qz^j.
$$

Taking minus the derivative at $z=1$ gives $a_b=\sum_{j=1}^b(-1)^{j-1}j Q^{\binom j2}{b\brack j}_Q$. This uses only the ordinary product rule for finite polynomials. These identities (signed $q$-Pochhammer product, Cauchy's $q$-binomial theorem, subspace Möbius orthogonality and inversion, $q$-Vandermonde, the primary-weight sum $a_b$, and the cleared primary-norm identity $(-1)^{r-1} r Q^{\binom r2} a_r (Q^r - 1) = r |\mathrm{GL}_r(K)|$) are proved in iPRA in [`Combinatorics/SubspaceMobius.lean`](../../../Derivations/Lean/IPRADerivations/Combinatorics/SubspaceMobius.lean).

Expand one copy of $A_P$ in $\sum_g A_P(g)^2$ by this formula. A subspace counted by the Gaussian binomial is precisely a $g$-stable $k$-subspace $W$ of dimension $dj$ on which $P(g)$ vanishes. When summing the other copy, one may include nonprimary $g$ with zero weight. For fixed $W$, fix a complement. Sum over matrices with diagonal blocks $S,T$ and $P(S)=0$. Every $j<r$ contributes zero by strict-block cancellation. At $j=r$, only $W=k^n$ occurs, and $P(g)=0$. Such matrices constitute one conjugacy class with centralizer $\mathrm{GL}_r(K)$, since they are exactly the actions of $\alpha$ on a $K$-space of dimension $r$. Consequently

$$
 \frac{1}{m_n}\sum_g A_P(g)^2
 =\frac{(-1)^{r-1}rQ^{\binom r2}a_r}{|\mathrm{GL}_r(K)|}
 =\frac r{Q^r-1}=\frac{n/d}{p^n-1}.
$$

No classification or count of the possible nilpotent parts occurs here. The subspace-lattice contraction (`primarySubspaceWeightedSum_collapse`, `primarySubspaceWeightedSum_collapse_of_rankAvg`) and cleared primary `L²`-norm identity (`primaryL2Norm_cleared`) are proved in iPRA in [`Combinatorics/PrimaryFlagContraction.lean`](../../../Derivations/Lean/IPRADerivations/Combinatorics/PrimaryFlagContraction.lean).

## Irreducible factors and cyclic sums

Put $L_n=p^n-1$, choose $\gamma_n$ generating $\mathbf F_{p^n}^\times$, and write $\zeta_n$ for a primitive $L_n$-th root of unity. Frobenius acts on exponents modulo $L_n$ by multiplication by $p$. Its orbits are the nonzero irreducible root sets of degrees dividing $n$. For each such $P$, choose $e_P$ with $P(\gamma_n^{e_P})=0$.

For an exponent $b$ of full orbit length $n$, define

$$
 S_b(P)=\sum_{i=0}^{d-1}\zeta_n^{b e_P p^i},
 \qquad \tau_b=(-1)^{n-1}\sum_{P}S_b(P)A_P.
$$

These quantities depend only on the orbits of the two exponents. The factors $b$ index monic irreducibles of degree $n$ with nonzero constant term. Strict-block cancellation holds for every $\tau_b$. At the identity only $P=X-1$ contributes, with $d=1$ and $e_P=0$. Hence $\tau_b(1)=\prod_{i=1}^{n-1}(p^i-1)$.

For another exponent $b'$ of full orbit length, disjoint support and the primary norm give

$$
 \langle\tau_b,\tau_{b'}\rangle_n
 =\frac1{L_n}\sum_P\frac nd S_b(P)\overline{S_{b'}(P)}
 =\frac1{L_n}\sum_{e=0}^{L_n-1}\sum_{h=0}^{n-1}
   \zeta_n^{e(b-b'p^h)}.
$$

For the second equality group $e$ by its orbit, then in the $h$-sum the $d$ orbit elements each occur $n/d$ times. Cyclic orthogonality makes the answer the number of $h<n$ with $b=b'p^h\bmod L_n$. This is one for the same orbit and zero otherwise.

### Primitive packet alone

Unit exponents have full length since $0<p^i-1<L_n$ for $0<i<n$. Their orbits number $\varphi(L_n)/n$. Let $C_L(e)=\sum_{u\in(\mathbf Z/L)^\times}\exp(2\pi iue/L)$ denote the Ramanujan sum and set $D=\prod_{i=1}^{n-1}(p^i-1)$. Summing over unit exponents and dividing by $n$ gives the direct rational formula

$$
 F_{\mathrm{marked}}(g)=
 (-1)^{n-1}D\sum_{P}\frac d n C_{L_n}(e_P) A_P(g).
$$

The sum is real since negation permutes the units. Its identity value and normalized squared norm are both $D^2\varphi(L_n)/n$. For the norm one can also use the primary norm directly and $\sum_{e\bmod L}C_L(e)^2=L\varphi(L)$. The latter follows by summing the character of $u+v$ over $e$ and counting the unit pairs with $v=-u$. This version bypasses the entire flag calculation for the marked list.

## Squarefree labels by pairs of flags

For each factor $P_i$ of $c$ choose its degree $n_i$ and exponent orbit $b_i$ over $\mathbf F_{p^{n_i}}$. In this section $\tau_{b_i}$ means the preceding construction in dimension $n_i$. In any chosen order define

$$
 \Xi_c(g)=\sum_{\mathcal F:\,g\mathcal F=\mathcal F}
  \prod_{i=1}^s\tau_{b_i}(g\mid F_i/F_{i-1}),
 \quad
 0=F_0<F_1<\cdots<F_s=k^n,\quad \dim F_i/F_{i-1}=n_i.
$$

Every $\tau$ is a class function by its kernel definition, so the quotient bases do not matter. At the identity, the flag stabilizer has order $p^{\sum_{i<j}n_i n_j}\prod_i m_{n_i}$, by counting diagonal and upper blocks. Transitivity on flags gives

$$
 \Xi_c(1)=
 \frac{m_n\prod_i\tau_{b_i}(1)}
 {p^{\sum_{i<j}n_i n_j}\prod_i m_{n_i}}
 =D_c.
$$

This also proves that $D_c$ is integral. For squarefree $c$, the polynomial Chinese remainder theorem gives $|(k[X]/c)^\times|=\prod_i(p^{n_i}-1)$, exactly the denominator counted by `Green.units`. Applying `Green.degree_formula` then recovers the integer computed by `Green.table`.

To pair $\Xi_c,\Xi_{c'}$, expand both sums. Two flags $F_i,F'_j$ admit a common splitting into cells $V_{ij}$, obtained by choosing a complement to

$$
 (F_{i-1}\cap F'_j)+(F_i\cap F'_{j-1})\quad\text{in }F_i\cap F'_j
$$

in increasing order of $i+j$. Induction gives $F_i\cap F'_j=\bigoplus_{h\le i,\,l\le j}V_{hl}$. The dimensions $a_{ij}=\dim V_{ij}$ have row and column sums $n_i,n'_j$. These arrays classify ordered pairs of flags up to change of basis, since one can match cell bases. Conversely any array with the specified sums yields such a pair by taking coordinate subspaces.

For a fixed array the orbit size is $m_n$ divided by the order of its stabilizer, so the contribution to the **normalized** pairing is the average of the products over that stabilizer. Its block from $V_{ij}$ to $V_{hl}$ can be nonzero only for $h\le i$ and $l\le j$. The diagonal blocks range independently over the invertible matrices of each cell, and the other permitted blocks are arbitrary and independent. Invertibility follows by linearly ordering the cells compatibly with the partial order.

If a row has two or more nonempty cells, split that row into an initial and a final nonempty segment of columns. The row quotient contains an arbitrary rectangular block mapping the final segment into the initial segment. Its entries occur in no other row quotient and in no column quotient, because they change column index strictly. Holding all other entries fixed, summing over this block gives zero by strict-block cancellation. A split column gives zero by the same calculation with the roles interchanged.

Thus every contributing array is a matching of rows to columns of equal size. Its average factors as the product of the pairings of the matched $\tau$'s. Each pairing is one precisely for the same irreducible and zero otherwise. Squarefreeness makes a successful matching unique. We obtain

$$
 \langle\Xi_c,\Xi_{c'}\rangle_n=[c=c']
$$

for **any two orders**. In particular changing the order has no effect on the function, by the squared norm of the difference. For the rational implementation one can instead average over the $s!$ orders of each factor list, avoiding the need to formalize this last positivity argument. The split-row and split-column strict-block annihilation (`split{Row,Col}_{offDiag_pos,strict_block_annihilation,kills_zprod}`, `splitRow_prefix_suffix_pos`), squarefree diagonal stabilizer survival (`squarefree_self_matching_stabilizer`), and multi-factor cleared primary-norm product (`multiFactor_primary_norm_cleared`) are proved in iPRA in [`Combinatorics/PrimaryFlagContraction.lean`](../../../Derivations/Lean/IPRADerivations/Combinatorics/PrimaryFlagContraction.lean); the modular-lattice 2D inclusion-exclusion cell dimension table, product-poset linear extensions, 4-way Bruhat block-triangularity, Bruhat-cell pairing contraction, squarefree orthonormality, and order-invariance squared-norm vanishing are proved in iPRA in [`Combinatorics/FlagGridSplitting.lean`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FlagGridSplitting.lean); and flattened product-box / Levi block-product factorization, orbit-stabilizer cleared pairing, unique matched-orbit collapse, $s!$-order averaging and permutation/unit-action invariance, bilinear Gram expansion, disjoint orthogonality, and grouped packet identity mass / squared norm are proved in iPRA in [`Combinatorics/FlagPairingAndOrderAveraging.lean`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FlagPairingAndOrderAveraging.lean).

## Rational arithmetic for the packets

Take $L$ to be any common multiple of $p^i-1$ for $1\le i\le n$, for example their product. Fix the phases $\zeta_i=\exp(2\pi i/(p^i-1))$. Multiplication by $u\in(\mathbf Z/L)^\times$ on the phase exponents permutes the label factors by $b_i\mapsto u b_i$. It preserves equality, degrees, the condition on linear roots, and the generating condition. Thus it permutes each whole list. The order-averaged version of $F_\mathcal S$ is invariant even before evaluating the phases.

One can do the calculation over rational vectors of length $L$. Write $[a]$ for the basis element at $a\bmod L$, with $[a][b]=[a+b]$, conjugation $\overline{[a]}=[-a]$, and unit action $\sigma_u[a]=[ua]$. Embed an exponent $a\bmod(p^i-1)$ as $[aL/(p^i-1)]$. For each divisor $d$ of $L$ set

$$
 H_d=\frac1d\sum_{j=0}^{d-1}[jL/d],\qquad
 E=\prod_{\ell\ \mathrm{prime},\ \ell\mid L}([0]-H_\ell).
$$

These are ordinary cyclic convolutions. The identities $H_dH_e=H_{\operatorname{lcm}(d,e)}$ give $E^2=E$ and $EH_d=0$ for $d>1$. The coefficient at zero of $E$ is $\prod_{\ell\mid L,\ \ell\ \mathrm{prime}}(1-1/\ell)=\varphi(L)/L>0$, by expanding the product. Work after multiplication by $E$, taking $E$ as the identity. Every cyclic orthogonality sum above now follows by averaging over the cyclic subgroup generated by the exponent, with no need to adjoin a root of unity. For order $1$ the product is empty and $E=[0]$.

For a basis exponent $a$ of additive order $d$, the unit average of $[a]$ is the uniform average of elements of order $d$. Indeed the units modulo $L$ map onto the units modulo $d$ by the Chinese remainder theorem and have equal fibers. Inclusion-exclusion writes this average as $\sum_{e\mid d}\mu(d/e)eH_e/\varphi(d)$. Multiplying by $E$ leaves exactly $\mu(d)E/\varphi(d)$. Therefore, for a unit-invariant rational vector $Y=\sum y_a[a]$,

$$
 EY=\left(\sum_{a\bmod L}y_a
  \frac{\mu(L/\gcd(a,L))}{\varphi(L/\gcd(a,L))}\right)E.
$$

The scalar is the computational value of the packet. Equivalently, it is the zero coefficient of $EY$ divided by that of $E$, so a program may use convolution and coefficient extraction without evaluating the Möbius function. It is important to apply this reduction to an invariant sum. Replacing each phase by its unit average **before** multiplying would in general give an incorrect result.

The flag pairing holds after multiplication by $E$. For unit-invariant packet functions, each $EF(g)$ is rational times $E$ and conjugation fixes it. Since $E^2=E$ and its zero coefficient is nonzero, the pairing gives precisely the stated rational Gram matrix, with entries multiplied by $m_n$ when passing from normalized pairings to raw sums. The identity values are sums of the squares of the degrees. This is the `grouped` condition for the packet rows.

## Comparison with the reference class functions

The definitions used here are in `grh/Lean/grh/src/Lib/LocalGL/Green`, in particular `HallAlgebra.lean` (`Hall.mul_simClassOf`, `brauerLift` and `greenCuspidal`) and `TauFunctions.lean` (`greenTau`, `labelChar` and `labelIdem`). There is a direct comparison with the stable-subspace formula, under a choice of phases that realizes the reference multiplicative characters.

For an invertible $g$, let $\mu_g(W)$ be the Möbius function from zero to $W$ on the finite lattice of $g$-stable subspaces. The Hall inverse of the constant function has this value on $g|W$, by the defining sum over subspaces. The reference `greenCuspidal` at $g$ is

$$
 \sum_{W\text{ stable}}\mu_g(W)
       \sum_{\lambda\text{ eigenvalue of }g|W}\eta(\lambda)
$$

with eigenvalues counted with multiplicity. Its nonzero terms lie in the socle $\bigoplus_P\ker P(g)$, summed over irreducibles. To see this, every nonzero stable space contains a minimal nonzero subspace, which is a simple $k[X]$-module and lies in this socle. A stable $W$ outside the socle has a nonzero proper intersection with it. By induction the proper subspaces of $W$ with nonzero Möbius value all lie in that intersection. Their Möbius sum there is zero, so $\mu_g(W)=0$.

In the socle, polynomial projections from Bézout split every stable subspace into its components for $P$. Each component is a $K_P=k[X]/P$-subspace. The lattice is a product, with Möbius factor $(-1)^jQ^{\binom j2}$ in dimension $j$, by the Gaussian binomial identity at $1$. The eigenvalue sum is additive over the components. If two primary types occur, each summand has a zero Möbius sum in at least one other component. With just one type $P$, the eigenvalue sum on dimension $j$ over $K_P$ is $jS_b(P)$ for $\eta(\gamma_n^e)=\zeta_n^{be}$. The derivative identity above gives $-S_b(P)a_{\dim_{K_P}\ker P(g)}$. Multiplication by the sign $(-1)^n$ in `greenTau` yields precisely $\tau_b$. Iterating the stable-subspace product gives the stable-flag formula for `labelChar`.

For an exact comparison of an individual label, one must align the exponent convention with `thetaChar` and the chosen embeddings. For the two *whole* lists, changing the primitive character convention in a fixed dimension merely permutes the exponent orbits by a unit in that dimension. It preserves the linear exclusion and the primitive selector. This comparison alone does not prove that the class functions are irreducible characters or that their kernels implement all required local representation-theoretic operations. The general finite-poset Möbius inversion, socle/crosscut vanishing, product-poset additive-weight cancellation, single-component reduction, and subspace-socle primary evaluation steps above are formalized in iPRA in [`Combinatorics/FinitePosetMobius.lean`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FinitePosetMobius.lean).

## Remaining formalization

1. The [primitive degree and marked mass](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenOrder.lean) are now exact in iPRA. The calculation uses the [factored group order](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnFactors.lean). For general squarefree labels and multi-place tuples, [`SquarefreeUnits`](../../../Derivations/Lean/IPRADerivations/Algebra/PolynomialWords/SquarefreeUnits.lean) and [`ColumnSquarefreeDegree`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnSquarefreeDegree.lean) prove exact divisibility and evaluate the ceiling-divided Green degree (`CeilingDivision.ceilDiv`); [`ParabolicFlags`](../../../Derivations/Lean/IPRADerivations/Combinatorics/ParabolicFlags.lean) proves the multi-step parabolic flag stabilizer and `Q`-multinomial origin identity together with unsplit contingency-row uniqueness.
2. Finite-field subspace counts, kernel/cokernel coordinates, and Gaussian binomial recurrences are now supported by the `MatrixTuples/Column*` stack (see [`primary_frames.md`](primary_frames.md)).
3. The primary norm and strict-block companion cancellation are **proved in iPRA**: [`ColumnCompanionCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompanionCancellation.lean) and [`ColumnPrimaryNorm.primary_norm`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryNorm.lean).
4. The marked packet via the Ramanujan formula is **proved in iPRA**: [`ColumnPrimaryRamanujan`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryRamanujan.lean) (`ramanujan_origin`, `ramanujan_norm`, `scaled_origin`, `scaled_norm`) and [`ColumnPrimaryPacket`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryPacket.lean) (`packet_origin`, `packet_norm`, `packet_class`, `packet_budget`).
5. For the allowed packet, the combinatorial two-flag matching and Bruhat/parabolic stabilizer order calculations are now proved in iPRA in [`TwoFlagMatching`](../../../Derivations/Lean/IPRADerivations/Combinatorics/TwoFlagMatching.lean) (row/column bijections and squarefree matching uniqueness) and [`TwoFlagStabilizer`](../../../Derivations/Lean/IPRADerivations/Combinatorics/TwoFlagStabilizer.lean) (four-way strict-upper cell-area decomposition and transpose symmetries, exact Bruhat orbit-stabilizer factorization `twoFlag_qMultinomial_symmetry` / `{parabolicStab,glOrder}_twoFlag_{row,col}`, and unsplit/diagonal stabilizer specializations `twoFlag_unsplit_stabilizer`, `twoFlag_diagonal_stabilizer`), as well as [`SubspaceMobius`](../../../Derivations/Lean/IPRADerivations/Combinatorics/SubspaceMobius.lean) (signed `q`-Pochhammer product, Cauchy's `q`-binomial theorem, subspace Möbius orthogonality and inversion, `q`-Vandermonde, primary-weight derivative sum, and cleared primary-norm identity), [`FiniteFieldMatrixRank`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FiniteFieldMatrixRank.lean) (`q`-falling factorials, rank-`r` finite-field matrix counts, last-column primary-weight identity, column-reduction recurrence, strict-block cancellation, and fiber-weighted cancellation), [`PrimaryFlagContraction`](../../../Derivations/Lean/IPRADerivations/Combinatorics/PrimaryFlagContraction.lean) (general `ZB.sum`/`zprod` contraction and product laws, subspace-lattice primary `L²`-norm contraction, split-row/column strict-block annihilation, squarefree diagonal stabilizer survival, and multi-factor cleared primary-norm product), and [`FinitePosetMobius`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FinitePosetMobius.lean) (lower-interval poset sums and Möbius uniqueness, general finite-poset Möbius inversion, socle/crosscut vanishing, product-poset multiplicativity, additive-weight cancellation, single-component evaluation, and subspace-socle primary evaluation), and [`FlagGridSplitting`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FlagGridSplitting.lean) (modular-lattice 2D inclusion-exclusion cell dimension table, product-poset linear extensions, 4-way Bruhat block-triangularity, Bruhat-cell pairing contraction, squarefree orthonormality, and order-invariance squared-norm vanishing), and [`FlagPairingAndOrderAveraging`](../../../Derivations/Lean/IPRADerivations/Combinatorics/FlagPairingAndOrderAveraging.lean) (flattened product-box signed sums and Levi/block-product box factorization, orbit-stabilizer cleared pairing and multi-orbit Bruhat collapse, $s!$-order-averaged flag functions and permutation/unit-action invariance, bilinear Gram expansion, disjoint orthogonality, and grouped packet identity mass / squared norm), and [`FiniteFieldSubspaceSplitting`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldSubspaceSplitting.lean) (concrete `𝔽_p^N` subspace lattice over `PackedRectangle` column coordinates, pivot functionals, Steinitz frame extension and trivial-kernel injectivity, constructive greedy basis and relative complements, exact cardinality `p^d`, dimension uniqueness/monotonicity, full-frame `basisChange`, intersection/sum lattice and modular law, direct-sum framing, Grassmann's dimension formula, and the 2D two-flag cell complement inclusion-exclusion dimension identity), and [`FiniteFieldTwoFlagBruhat`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldTwoFlagBruhat.lean) (subspace invariance and block-triangular conjugation, finite flags and constructive adapted flag basis `flagBasis_spec` with `flag_stabilizer_{entry_zero,iff}`, modular-law 2D cell complement `cellComplement_spec`, and masked-span / two-flag joint-stabilizer entry vanishing `coord_vanish_outside_cols`, `coord_vanish_of_mem_masked_span`, `twoFlag_joint_stabilizer_entry_zero`), and [`FiniteFieldTwoFlagCommonBasis`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldTwoFlagCommonBasis.lean) (two-flag intersection-dimension table and supermodularity matching `FlagGridSplitting`, cell frame/width `cellWidth_eq_cellDim` and `twoFlag_cell_spec`, quantifier-free span reflection `spansAllB_iff`, constructive lex-ordered common-splitting basis `twoFlagBasis ∈ GL_N(𝔽_p)` with `twoFlagBasis_spec`, and unique column-to-cell lookup `colCellIdx_spec` / `colCellIdx_eq_of_interval`), and [`FiniteFieldTwoFlagRectangles`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldTwoFlagRectangles.lean) (rectangular cell-subset selection `selectRect_width_eq`, coordinate embedding/restriction `embedRectCoord_spec` and `restrictRectCoord_embed_eq`, rectangle/column-subset spans `twoFlag_rect_spans` / `twoFlag_col_subset_spans`, outer-coordinate vanishing `twoFlag_rect_coord_vanish`, and the full concrete two-flag joint-stabilizer equivalence `twoFlag_concrete_joint_stabilizer_entry_zero` / `twoFlag_concrete_joint_stabilizer_iff` over `conjugate p N L P A`), and [`FiniteFieldBlockTriangular`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldBlockTriangular.lean) (`GL_N(𝔽_p)` closure and conjugation invariance `isGL_{of_left_inv,iff_basisChange,unit,mul,inv,conjugate_iff}`, concrete frame and `GL` counts `frameCount_{zero,succ,eq_qFalling}` / `glCount_eq_glOrder`, 2×2 block-upper-triangular algebra `triangular_{mul_triangular,unit,blocks,injective,isGL_iff}` / `blockUpper2_iff_triangular`, exact cardinality `blockUpper2_gl_card`, and unipotent left/right multiplication and affine coset permutations `unipotent_{right_mul,left_mul,left_coset_permutes,right_coset_permutes}` — verified under Leap `4.36-0.19`), and [`FiniteFieldMaskedBlockTriangular`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldMaskedBlockTriangular.lean) (row-masked vector and rectangle reflection and exact cardinality `rowMaskVecInd_{cases,eq_one_iff}` / `rowMaskRectInd_eq_one_iff` / `rowMask{Vec,Rect}_card`, composition block lookup `blockOf_{lt,eq_of_interval,succ_lt,succ_ge}` and `sum_colRowMask_eq_maskedColRows`, masked block-upper-triangular reflection, block splitting, exact `GL` cardinality, and parabolic specialization `maskedBlockUpperInd_eq_one_iff` / `maskedBlockUpper_succ_iff` / `maskedBlockUpper_gl_card` / `parabolic_gl_card`, and subgroup closure under transitive masks `maskedBlockUpper_{unit,mul,inv}` — verified under Leap `4.36-0.19`), and [`FiniteFieldTwoFlagStabilizer`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldTwoFlagStabilizer.lean) (lex-flattened cell composition and dominant block mask `lexCellWidth_at` / `lexDomMask_{at,isBool,isTransitive,forbidden_iff}`, exact match to `Combinatorics.TwoFlagStabilizer.twoFlagStabOrder` via `compSum_lexCellWidth_row` / `compProdGLOrder_lexCellWidth` / `maskedColRows_lexDomMask` / `maskedUpperArea_lexDomMask` / `maskedBlockUpper_twoFlag_card`, conjugation transport `conjugate_{mul_compat,frameInverse}` / `rank_conjInd_eq`, and concrete two-flag joint stabilizer reflection, cardinality, and inversion `compSum_twoFlag_eq_iter` / `blockOf_twoFlag_eq_colCellIdx` / `twoFlagJointStabInd_eq_one_iff` / `twoFlag_joint_stabilizer_{card,inv}` — verified under Leap `4.36-0.19`, `18/18` clean axioms, `0` GRH hits), and [`FiniteFieldParabolicOrbit`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldParabolicOrbit.lean) (concrete single-flag parabolic stabilizer in `GL_N(𝔽_p)` via `flagStepWidth_at` / `compSum_flagStepWidth_eq_{dim,iter}` / `flagStabInd_eq_one_iff` / `flag_stabilizer_{card,mul,inv}`, concrete two-flag marginals and parabolic/Bruhat orbit-size factorizations `twoFlag_{row,col}Sum_eq_flagStepWidth` / `flag_stabilizer_card_eq_{row,col}Parabolic` / `concrete_parabolic_twoFlag_orbit_{row,col}` / `concrete_gl_parabolic_card`, and concrete unipotent block-shearing and right-coset signed/rational sum invariance over `conjugate p N L P A` via `conjUnipotent_isGL` / `conjugate_mul_conjUnipotent` / `unipotent_right_coset_{signed,rational}_sum_eq` — verified under Leap `4.36-0.19`, `18/18` clean axioms, `0` GRH hits), and [`FiniteFieldStrictBlockCancellation`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldStrictBlockCancellation.lean) (primary-weight signed sums, conjugation invariance, and disjoint-support orthogonality via `primaryZB_val` / `primary_conjugate_eq` / `primary_distinct_mul_zero` / `primary_twoBlock_weighted_cancel` / `primary_weighted_right_coset_cancel`, contiguous diagonal-block extraction, multiplicativity, and splitting via `diagBlock_{lt,at,unit,mul_of_blockUpper,split_is_triangular}`, and embedded middle-block unipotent shear `midUnipotent` with strict-block primary cancellation over right cosets of `conjugate p N L P A` via `midUnipotent_{isGL,entry_cases,isMaskedBlockUpper}` / `mul_midUnipotent_{entry_unchanged,diagBlock_mid}` / `midUnipotent_coset_primary_cancel` — verified under Leap `4.36-0.19`, `16/16` clean axioms, `0` GRH hits), and [`FiniteFieldTwoFlagCancellation`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldTwoFlagCancellation.lean) (right-multiplication bijection and generic subgroup coset-vanishing reduction via `mulRight_permutes` / `subgroup_signed_sum_{mul_right_eq,zero_of_coset_zero}`, right-multiplication closure `twoFlag_jointStab_mul_right_closed`, concrete split-row cell geometry and `midUnipotent` shear membership/invariance via `twoFlag_row_split_{sum_eq,blockOf_bounds,midUnipotent_mem,low_blocks_zero,other_rows_unchanged,same_col_entries_unchanged}`, and concrete split-row and symmetric split-column strict-block cancellation over `twoFlagJointStabInd F G` via `twoFlag_split_{row,col}_stabilizer_cancel` — verified under Leap `4.36-0.19`, `12/12` clean axioms, `0` GRH hits), and [`FiniteFieldTwoFlagPrimaryPairing`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldTwoFlagPrimaryPairing.lean) (signed product factor extraction `zprod_extract_factor`, flag diagonal-block algebra and primary-weight invariance between `twoFlagBasis F G` and `flagBasisIter F` via `flagDiagBlock_{unit,mul,conjugate_twoFlagBasis}` / `primaryValue_flagDiagBlock_eq_twoFlag`, row-split `midUnipotent` invariance on `G`-flag diagonal blocks via `twoFlag_row_split_midUnipotent_flagDiagBlock_G_{unit,unchanged}`, concrete flag primary-product factorization `flagPrimaryProd_val` / `twoFlag_row_split_midUnipotent_flagPrimary_factor`, and concrete two-flag primary-pairing vanishing over `twoFlagJointStabInd F G` via `twoFlag_primary_pairing_{split_row,split_col,distinct_matched}_zero` — verified under Leap `4.36-0.19`, `12/12` clean axioms, `0` GRH hits), and [`FiniteFieldBlockDiagFactorization`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldBlockDiagFactorization.lean) (filtered and conjugation-transported signed sums `filtered_signed_sum_eq` / `conj_signed_sum_eq` / `twoFlag_jointStab_signed_sum_to_mbu`, `GL` survivor counting and cleared primary-norm squared sums `survivors_eq_glOrder` / `primary_{raw,gl}_sq_sum_cleared`, diagonal-block extraction on 2×2 block-upper-triangular splits `mbuDiagBlock_triangular_{prefix,last}` / `mbuDiagProdZB_triangular_succ`, and masked block-upper-triangular diagonal-product factorization and cleared primary squared sum `maskedBlockUpper_diag_prod_sum{,_step}` / `maskedBlockUpper_primary_sq_sum_cleared` — verified under Leap `4.36-0.19`, `12/12` clean axioms, `0` GRH hits), and [`FiniteFieldTwoFlagPairingEvaluation`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldTwoFlagPairingEvaluation.lean) (signed-product bijection reindexing `zprod_reindex_bij`, rectangular sub-block extraction and multiplicativity `subBlock_{lt,at,mul_of_support}`, two-flag transpose/unsplit interval geometry and diagonal-block conjugation transport `twoFlag_cellDim_swap_eq` / `unsplit_row_col_interval_eq` / `unsplit_flagDiagBlock_{G_conjugate_twoFlag,F_G_conjugate}`, split-row/col and unsplit-mismatch primary-pairing vanishing `twoFlag_primary_pairing_{split_row_offDiag,split_col_offDiag,unsplit_mismatch}_zero`, cleared unsplit matched evaluation `twoFlag_primary_pairing_unsplit_matched_cleared`, full primary-pairing dichotomy `twoFlag_primary_pairing_dichotomy`, and squarefree self-pairing dichotomy `twoFlag_squarefree_self_pairing_dichotomy` — verified under Leap `4.36-0.19`, `14/14` clean axioms, `0` GRH hits), and [`FiniteFieldInducedFlagFunctions`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldInducedFlagFunctions.lean) (left-translated flags `transFlag_{isFlag,dim_eq,stepWidth_eq,preserves_iff,flagStab_eq,eq_base_iff,flagDiagBlock_conjugate,flagPrimaryProd_eq}`, `GL_N(𝔽_p)` left-multiplication and conjugation permutations `mulLeft_permutes` / `conj_permutes`, induced flag primary class function properties `inducedFlagPrimary_{at_unit,conjugate_eq,zero_of_not_isGL}`, full double-Fubini `GL_N(𝔽_p)` inner-product reduction `inducedFlagPrimary_inner_eq_twoFlag_sum`, missing-label orthogonality `inducedFlagPrimary_orthogonal_of_missing_label`, and cleared squarefree self-pairing norm `inducedFlagPrimary_squarefree_self_norm_cleared` — verified under Leap `4.36-0.19`, `16/16` clean axioms, `0` warnings, `0` GRH hits), and [`FiniteFieldFlagOrderIndependence`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldFlagOrderIndependence.lean) (double-coset invariance and block-permutation witnesses `transFlag_{mul_eq,twoFlagDimTable_doubleCoset_eq,cellDim_doubleCoset_eq}` / `blockPermMat_spec` / `permWitness_{isGL_and_dimTable,unsplit_and_rowMatch}`, Bruhat double-coset characterization `Stab(F) · K_0 · Stab(G)`, exact fiber cardinality `|Stab(F) ∩ Stab(K_0 · G)|`, and stabilizer sum transport `doubleCoset_{iff_unsplit_match,fiber_card,stab_sum_eq}`, parabolic stabilizer permutation invariance `parabolicStabOrder_perm_eq`, cleared permuted-order pairing equality `inducedFlagPrimary_permuted_pairing_cleared`, sum-of-squares vanishing `zt_sum_sq_eq_zero_iff`, and exact pointwise order-independence `inducedFlagPrimary_order_independent` — verified under Leap `4.36-0.19`, `13/13` clean axioms, `0` warnings, `0` GRH hits), and [`FiniteFieldStandardFlag`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldStandardFlag.lean) (prefix coordinate subspaces and concrete standard coordinate flags `stdFlag w` `coordSubspace_{isSubspace,dim_eq}` / `stdFlag_{isFlag,dim_eq,stepWidth_eq,preserves_iff_mbu,flagStab_eq_mbu}`, unconditional flag-choice independence `flag_mem_iff_transFlag_stdFlag` / `stdFlag_flagPrimaryProd_eq_diagBlock` / `inducedFlagPrimary_eq_stdFlag`, identity-matrix evaluation and parabolic factorization `primaryValue_at_unit_{linear_one,other}` / `inducedFlagPrimary_stdFlag_at_unit_parabolic` / `flagPrimaryProd_stdFlag_at_unit_zero_of_non_linear`, and bounded pigeonhole, missing-(label, width)-pair and distinct-length orthogonality, and full Gram dichotomy on `GL_N(𝔽_p)` `boundedInjective_missing_of_lt` / `inducedFlagPrimary_orthogonal_of_{missing_pair,missing_pair_right,ne_len}` / `stdFlag_inducedFlagPrimary_gram_dichotomy` — verified under Leap `4.36-0.19`, `19/19` clean axioms, `0` warnings, `0` GRH hits), and [`FiniteFieldAllowedPacketBudget`](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteFields/FiniteFieldAllowedPacketBudget.lean) (signed-to-rational bridge and `swapZero` involution/bijection `ztToRat_{wellFormed,ofNat,zero,congr,add,mul,sum,of_cleared_eq}` / `swapZero_{zero,target,other,lt,invol,permutes}` / `rationalSum_swapZero`, normalized `GL_N(𝔽_p)` rational Gram dichotomy and identity evaluation `normInducedFlagPrimary_at_unit{,_zero_of_non_linear}` / `rationalSum_mul_right` / `stdFlag_norm_gram_dichotomy`, scalar-scaled cyclic vectors and `E_L`-projected Gram dichotomy `scaledCyclicBody_{at,unitInvariantAll}` / `cyclicPairingSum_scaledCyclic_mul_projector` / `stdFlag_cyclic_gram_dichotomy`, and identity-at-zero reindexing and grouped `GL_N(𝔽_p)` packet budgets `reindexUnitRow_{at,at_zero,unitInvariantAll}` / `readoutGramSum_reindexUnitRow` / `cyclicPairingSum_reindexUnitRow_mul_projector` / `gl_grouped_packet_budget` / `gl_degree_weighted_packet_budget` — verified under Leap `4.36-0.19`, `41/41` clean axioms, `0` warnings, `0` GRH hits). Both the [signed cyclic Ramanujan projector](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/CyclicProjector.lean) and its lift to `rationalProduct (cyclicTensor L) L` via [rational cyclic convolution](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteAlgebra/CyclicConvolution.lean), [canonical period-refinement embedding](../../../Derivations/Lean/IPRADerivations/Algebra/FiniteAlgebra/CyclicPeriodEmbedding.lean) (`[a mod M] ↦ [a·F mod (M·F)]` as a ring homomorphism commuting with adjoints, unit dilations, and refinement composition), [the normalized rational projector](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/RationalProjector.lean) (unscaled idempotence `E_L * E_L = E_L`, subgroup annihilation `H_d * E_L = 0`, conjugation invariance, unit-invariant vector readout `E_L * Y = ((Y * E_L)_0 / (E_L)_0) E_L`, coordinate/divisor Möbius equivalences, and projected Gram pairing), [cyclic orthogonality modulo `E_{M*K}`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/CyclicOrthogonality.lean) (`H_1 = [0]`, `H_d * H_e = H_{P / gcd(F, G)}`, period-refinement compatibility `embedVector M K H_d = H_d` at width `M * K`, exact cyclic hit count `cyclicHitCount M a c = amount (gcd a M) c` and unit-multiplier invariance, and exact cyclic orthogonality `E_{M*K} * embedVector M K (cyclicAvg M a) = E_{M*K}` or `0`), [Frobenius-orbit orthogonality modulo `E_{M*K}`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/FrobeniusOrbitOrthogonality.lean) (readback and recursion for `frobOrbitVec` and `frobShiftVec`, coordinate readback of `F_b(e) * conj(F_{b'}(e))`, exact reduction of `frobPairingAvg` to `frobShiftVec` under `p^m ≡ 1 (mod M)`, `E_{M*K} * embedVector M K (frobPairingAvg M p m b b') = frobMatchCount M p m b b' · E_{M*K}`, same-orbit `E_{M*K}` / distinct-orbit `0` specializations, and full-orbit match counts `0` and `1`), and [Frobenius-orbit packet projection modulo `E_{M*K}`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/FrobeniusPacketProjection.lean) (period-refinement preservation of `rationalUnitInvariant` and its readout/conjugation/product laws, Frobenius invariance / short-orbit repetition / unit-dilation equivariance on `frobHitCount` and `frobOrbitVec`, full orbits of length `m` for unit exponents modulo `L = p^m - 1`, general masked packet vectors and Gram projection `E_{M*K} * embedVector M K (frobPacketPairingAvg W₁ W₂ M p m x₁ x₂) = frobPacketGramCount W₁ W₂ M p m x₁ x₂ · E_{M*K}` with disjointness specialization, and exact primitive unit-mask packet norm `m * φ(p^m - 1)`), and [multi-factor Frobenius packets modulo `E_L`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/MultiFactorFrobeniusPackets.lean) (Frobenius-orbit equivalence and unit-action equivariance, primitive unit-orbit Ramanujan-sum projection `E_{L*K} * embedVector L K (frobPacketVec unitMaskBody L p m L e) = (m · signed L e) · E_{L*K}`, and exact iterated-product and weighted-sum projections with all-match, mismatch, and unique-match specializations), and [rational-packet Gram readout and grouped budgets](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ArithmeticFunctions/Ramanujan/PacketGramReadout.lean) (scalar cancellation, readout linearity and conjugation invariance modulo `E_L`, projected pairings, positivity extraction, closure under bounded sums, pointwise order-independence from matching projected pairings, unit-dilation equivariance of multi-factor Frobenius orbit products, permutation-induced unit invariance, and the master grouped-packet budget theorem `grouped_packet_budget_of_projected_gram`) are now proved in iPRA; [`ColumnRadicalCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalCancellation.lean) proves `radical_annihilates` and `radical_coset_zero` assuming `normalization p N`, while unconditional radical, dual-coset, and Krylov modules are proved in [`ColumnLineRadical`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnLineRadical.lean), [`ColumnHyperplaneRadical`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnHyperplaneRadical.lean), [`ColumnDualCoset`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnDualCoset.lean), [`ColumnKrylovFixed`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnKrylovFixed.lean), and [`PackedBlockKrylovSearch`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedBlockKrylovSearch.lean) (see also [`GRH-FINITE-CHARACTER.md`](../../../Derivations/GRH-FINITE-CHARACTER.md)). Still open: connecting concrete Frobenius-orbit/allowed-list packet vectors to `stdFlag_cyclic_gram_dichotomy` and `gl_degree_weighted_packet_budget` (exact degree-weighted identity readout `D_c²` and `M = 1` unit-orbit norm cancellation of `C = ∏ (p^{d_i} - 1)`), proving `normalization p N`, verifying the selected flag functions against `PlacePackets.tests`, and checking conjugation/inverse conventions for uses beyond the budget.
6. The determinant argument still needs its representation-theoretic and arithmetic inputs. In particular, `Spanning/Multiplicities/EqualMultiplicities.lean` uses local cuspidal cancellation, `UpperBound/Objects/LabelsAndIndexTypes.lean` uses annihilation by specified hyperplane sums, and `Congruences/GaloisRepresentations/BaseLevelOfLabel.lean` uses genuine label types. A rank estimate alone cannot discharge those obligations.

As a numerical check, [exhaustive enumeration](scripts/check_primary.py) verified the primary norm for every nonzero-constant monic irreducible of degree dividing $n$ for $(p,n)=(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)$. These are 39 polynomial and dimension pairs. The same run checked the vanishing of all 199 block sums with nonempty primary support. Run [check_primary.py](scripts/check_primary.py) with Python 3.8 or newer to reproduce both calculations. The script uses only the Python standard library. The allowed-packet flag pairing and `normalization p N` remain to be written in Lean.
