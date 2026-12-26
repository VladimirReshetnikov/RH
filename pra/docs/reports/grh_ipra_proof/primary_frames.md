# Primary norms by ordered frames

This companion to [Single-place character packets](single_place_packets.md) gives an alternative proof of the primary cancellation and norm identities. All the linear maps below have coordinates over the prime field. Counting ordered frames avoids enumeration of subspaces, Gaussian binomial coefficients and the order formula over an extension field. The cancellation uses one free rectangular block and does not require a polynomial derivative.

## Status

As of commit `d839a1135` (25 December 2026), the ordered-frame primary norm, strict-block cancellation for companion actions, and the unit-exponent Ramanujan packet budget are **proved in iPRA** (with paths relative to `pra/Derivations/Lean/IPRADerivations`):

* In `AnalyticNumberTheory/ModularArithmetic/MatrixTuples`: `ColumnFrames.append_read`, `append_make`, `choices`, `count_product`, `survivors_product`, and `order_last` characterize extension and count full bases.
* [`ColumnCompanionCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompanionCancellation.lean) proves `homWeight_of_dimension`, `companionCase_of_weights`, and `companion_sum_of_weights`, and [`ColumnPrimaryNorm`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryNorm.lean) proves the exact primary norm identity `primary_norm` on $\mathrm{GL}_N(\mathbf{F}_p)$ for every invertible irreducible companion of degree $d$ and $N = dr$.
* [`ColumnPrimaryRamanujan`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryRamanujan.lean) proves `ramanujan_norm`, `ramanujan_origin`, `scaled_origin`, and `scaled_norm`, and [`ColumnPrimaryPacket`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryPacket.lean) proves `packet_origin`, `packet_norm`, `packet_class`, and `packet_budget`.
* [`ColumnRadicalCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalCancellation.lean) proves `radical_annihilates` and `radical_coset_zero` assuming `normalization p N`.
* In `AnalyticNumberTheory/GRH/Completion/SpreadSplitGreenOrder`, `Green.primitive_degree_exact` and `Bessel.marked_mass_exact` evaluate the marked label degree and mass.
* In `AnalyticNumberTheory/ArithmeticFunctions/Ramanujan`, `Ramanujan.signed_zero`, `sum_squares`, `signed_frobenius`, `rational_zero`, `rational_squares`, and `rational_frobenius` give the arithmetic and rational Ramanujan sum identities.

[Exhaustive small cases](scripts/check_primary.py) check the two signed interpolation identities, 56 weighted frame moments, 39 primary norms and 199 strict-block cancellations. The script enumerates the matrices over the prime field and obtains the frame counts from the nullities of the polynomial evaluations.

**Still open:** proving `normalization p N` (idempotence of the scaled canonical tuple table in `ColumnRadicalCancellation`), connecting the unit-exponent packet to the full allowed packet and representation-theoretic label obligations, and constructing the global family and determinant estimates of Packages R1–R4.

## One simple action

Let $k=\mathbf F_p$ with $p$ prime. Fix a monic irreducible $P\in k[t]$ of degree $d\ge 1$ and nonzero constant coefficient. Put $K=k[t]/(P)$, $Q=p^d$, and let $C$ be multiplication by $t$ on the underlying $k$-space $V=K$ with ordered basis $1,t,\dots,t^{d-1}$. Let $n=dr$ with $r\ge1$, $G_n=\mathrm{GL}_n(k)$ and $m_n=|G_n|$.

For a square matrix $g$ over $k$ of any positive size $m$, write
$$
 H(g)=\{U\in\operatorname{Hom}_k(V,k^m)\mid gU=UC\}.
$$
Evaluation at $1$ identifies $H(g)$ with $\ker P(g)$. The inverse sends $v$ to the map $t^h\mapsto g^hv$ for $0\le h<d$. Its last intertwining equation holds exactly when $P(g)v=0$.

Two facts about $C$ suffice for the linear algebra of frames.

1. Every nonzero $C$-stable subspace of $V$ is $V$. Indeed, a subspace closed under $C$ is closed under every multiplication in $K$.
2. The algebra $E$ of $k$-linear endomorphisms commuting with $C$ consists of the $Q$ multiplications by field elements. Each is determined by its value at $1$, and each nonzero one is invertible.

Right composition by $E$ makes $H(g)$ a vector space over a field of size $Q$. The proof below needs only the two facts above and elementary counts of independent lists.

A **frame of length $j$** in $H(g)$ is a list $U_1,\ldots,U_j$ such that the juxtaposed $k$-matrix $B=[U_1\ \cdots\ U_j]$ is injective. This is a test on $dj$ ordinary columns. The maps $U$ in $H(g)$ with image in $\operatorname{im}B$ are exactly
$$
 W_j=\left\{\sum_{h=1}^j U_h e_h:e_h\in E\right\}.
$$
Indeed $U$ factors uniquely through $B$ in this case. The intertwining identities and injectivity of $B$ show that each component of the factor commutes with $C$. Thus $|W_j|=Q^j$. If a new map $U$ fails to extend the frame, the inverse image under $U$ of $\operatorname{im}B$ is a nonzero $C$-stable subspace of $V$. It is all of $V$, so $U\in W_j$. Conversely every such map fails to extend the frame.

A maximal frame therefore has some length $b$ with $|H(g)|=Q^b$ and $db\le m$. A bounded construction may append the first legal map until none remains. In particular the number of frames of length $j$ in $H(g)$ is
$$
 T_j(Q^b),\qquad T_j(X)=\prod_{h=0}^{j-1}(X-Q^h),\qquad T_0(X)=1.
$$
For $j>b$ this is zero. Truncated subtraction in each factor gives the same value because the factor at $h=b$ already vanishes.

## The primary weight

Say $g$ is $P$-primary if $P(g)$ is nilpotent. For positive dimension $m$ it suffices to test $P(g)^m=0$, by stabilization of the chain of kernels. A primary matrix is invertible since $P(0)\ne0$, and $H(g)$ contains a nonzero map. Set
$$
 a_h=\prod_{i=1}^{h-1}(1-Q^i)\quad(h\ge1),\qquad
 A_P(g)=\begin{cases}
 a_b & \text{if }g\text{ is primary and }|H(g)|=Q^b,\\
 0 & \text{otherwise.}
 \end{cases}
$$
The value is invariant under conjugation, which transports the intertwining maps by left multiplication.

## Cancellation by changing one block

Fix $S\in G_s$ and $T\in G_t$ with $s,t>0$, and write
$$
 g_X=\begin{pmatrix} S&X\\0&T\end{pmatrix},
 \qquad X\in\operatorname{Mat}_{s\times t}(k).
$$
We prove $\sum_X A_P(g_X)=0$. The diagonal blocks of $P(g_X)$ are $P(S)$ and $P(T)$. If either is not nilpotent, every term vanishes. Conversely, if both are nilpotent with exponents at most $s,t$, then the $t$-th power maps into the first block and another $s$ powers kill that block. Thus from here on both diagonal blocks and all $g_X$ are primary.

Choose a maximal frame $U_1,\ldots,U_c$ of $H(T)$ with $c\ge1$, and use $W_i$ for its first $i$ maps as above, starting at $W_0=\{0\}$. Define
$$
 H_i(X)=\{(F,V')\mid V'\in W_i,\quad SF+XV'=FC\},
 \qquad F\in\operatorname{Mat}_{s\times d}(k).
$$
This is precisely the part of $H(g_X)$ with lower component in $W_i$. Write $|H_i(X)|=Q^{h_i(X)}$. These spaces are closed under addition and right composition by $E$ and contain $H(S)$ in their upper component, so each $h_i(X)\ge1$. For a direct count, start from $H_0(X)=H(S)$ and use the following step.

For $i\ge1$ let $L_i(X)$ count the pairs in $H_i(X)$ with $V'\in U_i+W_{i-1}$. If there is a lift in this coset, adding the elements of $H_{i-1}(X)$ to one lift gives exactly all such pairs. Right composition by each nonzero $e\in E$ gives the same count in $U_i e+W_{i-1}$. If the first coset has no lift, none of the other nonzero cosets has one either. Hence $L_i(X)$ is either zero or $Q^{h_{i-1}(X)}$, and $h_i(X)$ increases from $h_{i-1}(X)$ by zero or one respectively. In both cases
$$
 a_{h_i(X)}=(1-L_i(X))a_{h_{i-1}(X)}.
$$

Complete the $di$ ordinary columns of the frame to a basis of $k^t$. A block of $d$ rows of its inverse gives $R:k^t\to V$ with $RU_i=I_d$ and $RU_h=0$ for $h<i$. Such a completion can be computed by bounded search using the positive extension counts.

For each fixed $X$ vary $Z\in\operatorname{Mat}_{s\times d}(k)$ and replace $X$ by $X+ZR$. This fixes $H_{i-1}(X)$ pointwise. For every $F$ and every $V'\in U_i+W_{i-1}$, the equation
$$
 SF+(X+ZR)V'=FC
$$
determines exactly one $Z=FC-SF-XV'$ because $RV'=I_d$. Counting the triples gives
$$
 \sum_Z L_i(X+ZR)=p^{sd}Q^{i-1}.
$$
Sum the weight recurrence over $Z$ and then over $X$. For each $Z$ the substitution $X\mapsto X+ZR$ is a permutation with inverse subtraction. Cancelling the positive factor $p^{sd}$ gives
$$
 \sum_X a_{h_i(X)}=(1-Q^{i-1})\sum_X a_{h_{i-1}(X)}.
$$
At $i=1$ the factor vanishes, and at $i=c$ the left side is $\sum_X A_P(g_X)$. This argument uses neither the cokernel of $P(S)$ nor any separability calculation.

## Weighted moments by completion to ordinary bases

For $1\le j\le r$ put
$$
 M_j=\sum_{g\in G_n} A_P(g) T_j(|H(g)|),\qquad
 E_j=\prod_{h=dj}^{n-1}(p^n-p^h).
$$
Count pairs $(g,B)\in G_n\times G_n$ with weight $A_P(g)$ satisfying
$$
 gB_{[dj]}=B_{[dj]} C^{\oplus j},
$$
where $B_{[dj]}$ is the first $dj$ columns. For fixed $g$ the prefix is precisely a frame. Every such prefix has $E_j$ completions by ordinary independent-column counting. The total is $E_j M_j$.

For fixed $B$ change variables to $B^{-1}gB$. For $j<r$ this is an upper block matrix with first block $C^{\oplus j}$, arbitrary invertible second block and arbitrary upper-right block. The weight is preserved and the sum is zero by cancellation. For $j=r$ there is just the matrix $C^{\oplus r}$, which is primary with $|H|=Q^r$, giving weight $a_r$. Since $E_j>0$ and $E_r=1$,
$$
 M_j=0\quad(1\le j<r),\qquad M_r=m_n a_r.
$$
No centralizer count over $K$ is needed.

## A division-free interpolation identity

Set $D_j=\prod_{i=1}^j(Q^i-1)$, $D_0=1$. For $0\le b,j\le r$ use the natural numbers
$$
 L_{b,j}=T_j(Q^b)\prod_{i=j+1}^{r}(Q^i-1).
$$
Thus $L_{b,0}=D_r$ and $L_{b,j}=0$ for $j>b$. The recurrence
$$
 L_{b+1,j+1}=L_{b,j+1}+Q^b L_{b,j}\qquad (0\le j<r)
$$
follows from
$$
 T_{j+1}(QX)=Q^j(QX-1)T_j(X)
            =T_{j+1}(X)+(Q^{j+1}-1)X T_j(X)
$$
at $X=Q^b$. If $j>b$, the factors at $h=b$ and $h=b+1$ give zero on both sides, covering truncated subtraction.

Let $S_b=\sum_{j=0}^{r}(-1)^jL_{b,j}$ and $J_b=\sum_{j=1}^{r}(-1)^{j-1}jL_{b,j}$. For $b<r$ the final summand $L_{b,r}$ vanishes. Shifting the recurrence by one index gives
$$
 S_{b+1}=(1-Q^b)S_b,\qquad J_{b+1}=(1-Q^b)J_b+Q^b S_b.
$$
As $S_0=D_r$ and $J_0=0$, one has $S_b=0$ and $J_b=D_r a_b$ for $1\le b\le r$.

Apply the latter identity to one copy of $A_P(g)$ on its primary support. On multiplying by the other copy we may sum the resulting expression over all of $G_n$, since terms off the support vanish. The moment formula then gives
$$
 D_r\sum_{g\in G_n}A_P(g)^2
 =\sum_{j=1}^r (-1)^{j-1}j\left(\prod_{i=j+1}^{r}(Q^i-1)\right) M_j
 =(-1)^{r-1}r m_n a_r=r m_n D_{r-1}.
$$
Cancelling $D_{r-1}>0$ yields the desired natural-number equality
$$
 \boxed{(p^n-1)\sum_{g\in G_n}A_P(g)^2=r m_n.}
$$
This includes $r=1$, with empty products equal to one.

## Suggested formalization order (status at `d839a1135`)

1. [The frame recurrence](../../../Derivations/Lean/IPRADerivations/Combinatorics/FrameMoments/FrameProducts.lean) and [both signed interpolation identities](../../../Derivations/Lean/IPRADerivations/Combinatorics/FrameMoments/Interpolation.lean) are **proved** in iPRA for $Q\ge2$. The products remain explicit throughout.
2. [Completion counts](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompletions.lean), [a full basis extending a given independent prefix](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnBasisExtension.lean) and [coordinates from its inverse](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCoordinates.lean) are **proved** in iPRA. The inverse recovers the original input on the image of the rectangular frame.
3. Rectangular intertwining equations, frame extension, and strict-block companion cancellation are **proved** in [`ColumnCompanionCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnCompanionCancellation.lean) and [`ColumnPrimaryBlocks`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryBlocks.lean).
4. Block splitting and lift stages ([`ColumnBlockSum`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnBlockSum.lean), [`ColumnBlockLifts`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnBlockLifts.lean), [`PackedTranslations`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedTranslations.lean), [`PackedLiftAverage`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedLiftAverage.lean)) and the **exact primary norm** [`ColumnPrimaryNorm.primary_norm`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryNorm.lean) are **proved** in iPRA.
5. The double count, intertwiner norm, unit-exponent Ramanujan packet budget ([`ColumnPrimaryRamanujan`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryRamanujan.lean), [`ColumnPrimaryPacket`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnPrimaryPacket.lean)), and conditional radical annihilation ([`ColumnRadicalCancellation`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnRadicalCancellation.lean)) are **proved** in iPRA. Unconditional line/hyperplane radical, dual-coset, and fixed-block Krylov modules are also proved in iPRA: [`ColumnLineRadical`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnLineRadical.lean), [`ColumnHyperplaneRadical`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnHyperplaneRadical.lean), [`ColumnDualCoset`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnDualCoset.lean), [`ColumnKrylovFixed`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/ColumnKrylovFixed.lean), and [`PackedBlockKrylovSearch`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/ModularArithmetic/MatrixTuples/PackedBlockKrylovSearch.lean) (see also [`GRH-FINITE-CHARACTER.md`](../../../Derivations/GRH-FINITE-CHARACTER.md)). **Remaining:** proving `normalization p N`, pairing allowed-packet flags against `PlacePackets.tests`, and discharging the global/arithmetic obligations of Packages R1–R4.
