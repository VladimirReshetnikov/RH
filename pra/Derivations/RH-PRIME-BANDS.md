# A finite comparison with the OpenAI proof of RH

The [ordinary RH milestone](GRH-CLAIMS.md#the-rh-milestone) asks for
`Prf PRAAx [] RiemannIPRA.RH`. The [scope note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md)
and [Lean implementation](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L13-L25)
give Mathlib's analytic RH as a consequence of the theorem for number fields.
The [comparator configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json)
distinguishes the challenge statements from the solution. This comparison
uses the source and the preprint. We have not run the external comparator.

**Recommendation.** Retain the determinant proof as the main route. Test
Gaussian smoothing at the existing finite root cut as a separate route.
The finite calculations below identify what can be reused. The main
question is whether the prime excess can be detected before the
errors in the approximations become too large.

## Where the arguments meet

For ordinary RH the [paper's rational case](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L652-L728)
weights each prime by $(p-1)\log p/p^2$. Its contradiction requires
excess over $\log q$ for one common set of intervals under many dilations.
The [regularity hypotheses](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1619-L1651) on the intervals matter.
An estimate for a single dilation does not suffice.

The paper derives opposite bounds on the increase in a tensor functional
per output. The [upper bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2977-L3007) uses the prime excess.
The [lower bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L11427-L11454) constructs independent digits
with the required multiplicities. A quantitative version could bypass
our finite representation projections, lattice counts and CM theta
values. The two bounds concern the same tensor. Neither gives a Gram
estimate for our matrices or a lower bound on the rank of our lifts.

The best interface here is
[`rh_of_root_exclusion`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/RHRootGuardExclusion.lean).
It suffices to derive a contradiction in each of two contexts, one at
$N=t+100$ and one at $2N$. Each supplies a crossed entry in a computed
Taylor split whose real part exceeds $1/2+1/(16T)$, with $T$ the
[binary length of twice the base cutoff](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Contours/Rectangles/OneSidedReportScaleTerms.lean).
The entry is an approximation. Applying an explicit formula for an exact
zero to it requires a separate argument. In particular, the paper's use of a genuine zero
with real part below one cannot be deduced solely from a failed cut,
whose rectangle extends rightward to two.

## Finite simplifications

### An explicit Gaussian parameter

In the [smoothing argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1874-L1967), write $w$ for the
dilated log scale divided by the original log scale. The magnitude of a
zero's contribution depends on the rate

$$
f(w)=(\beta-1)w+\frac{(1-\beta)^2-\gamma^2}{2C}.
$$

Take $\beta=x/D$, $|\gamma|=y/D$, $c=1/C$ and
$\delta=1/(256T)$. For $T\ge4$ this meets $0<\delta<10^{-3}$.
[`OrdinaryGaussianRates.at_crossing`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianRates.lean)
proves the cleared inequality $f(1)>-1/2+9\delta$ in the actual root
context whenever $C\ge 1+32Ty^2$. Indeed, the possible loss
$\gamma^2/(2C)$ is at most $1/(64T)$, whereas the cut gives a
margin greater than $1/(16T)$.

**Choosing the scale before choosing the grid.** A direct way to break
ties on a finite list is to make $C$ large enough to dominate the sums of
squared numerators in the comparisons. The bounds in the same module,
`larger_real` and `lower_ordinate`, implement this with an explicit
pairwise threshold. Refining the grid can then raise $C$ and weaken
the Gaussian decay at high ordinates.

The following choice avoids this dependence. Let $J$ be the height
index of the report and put

$$
H=J+1,\quad C_0=1+128T+32TH^2,\quad
P=8D^2,\quad A=C_0P+1,\quad C=A/P .
$$

Here $D$ is any positive common denominator for the grid. Throughout

$$
|w-1|\le 1/(2A)
$$

we have three estimates in iPRA. Each is stated with denominators
cleared and $w=W/V$ with $V>0$.

* **The crossed entry.** [The report geometry](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianReport.lean)
  bounds its absolute ordinate by $H$. The [rational window bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianWindow.lean)
  then gives $f(w)>-1/2+8\delta$. The theorem `report_window` uses
  only the upper endpoint of the window and works even if the entry
  is written with a different denominator.
* **Competing entries.** For grid points $0\le x\le2D$ and $y\ge0$,
  [compare_scores and score_gap](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianTilt.lean)
  order distinct pairs $(x,y)$ independently of $w$. The winning
  rate exceeds the other by at least $1/(2AD)$.
* **High ordinates.** For any $0\le\beta\le2$ and
  $\gamma^2\ge1+12(C_0+1)$, [tilted_tail](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianShared.lean)
  gives $f(w)\le-1-(\gamma^2-1)/(4C)$. This follows from a
  [quadratic estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianTail.lean) valid for every
  $0<C\le C_0+1$. The cutoff is independent of $D$.

To see the ordering, add $w$ to the rate and multiply by $AD$.
The result is

$$
4D\big(2DC_0 x+(D-x)^2-y^2\big) + \big(1+A(w-1)\big)x.
$$

The first term is a multiple of $4D$. The second lies between
$x/2$ and $3x/2$, hence between zero and $3D$. It preserves every
strict comparison of the first terms. At a tie it separates distinct
abscissas by at least $1/2$. If the abscissas agree, equality of the
first terms also forces equal absolute ordinates.

This separates **rational data**. The gap and window can shrink as
$D$ grows. A root approximation accurate to $1/D$ alone would not
justify resolving a gap of order $1/D^3$. We still need a bound on
the total tail, control of approximation errors and a phase argument
for coincident or very close contributions.

### Choosing a group of nearby terms with a common window

There is a way to avoid dependence on the grid spacing in the preceding
comparison. The [paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1874-L1967)
isolates a leading zero up to conjugation and then selects intervals
where its contribution has the desired sign. For rational approximations,
we can keep a group of nearby entries, including repeats. We control
their **relative** Gaussian phases. Obtaining a positive sum also
requires control of the coefficients and of the common phase.

Use the integer $C=1+1024T+32TH^2$, where $H$ bounds the absolute
ordinate of the crossed entry. Write $f_i$ for the rates above.
For a list indexed by $0\le i\le k$, on a common grid with
$0\le\beta_i\le2$ and $\gamma_i$ the absolute ordinate, [select](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianSelect.lean)

$$
\star \in \operatorname{argmax}_i
\left(f_i(1)+\frac{\beta_i^2}{2C}\right),
\qquad w_0=1+\frac{\beta_{\star}}{C}.
$$

Completing the square gives

$$
d_i=2C\big(f_{\star}(w_0)-f_i(w_0)\big)
\ \ge\ (\beta_{\star}-\beta_i)^2 .
$$

The [computed loss](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakLoss.lean) is exactly the integer $D^2d_i$.
For any positive inverse radius $r$, take
$|w-w_0|\le1/(4Cr)$. If the list contains a point with
$\beta_i>1/2+1/(16T)$ and $\gamma_i\le H$, then
[peak_excess](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakReport.lean) proves $f_{\star}(w)>-1/2+8\delta$
on the whole interval. The [crossing estimate](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakWindow.lean)
also applies directly to the report entry on its original denominator
with $H=J+1$.

For a nondecreasing schedule of positive integers
$r_0,\ldots,r_{k+1}$, [cluster_at](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianCluster.lean) constructs one
$j\le k$ such that, for every $i$,

$$
d_i r_j^2\ge1\quad\text{or}\quad d_i r_{j+1}^2<1 .
$$

Indeed the threshold test for each point changes at most once.
The winner's test never changes. [Finite counting](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianAnnulus.lean)
therefore leaves one of the $k+1$ steps with no change at all.

Set $r=r_j$ and $s=r_{j+1}$. The theorem
[cluster_split](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakSplit.lean) gives the following alternatives
throughout the **same** window, with $w\le2$.

* If $d_i r^2\ge1$, then [the rate gap](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakFar.lean)
  $f_{\star}(w)-f_i(w)\ge1/(4Cr^2)$ persists. Indeed
  $2C|\beta_{\star}-\beta_i||w-w_0|\le\sqrt{d_i}/(2r)\le d_i/2$.
* If $d_i s^2<1$, then [the coordinate bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakNear.lean)
  are $|\beta_i-\beta_{\star}|\le1/s$ and
  $|\gamma_i^2-\gamma_{\star}^2|\le(2C+11)/s$. In particular,
  $s\ge(2C+11)m^2$ gives [both coordinates](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakHeight.lean)
  within $1/m$ for any positive integer $m$. This works down to
  height zero. If $\gamma_{\star}\le H_{\star}$ and
  $\phi_i(w)=\gamma_i(w+(\beta_i-1)/C)$, the
  [imaginary exponent per unit log scale](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryGaussianPeakPhase.lean) satisfies

$$
|\phi_i(w)-\phi_{\star}(w)|\le\frac{2C+H_{\star}+3}{Cm}.
$$

The order of choices matters. After fixing $r_j$, choose a target
log scale $L_j$ large enough for the distant terms to decay. Then
choose $m$ large enough that $L_j(2C+H_{\star}+3)/(Cm)$ is small and
take $r_{j+1}\ge(2C+11)m^2$. The search can select a step after the
entire schedule is fixed. With a grid-independent bound on $k$ and
the heights, these comparisons put no grid denominator in the
window width or rate gap. A long schedule can still force very
large log scales.

This proves a finite alternative to isolating every pair of
approximations. To use it in the explicit formula, we need a uniform
bound on the number of relevant entries, a link from the computed
list to the zero contributions with multiplicities, and errors small
enough at the selected scale. The next two calculations address
the interval transform and common phase. The summed tail still
requires a bound. The peak can shift the center of the dilation
window. Its location and width must fit the truncation and dilation
bounds in the prime argument.

### Two candidate periods suffice for a quantitative interval bound

The [Gaussian weight](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1874-L1934)
includes the interval transform

$$
F_b(z)=\int_0^b e^{zv}\,dv,\qquad z=\beta-1+i\gamma.
$$

For exact zeros in the open strip its nonvanishing is enough
asymptotically. For finite approximations we want an explicit
lower bound even at $\beta=1$. Fix any two sufficiently large
primes $p<q$ allowed by the rest of the construction. Write
$H_0$ for the bound on the crossed entry's absolute ordinate.
The [peak height calculation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerHeight.lean)
gives $\gamma_\star^2\le4C+5+H_0^2$ from the score comparison
and $0\le\beta_\star\le2$. Set
$H=1+\lfloor\sqrt{4C+5+H_0^2}\rfloor$, $n=Hq$ and $U=q^n$.
Given $C,H_0,p,q$, both power searches are independent of the grid.

**Checked integer step.** The iPRA theorem
[nearby](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerNearby.lean)
computes $1\le a\le n$ and $0\le b'\le n$ with $x=p^a\ne y=q^{b'}$
and $Hx<(H+1)y$, $Hy<(H+1)x$. For $0\le i\le n$ compute
[the exponent](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerScale.lean)
$j_i$ with $1\le p^i/q^{j_i}<q$. Two indices have the
[same integer part](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerColors.lean)
after multiplication by $H$. Since the ratios are at least one,
the [strict relative bounds](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerBins.lean)
survive [cancellation](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerCancel.lean)
of the common powers. Distinctness follows from
[uniqueness of prime powers](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerGap.lean).

**Analytic consequence, still to formalize in iPRA.** Uniformly
for $|\operatorname{Re} z|\le1$ and $|\operatorname{Im}z|\le H$,

$$
\max\bigl(|F_{\log p}(z)|,|F_{\log q}(z)|\bigr)
\ \ge\ \eta=\frac{1}{4nU^2}.
$$

Indeed write $A=\log x$, $B=\log y$ and $\sigma=\operatorname{Re} z$.
The endpoints have distance $\Delta$ with $1/U\le\Delta<1/H$.
The lower bound follows by integrating $1/t$ between distinct
integers at most $U$. Over the short interval from the smaller
logarithm to the larger one, the argument of the integrand varies
by at most one radian. Rotate by the negative initial phase
and take real parts. This gives

$$
|F_A(z)-F_B(z)|\ge \tfrac12\Delta\min(1,U^\sigma).
$$

On the other hand, split $[0,A]$ into $a$ translates of $[0,\log p]$
and do the same for $B$ with $\log q$. The triangle inequality
bounds the same difference by $2n\max(1,U^\sigma)$ times the
larger of the two transforms. The ratio of the minimum to the
maximum is $U^{-|\sigma|}\ge1/U$, proving the claim.

Choose the better period **once at the peak**. For two points
in the stated strip, integrating the derivative along the segment
between them gives

$$
|F_b(z)-F_b(z')|\le \tfrac12 q(\log q)^2 |z-z'|.
$$

Use the folded ordinates in the preceding cluster estimate.
Within the close group $|z_i-z_\star|\le2/m$, so
$m\ge32nU^2 q^3$ makes the variation at most $\eta/8$.
Also choose $m$ so that the relative phase drift at log scale
$L_j$ is at most $1/8$. After applying the phases, each complex
coefficient then differs from the peak coefficient by at most
one quarter of the peak modulus. Wherever the signed real part of
the peak is at least three quarters of its modulus, each such
term therefore contributes at least $\eta/2$ before multiplication
by its positive exponential weight. This calculation concerns
the interval and phase factors only.

This choice bounds the interval factor without a lower bound
on $|1-\beta|$ or a spacing assumption on the zeros. Both primes
must be admissible for the subsequent arithmetic argument.
The bound can be very small. We still have to fit the increased
precision into the schedule and find enough dilations with the
required common phase.

### Keeping the common oscillation away from zero frequency

For ordinary RH there is an elementary finite estimate that
complements the period choice. The [peak comparison](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerPeak.lean)
proves $\beta_\star>1/2$ from the same crossed entry and bound
on its ordinate as above. If $|\gamma_\star|\le1/16$, it gives
$64|s-1|^2\le65\beta_\star^2$ for $s=\beta_\star+i\gamma_\star$.

Here is a sufficient way to exclude that case. For an integer
$N\ge2$ and $1/2<\beta=\operatorname{Re}s\le2$, use the finite sum

$$
P_N(s)=(s-1)\sum_{k=1}^N k^{-s}+N^{1-s}.
$$

Partial summation gives

$$
P_N(s)/s=1-(s-1)\int_1^N \{t\}\,t^{-1-s}\,dt .
$$

Bounding the fractional part by one loses a useful margin.
On $[1,3/2]$ it is at most $1/2$, and $t^{-1-\beta}\ge8/27$.
This saves at least $2/27$ in the integral bound. Hence

$$
|1-P_N(s)/s|\le |s-1|\left(1/\beta-2/27\right)
\le \frac{26|s-1|}{27\beta}.
$$

The [rational implication](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerFloor.lean)
is checked in iPRA. Given a rational error bound $E/Z$ satisfying
the squared upper estimate, it is at most $39/40$ at low height.
A rational upper bound $W/B$ on $|P_N(s)|$ satisfying
$\beta\le\beta E/Z+W/B$ must therefore be at least $1/80$.
The partial summation estimate and the comparison between the
actual Taylor report and this finite sum are now proved in iPRA.
The [prefix lower bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerPrefixLower.lean)
shows $|P_N(s)|\ge1/32$ for $|\gamma|\le1/16$ and
$1/2\le\beta\le2$, at every cutoff and all sufficiently late
precision clocks. The [root sample bound](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerRootSample.lean)
shows that the same literal prefix has modulus at most $1/160$
at every crossed root of the principal Taylor split.
The certificate allows rounding slack because
$1/\beta-2/27<26/(27\beta)$ for $\beta>1/2$.

Combining the two bounds gives $1/16<|\gamma_\star|$ for every
crossed root right of $1/2+1/(16L)$
([`crossed_root_ordinate_gt_sixteenth`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerRootOrdinate.lean),
specialized to `unitContext` as
`unitContext_crossed_root_ordinate_gt_sixteenth`).
These are unconditional iPRA theorems: each one has the form
`Prf PRAAx Γ φ`, which says that an iPRA derivation of `φ`
exists. Nobody needs to write that derivation out explicitly. In a log dilation window of length
$L$, the signed peak phase varies linearly with slope of magnitude
$|\gamma_\star|$. Keep the full phase intervals
$[2\pi k-1/2,2\pi k+1/2]$ inside the window. The cosine exceeds
$3/4$ on them. Their log lengths are between $1/H$ and $16$,
and their gaps are between $(2\pi-1)/H$ and $16(2\pi-1)$.
There are at least $L/(32\pi)-2$ such intervals
(`unitContext_phase_window_count`, again unconditional in
`unitContext`). This gives
the component count required for the dilation band when the
available window has length comparable to the log scale and
the height bound is fixed. [`rh_of_high_root_exclusion`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimePowerHighOrdinate.lean)
records the resulting reduction: `[] ⊢ RiemannIPRA.RH` follows from
`HighRootExclusion` at the two cutoffs. That hypothesis excludes crossed
roots right of the cut with $|\gamma|>1/16$. Still open: proving the two
high-ordinate exclusions.

### Separate all the prime samples at once

For the [interval selection](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2005-L2099) use the period
$\log q$ with integer $q\ge2$. For distinct primes $p,r\le B$,
compare $p q^a$ and $r q^b$. Cancel the smaller power. A prime on
one side differs from a multiple of another prime on the other side.
The absolute gap is at least one and the smaller integer is at most $B$.
The ratio of larger to smaller is therefore at least $1+1/B$.

[`OrdinaryPrimeBands.unique_in_band`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryPrimeBands.lean)
proves in iPRA that a common dilation cannot put two such primes
into $[L,U]$ if $BU<(B+1)L$. Negative lift indices can be cleared
by adding the same integer to both exponents. Rational endpoints and
dilations admit a common denominator.

At a fixed dilation the enlarged neighborhoods used by the random cuts
are disjoint as soon as their log width is below $\log(1+1/B)$.
Here $B$ can be rounded up from $Xm^{2\xi}$ and the width is
$O(m^{-8})$, so this holds eventually in the paper's regime.
Thus for this period one can use a single independence estimate over
all primes, dropping the subdivision by log size. This observation
does not cover an arbitrary real period. It also leaves the concentration
estimate and simultaneous choice over a finite dilation net to prove.

## What would justify changing routes?

1. **A finite explicit formula.** Starting from the failed Taylor cut,
   obtain a common family of dilations with the required weighted excess.
   Budget the error in the roots, their phases, the omitted ordinates,
   higher powers and trimming. The checked calculations above
   give rate, separation, relative phase and pointwise tail bounds.
2. **Quantitative tensor comparison.** Replace the simultaneous choice
   of [tensor functionals](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2342-L2378) and the
   [limiting construction of certificates](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L5501-L5566)
   with bounds usable in the object theory. The proof passes to an
   [ultrafilter](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L5672-L5736) to obtain a limiting algebra
   and uses [another limit](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L5840-L5851) in the activation
   argument. Finite certificates in the conclusion alone give no
   primitive-recursive size bound for varying inputs. These uses of
   limits leave open whether efficient finite replacements exist.
3. **A common scale.** Produce both bounds for one finite tensor at
   the scale allowed by step 1. The paper fixes $\delta$ before sending
   $X$ to infinity. Here $\delta$ varies with the input. The two
   asymptotic error terms must be small enough at a scale where the
   finite Taylor approximation is still valid.

The [Vandermonde example](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L546-L585) also suggests independent
triangular changes at each prime. We already allow
[prime-dependent changes](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Primes/Progressions/OrdinaryInvolutionChangeEndpoint.lean).
The elementary polynomial $Y^p-Y$ vanishes on the prime field. It can
fail on larger residue fields, and the reference
[Frobenius factors](../../grh/Lean/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean)
also involve twisted matrices and cofactors. The example alone does
not supply the required column valuations or multiplicity.
