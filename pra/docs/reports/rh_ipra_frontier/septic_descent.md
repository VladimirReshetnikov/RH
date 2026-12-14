# Degree seven in the scalar ramified packet

## Result

**Changing the marked point** puts the degree-seven polynomial map
in the existing positive-sign chart over the standard packet at 7. A basis change
alone cannot make the original coefficients available. The marked change
has a separate effect on the theta function which must be accounted for
when comparing with the prescribed global source.

Run `python3 -B tests/septic_descent.py -v` from this directory. The script checks
the formulas over the exact quadratic algebra, their full polynomial
reductions at 7 and the divided-power identities through degree 16 at
precisions 2, 4, 16 and 64. It also checks that the explicit iteration
and Newton's method give the same lift at six precisions.

## Choice of local coordinates

Take the scalar packet with $p=7,I=6,D=12,b=1$ and
$X^{12}=-7$. Write $\rho=X^6$ and $\alpha=-\rho$, so
$\alpha^2=-7$. The full residue after reduction modulo $\rho$
is $\mathbf F_7[X]/X^6$, with residue field $\mathbf F_7$.
There is no square root of $-1$ in that field. At precision at least
two there is also no square root of 7 in the packet. Such a root must
have X-adic order six, and its leading coefficient would square to
$-1$ modulo X. Both arguments survive a basis change.

Temporarily work over characteristic zero with $i^2=-1,k^2=7,ik=\alpha$.
In the original chart write $x_0'=2w_0$ and
$w_0^2=x_0+(3k/4)x_0^2+x_0^3$. For $\eta^2=i$, set
$x_0(\eta z)=iT(z)$. Then
$$
  (T')^2=4W(T),\qquad W(t)=t+(3\alpha/4)t^2-t^3 .
$$
The two other marked roots are $r=(1+3\alpha)/8$ and
$s=(-1+3\alpha)/8$. Take
$$
  u=(3+\alpha)/8,\qquad \lambda=(1+\alpha)/2 .
$$
Here $u^2=r/4$, $u\lambda^2=-1$, and
$\lambda^2+2=\lambda$. Write the branch at r in the form
$T_r(\lambda z)=r+u x(z)$. Direct expansion gives
$$
 \frac{\lambda^2}{u^2}W(r+u x)=x+\frac{a^2}{4}x^2+x^3,\qquad
 a^2=\frac{15+3\alpha}{2}=6+3\lambda .
$$
The prescribed square has residue 4. Lift the simple root $a=2$
modulo $\alpha$ in the quadratic subring, using the map
$a\mapsto(a+(6+3\lambda)/a)/2$. Each step squares the error
up to a unit. There is also a direct lift at precision $7^m$.
Set $V_0=0$, $V_{j+1}=(3+\rho)/32+\rho V_j^2$ and
$a=2-4\rho V_{2m}$. Each $V_{j+1}-V_j$ is divisible by $\rho^j$, and $\rho^{2m}=0$. Substituting the fixed point
gives $2a^2=8-\rho(3+\rho)=15+3\alpha$. This ensures $a\equiv2$ even modulo the full
parameter ideal $(\rho)$. The coordinate $y=x'/2-ax/2$
gives exactly the existing system
$x'=2y+ax,\ y'=1+3x^2-ay$.
The j-invariant check is
$(a^4-48)^3=-3375(a^4-64)$, with unit denominator.

## Polynomial certificate

Put $w=\lambda$ in the following coefficient lists in increasing
degree. The letter w here denotes a scalar in the quadratic subring.
The transformed speed is $2w-1=\alpha$. The polynomials are
$$
\begin{aligned}
 P&=1+(w+3)x+\alpha x^2+\alpha x^3,\\
 B&=P^2=[1,2w+6,11w+5,18w-16,14w-21,-14,-7],\\
 A&=x^7 B(1/x).
\end{aligned}
$$
The polynomial C has palindromic degree-12 coefficients, starting
with the following entries through its center.
$$
 [2w-1,8w-4,19w+36,120w+172,312w+309,412w+304,369w+302].
$$
In the signed chart the original cubic factor becomes
$P_-(t)=1+2\alpha t-7t^2-\alpha t^3$.
The new P is $P_-(r+ux)/P_-(r)$, where
$P_-(r)=(9-5\alpha)/128$ is a unit.
The script checks both the translation and the final identities
directly. Writing $H=4x+a^2x^2+4x^3, K=H'/2$, they are
$$
\begin{aligned}
 BA'-AB' &= \alpha C,\\
 (BC'-2CB')H+CBK &= \alpha B(2B^2+6A^2+a^2AB),\\
 H(P''P-P'^2)+KP'P &= (7x+e)P^2-\alpha^2A.
\end{aligned}
$$
The constant is $e=\lambda^2(4\alpha-14r)=7+\alpha=6+2w$.
In the intermediate signed chart the horizontal term in the
theta equation carries a minus sign. The factor
$-u\lambda^2=1$ restores the positive sign.
Take $h=-e/4=\rho A_0$ with $A_0=(1-\alpha)/4$.
Every positive coefficient of P is divisible by $\rho$.
An independent check on the horizontal row uses
$x^{(6)}(0)=2a^4+144=225+45\alpha$.
The difference from $4 A_0$ is $224+46\alpha$, a multiple
of $\rho$.

Modulo $\rho$, P and B reduce to 1, A to $x^7$, and C to
$(x+x^2+x^3)^3$. Hence the velocity coordinate $x'/2$
transforms by seventh power. As $a/2$ reduces to 1,
the y-coordinate transforms by seventh power as well.
The action has leading coefficient $b=1$, consistent with
the chosen sign of $\alpha$.

## The marked theta comparison

A change of the marked two-torsion point need not preserve a given
theta series. In characteristic zero its effect can be calculated.
On the signed model use
$$
 T_r=F(T),\quad F(t)=s+\frac{s(s-r)}{t-s},\quad F(0)=r .
$$
The script verifies $F'(t)^2W(t)=W(F(t))$ and
$$
 \tfrac12(\log(1-T/s))''=T_r-T .
$$
Let $\theta_0,\theta_1$ be normalized to value one and first
derivative zero at the origin with logarithmic second derivatives
$-x_0-2k/7$ and $-x-e/14$, respectively.
Since $ue/14=r-2\alpha/7$, the second derivative of
$\log(\theta_0(\eta z)/\theta_1(z/\lambda))$ is
$T-T_r$. Integrating at the initial point gives
$$
 \theta_0(\eta z)=\theta_1(z/\lambda)
   \sqrt{1+4u x(z/\lambda)}.
$$
The identity uses $1-T/s=1/(1+4u x(z/\lambda))$, and the square
root has constant one. The multiplier is an integral unit as a
formal series in the horizontal coordinate at 7 by the unit derivative
2 in the square-root recursion. This comparison still uses the
auxiliary scalar $\eta$ in the argument of the original theta.

## Scope for formalization

The [polynomial identities](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticMap.lean) use only the
quadratic equation for w, the equation for the curve coefficient
and ring arithmetic. The [coefficient tables](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticTables.lean)
and [two certificates](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticExplicit.lean) compute the
map and theta data from a code for w. The
[scalar identities](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticScalars.lean) and
[derivative factor](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/DescendedSepticFactor.lean) explain how the new
mark enters the prime-row comparison. The
[quadratic lift](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/NilpotentSquareRoot.lean) works over a coefficient
system with a nilpotent parameter.

The [ordinary series identity](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/TerminalNullCouplingThetaShiftedSeven.lean) now realizes the
change of mark at finite precision in the embedded proof. Choose
γ with (γ² + 1)¹² = −7, set X = γ² + 1, and use T = X³. The
[eighth root](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/ExtensionRoots.lean) is obtained by correcting γ across
the nilpotent ideal generated by X. The
[squared identity](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryMarkedSquare.lean) and the
[recovery argument](../../../Derivations/Lean/IPRADerivations/Algebra/DividedPowers/OrdinaryRecovery.lean) determine the normalized
multiplier without dividing by X.

The next comparison must identify the resulting local product
with the prescribed global coefficients, including the chosen
differential and the scalar reading after summation. Uniform
constructions for the other discriminants are also needed.
