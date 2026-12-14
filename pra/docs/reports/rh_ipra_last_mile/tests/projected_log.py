#!/usr/bin/env python3
"""Projected theta logarithm at p = 3 and 5 for a² = 3k, k² = 7.

The tangent-one parameter is T(z) = [y(z)]_1 = [x'(z)/2]_1.
Work over the rationals until an explicitly integral reduction.
"""

from fractions import Fraction as Q
from math import comb, factorial
import unittest

if __package__:
    from .divided_theta import residue
else:
    from divided_theta import residue


def raw_curve(d):
    # Raw derivatives in Z[k]. For n even, x_n and theta_n have a
    # single component, rational or k times rational, alternating with n.
    x = [0]*(d+2)
    theta = [1]+[0]*d
    for n in range(0, d-1, 2):
        # x'' = 2 + 6x² + 3kx. x_n has a factor k for n = 0 mod 4.
        square = sum(comb(n, j)*x[j]*x[n-j]*(7 if j%4 == (n-j)%4 == 0 else 1)
                     for j in range(2, n, 2))
        x[n+2] = 2*(n == 0) + 6*square + (21 if n%4 == 0 else 3)*x[n]
        # theta' = -v theta, v' = x. theta_n contains k for n = 2 mod 4.
        theta[n+2] = -sum(comb(n+1, j)*theta[j]*x[n-j]*
                          (7 if j%4 == 2 and (n-j)%4 == 0 else 1)
                          for j in range(0, n+1, 2))
    return x, theta


def unit_power(f, e, d):
    """Coefficients through d of g = f^e, using f g' = e f' g."""
    assert f[0] == 1
    g = [Q(1)]
    for j in range(1, d+1):
        g.append(sum(((e+1)*i-j)*f[i]*g[j-i] for i in range(1, j+1))/j)
    return g


def compose(a, f, b, width):
    """Write z^b sum a_i z^(i*width) at z f(z^width), omitting z^b."""
    out = [Q(0)]*len(a)
    for i, v in enumerate(a):
        for j, t in enumerate(unit_power(f, b+i*width, len(a)-1-i)):
            out[i+j] += v*t
    return out


def differential(a, t, b, width):
    # Solve g(T(z)) T'(z) = z^b sum a_i z^(i*width), one pivot at a time.
    tail = a.copy()
    dt = [(1+i*width)*v for i, v in enumerate(t)]
    for i in range(len(a)):
        row = unit_power(t, b+i*width, len(a)-1-i)
        for j in range(1, len(row)):
            tail[i+j] -= tail[i]*sum(row[h]*dt[j-h] for h in range(j+1))
    return tail


def slope(theta, p, q):
    # Solve theta(pz)*D = z*d(theta(pz))/dz by modular convolution.
    # The optional quadratic in log theta is outside the selected class.
    f = [v*residue(Q(p**n, factorial(n)), q) % q for n, v in enumerate(theta)]
    out = [0]*len(f)
    for n in range(2, len(f), 2):
        out[n] = (n*f[n] - sum(out[j]*f[n-j]*(7 if j%4 == (n-j)%4 == 2 else 1)
                              for j in range(2, n, 2))) % q
    return out


def valuation(p, n):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


class ProjectedLog(unittest.TestCase):
    def check(self, p, terms):
        width = p*p-1
        m = p+1
        d = m + terms*width
        q = p**(2*d)
        x, theta = raw_curve(d)
        rows = range(terms+1)
        degrees = [m + i*width for i in rows]
        # T is rational. Every selected x, chi, A, Psi, Xi coefficient
        # has the common basis element 1 at 3 or k at 5, left implicit.
        t = [Q(x[2+i*width], 2*factorial(1+i*width)) for i in rows]
        a = [Q(x[j-2], factorial(j-2)) for j in degrees]
        b = (p**(p*p)-p)*t[1]
        self.assertEqual(residue(b, p), {3: 2, 5: 1}[p])
        u = -1/b
        y = [v*(p*u)**i for i, v in enumerate(t)]
        omega = differential([Q(1)]+[Q(0)]*terms, t, 0, width)
        chi = differential(a, t, p-1, width)
        for v in omega + chi + y:
            self.assertNotEqual(v.denominator % p, 0)
        self.assertEqual(omega[1], -p*p*t[1])
        self.assertEqual(residue(omega[1], p), 0)

        # A_j at exponent p+jI. Integrate A(t) omega(Xt) once.
        A = [-p*(p*u)**i*chi[i]/(j-1) for i, j in enumerate(degrees)]
        psi, exceptions = [], []
        for i, j in enumerate(degrees):
            terms_i = []
            for r in range(i+1):
                den = (p+r*width)*j
                loss = valuation(p, den)
                self.assertLessEqual(loss, i+1)
                if i and loss > i:
                    exceptions.append((i, r))
                    self.assertEqual(i-r, 1)
                term = A[r]*(p*u)**(i-r)*omega[i-r]/j
                # Cancel p-powers first. Every denominator left is a unit.
                scalar = -p**(i+1-loss)*pow(den//p**loss, -1, q)
                coeff = residue(u**i*chi[r]*omega[i-r], q)
                self.assertEqual(residue(term, q), scalar*coeff % q)
                if i:
                    self.assertEqual(residue(term, p), 0)
                terms_i.append(term)
            psi.append(sum(terms_i))
        self.assertEqual(exceptions, [(1, 0), (4, 3)] if p == 3 else [(1, 0)])
        self.assertEqual(psi[0], {3: Q(-1, 4), 5: Q(-1, 24)}[p])
        # The report's lambda is the leading projected coefficient of
        # log(theta(pz)/theta(z)^(p²))/p. The inert multiplier is -1.
        lam = (p**m-p*p)/Q(p) * (-a[0]/(m*(m-1)))
        self.assertEqual((1-p**(m-2))*psi[0], -lam)

        # Compare both antiderivatives with independent raw coefficients.
        first = compose(A, y, p, width)
        xi = compose(psi, y, m, width)
        delta = slope(theta, p, q)
        for i, j in enumerate(degrees):
            self.assertEqual(first[i]*(j-1), -p*(p*u)**i*a[i])
            self.assertEqual(j*xi[i], first[i])
            self.assertEqual(residue(j*p**(j-1)*xi[i], q),
                             delta[j]*residue((p*u)**i, q) % q)
        # Canonical division of T(pXz)/X by degree powers of p loses
        # digits. A degree-j monomial in Psi uses inputs of degree at
        # most j-p, so j*p^(j-1) restores the required precision.
        canonical = []
        for i in rows:
            clear = p**(1+i*width)
            num = residue(clear*t[i], q)*residue((p*u)**i, q) % q
            self.assertEqual(num % clear, 0)
            canonical.append(Q(num//clear))
        lifted = compose(psi, canonical, m, width)
        self.assertNotEqual([residue(v, q) for v in lifted], [residue(v, q) for v in xi])
        for i, j in enumerate(degrees):
            self.assertEqual(residue(j*p**(j-1)*(lifted[i]-xi[i]), q), 0)

        # A wrong sign in X^I = -p/b changes the first Frobenius term.
        self.assertNotEqual(residue(-y[1], p), 1)
        yr = [residue(v, p) for v in y]
        powers = [1]
        while powers[-1]*p*p <= d:
            powers.append(powers[-1]*p*p)
        self.assertEqual(yr, [int(1+i*width in powers) for i in rows])
        pairs = [v+p*w for v in powers for w in powers]
        self.assertEqual([residue(v, p) for v in xi],
                         [residue(psi[0]*pairs.count(j), p) for j in degrees])

    def test_three(self):
        self.check(3, 10)

    def test_five(self):
        self.check(5, 26)


if __name__ == "__main__":
    unittest.main()
