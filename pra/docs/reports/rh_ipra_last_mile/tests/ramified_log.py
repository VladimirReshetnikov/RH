#!/usr/bin/env python3
"""Ramified logarithmic rows and their two surviving terms.

Use rho = X^(p-1), rho^2 = p U, U V = 1. The weight tests use formal
rho and arbitrary unit U. The exact curve test uses p=7, k^2=7,
a^2=3k and rho=-k, hence U=1. In this normalization 2h=rho gamma.
"""

from fractions import Fraction as Q
from math import factorial
import unittest

if __package__:
    from .projected_log import compose, differential, raw_curve, residue, slope, unit_power, valuation
else:
    from projected_log import compose, differential, raw_curve, residue, slope, unit_power, valuation


def cofactor_inverse(p, q, k):
    """Invert the part of k prime to p."""
    u = valuation(p, k)
    return u, pow(k // p**u, -1, q)


class RamifiedWeights(unittest.TestCase):
    def test_two_integrations(self):
        for p in (3, 5, 7, 11, 13, 19, 37, 61):
            q = p**12
            U = p - 1
            V = pow(U, -1, q)

            def term(a, e):
                """Represent a rho^e by its basis index and integer coefficient."""
                self.assertGreaterEqual(e, 0)
                return e % 2, a * pow(p * U, e // 2, q) % q

            surviving = []
            losses = []
            for r in range(1, 97):
                k = 1 + r*(p-1)
                u, c = cofactor_inverse(p, q, k)
                # A_r = a rho^m chi_r, independent of the outer index.
                a, m = c * pow(U, u, q) * V, r+1-2*u
                self.assertEqual(term(k*a, m), term(p, r-1))
                for s in range(97-r):
                    ell = r+s
                    j = 2 + ell*(p-1)
                    v, f = cofactor_inverse(p, q, j)
                    if 2*(u+v) > ell:
                        losses.append((r, s))
                    elif ell % 2:
                        self.assertLessEqual(2*(u+v), ell-1)
                    # W_1 = V Omega where rho omega_1 = p Omega.
                    # Thus rho^b W_s = rho^s omega_s for all s.
                    b = s + int(s == 1)
                    e = r+1+b-2*(u+v)
                    t = f*c * pow(U, u+v, q) * V
                    self.assertEqual(term(j*t, e), term(a, m+b))
                    if e == 0:
                        factor = t * (V if s == 1 else 1)
                        surviving.append((r, s, factor % q))
            self.assertEqual(losses, [(1, 0), (1, 1)] + ([(4, 1)] if p == 3 else []))
            self.assertEqual(surviving, [(1, 0, pow(p+1, -1, q)), (1, 1, pow(2, -1, q))])


def ramified_seven(terms):
    """Return Y, rho^s omega_s, rho^(r-1) chi_r and the raw comparison data."""
    p, width = 7, 6
    x, theta = raw_curve(2 + width*terms)
    rows = range(terms+1)
    # X Y(z) = T(Xz), T = [x'/2]_1. A factor k occurs in x_j for
    # j divisible by four. The displayed powers absorb every such k.
    y = [Q((-1)**r * p**((r+1)//2) * x[2+r*width], 2*factorial(1+r*width)) for r in rows]
    factors = [0] + [(-1)**(r-1) * p**(r//2) for r in rows[1:]]
    g = [Q(factors[r] * x[r*width], factorial(r*width)) for r in rows]
    omega = differential([Q(1)] + [Q(0)]*terms, y, 0, width)
    chi = differential([-v for v in g], y, 0, width)
    return y, omega, chi, g, factors, theta


class RamifiedLog(unittest.TestCase):
    def test_seven(self):
        p, width, terms = 7, 6, 56
        rows = range(terms+1)
        d = 2 + width*terms
        q = p**(2*d)
        y, omega, chi, g, factors, theta = ramified_seven(terms)
        self.assertEqual(y[1], Q(-33, 16))
        self.assertEqual(omega[1]/p, -y[1])
        self.assertEqual(chi[1], Q(-3, 8))
        for r in rows:
            self.assertNotEqual(y[r].denominator % p, 0)
            # Undo the rho factors when checking integrality in Z_7[k].
            self.assertNotEqual((omega[r] / p**((r+1)//2)).denominator % p, 0)
            self.assertNotEqual((chi[r] / p**(r//2)).denominator % p, 0)
        powers = [1]
        while powers[-1]*p <= d:
            powers.append(powers[-1]*p)
        self.assertEqual([residue(v, p) for v in y], [int(1+i*width in powers) for i in rows])

        inner = [p * v / (1+r*width) for r, v in enumerate(chi)]
        psi = [Q(0)]*len(rows)
        surviving = []
        for r in rows[1:]:
            for s in range(terms+1-r):
                v = inner[r] * omega[s] / (2+(r+s)*width)
                psi[r+s] += v
                if residue(v, p):
                    surviving.append((r, s, residue(v, p)))
        self.assertEqual(surviving, [(1, 0, 4), (1, 1, 5)])

        # Check the uncorrected part by two independent calculations.
        xi = compose(psi, y, 2, width)
        delta = slope(theta, p, q)
        for ell in rows[1:]:
            j = 2 + ell*width
            self.assertEqual(j*(j-1)*xi[ell], -p*g[ell])
            self.assertEqual(residue(j*p**(j-1)*xi[ell], q), delta[j]*factors[ell] % q)

        # After projection Xi = gamma (Y² - z²/2) exactly when
        # chi_1 = 2 gamma in the residue ring. Vary the quadratic split.
        square = unit_power(y, 2, terms)
        for gamma in (2, 2+p, 0, -2):
            actual = [residue(v + (Q(gamma, 2) if i == 0 else 0), p) for i, v in enumerate(xi)]
            target = [residue(gamma * (v - (Q(1, 2) if i == 0 else 0)), p)
                      for i, v in enumerate(square)]
            self.assertEqual(actual == target, residue(chi[1] - 2*gamma, p) == 0)
            if gamma == 0:
                self.assertEqual((actual[0], actual[1], target[1]), (0, 4, 0))


if __name__ == "__main__":
    unittest.main()
