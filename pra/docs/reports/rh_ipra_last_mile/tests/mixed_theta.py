#!/usr/bin/env python3
"""Mixed theta ratios for discriminant -7 at two inert primes."""

from itertools import product
from math import comb
import unittest

if __package__:
    from .gaussian_quotient import weights
    from .lifted_twist import power
else:
    from gaussian_quotient import weights
    from lifted_twist import power


ZERO, ONE = (0, 0), (1, 0)
DELTA = 7


class Grid:
    """Ordinary jets with coefficients x + yα modulo q, α² = -7."""

    def __init__(self, p):
        self.p = p
        self.d = d = p*p - 1
        self.q = q = p**(2*d)
        self.unit = [ONE] + [ZERO]*d
        # At 3, 7 is a square. At 5, lift 2 to i with i² = -1 and take k = iα.
        self.k = (pow(7, (q//p+1)//2, q), 0) if p == 3 else (0, pow(2, q//p, q))
        self.x, self.t = self.curve()
        self.h = {}
        for l, m in product(range(DELTA+1), range(4)):
            self.h[l, m] = self.quotient(self.rescale(self.t, (l, m)),
                                         self.power(self.t, l*l + DELTA*m*m))
        self.c = self.h[1, 1]
        self.u = {(l, m): self.quotient(h, self.power(self.c, l*m))
                  for (l, m), h in self.h.items()}

    def add(self, *values):
        return tuple(sum(row) % self.q for row in zip(*values)) if values else ZERO

    def scale(self, n, a):
        return (n*a[0] % self.q, n*a[1] % self.q)

    def mul(self, a, b):
        x, y = a
        z, w = b
        return ((x*z - DELTA*y*w) % self.q, (x*w + y*z) % self.q)

    def curve(self):
        # Compute raw derivatives using x'' = 2 + 6x² + a² x, a² = 3k,
        # v' = x and T' = -v T. These equations need only the square of a.
        def row(f, g, n):
            return self.add(*(self.scale(comb(n, j), self.mul(f[j], g[n-j]))
                              for j in range(n+1)))

        x, v, t = [ZERO, ZERO], [ZERO], [ONE]
        for n in range(self.d):
            x.append(self.add((2*(n == 0), 0), self.scale(6, row(x, x, n)),
                              self.scale(3, self.mul(self.k, x[n]))))
            v.append(x[n])
            t.append(self.scale(-1, row(v, t, n)))

        # Clear factorials before reduction. Form X = x(pt) and T(pt) exp(p h t²).
        w = weights(self.p, self.d, self.q)
        x = [self.scale(j, a) for j, a in zip(w, x)]
        t = [self.scale(j, a) for j, a in zip(w, t)]
        h = self.scale(-self.p*pow(7, -1, self.q), self.k)
        correction = [ZERO]*(self.d+1)
        term = ONE
        for j in range(self.d//2+1):
            correction[2*j] = self.scale(w[j], term)
            term = self.mul(h, term)
        return x, self.product(t, correction)

    def product(self, f, g):
        return [self.add(*(self.mul(f[j], g[n-j]) for j in range(n+1)
                           if f[j] != ZERO and g[n-j] != ZERO))
                for n in range(self.d+1)]

    def power(self, f, n):
        return power(f, n, self.product, self.unit)

    def quotient(self, f, g):
        # Solve g*u = f directly so the test does not depend on a power period.
        if g[0] != ONE:
            raise ValueError("expected a principal denominator")
        u = []
        for n, a in enumerate(f):
            tail = self.add(*(self.mul(g[j], u[n-j]) for j in range(1, n+1)))
            u.append(self.add(a, self.scale(-1, tail)))
        return u

    def rescale(self, f, z):
        out, term = [], ONE
        for a in f:
            out.append(self.mul(term, a))
            term = self.mul(z, term)
        return out

    def denominator(self, r, s):
        xx = self.product(self.rescale(self.x, r), self.rescale(self.x, s))
        return [self.add(a, self.scale(-1, b)) for a, b in zip(self.unit, xx)]

    def divisible(self, f):
        return all(c % self.p**n == 0 for n, row in enumerate(f) for c in row)


class MixedTheta(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.grids = [Grid(p) for p in (3, 5)]

    def test_inert_seed(self):
        for g in self.grids:
            with self.subTest(p=g.p):
                self.assertEqual(pow(-7, (g.p-1)//2, g.p), g.p-1)
                self.assertEqual(g.mul(g.k, g.k), (7, 0))
                # The septic multiplier at α supplies H(0,1).
                x2 = g.product(g.x, g.x)
                x3 = g.product(x2, g.x)
                poly = [g.add(a, g.scale(2, g.mul(g.k, b)), g.scale(7, c), g.mul(g.k, e))
                        for a, b, c, e in zip(g.unit, g.x, x2, x3)]
                self.assertEqual(g.h[0, 1], poly)
                self.assertTrue(g.divisible(g.x))
                # The first defect of the corrected series occurs at degree p+1.
                self.assertTrue(g.divisible(g.t[:g.p+1]))
                self.assertFalse(g.divisible(g.t[:g.p+2]))
                self.assertNotEqual(g.c[-1], ZERO)
                self.assertNotEqual(g.u[2, 1], g.h[2, 1])
                for key in g.h:
                    self.assertTrue(g.divisible(g.h[key]), key)
                    self.assertTrue(g.divisible(g.u[key]), key)

    def test_horizontal_vertical(self):
        for g in self.grids:
            u = g.u
            self.assertEqual(u[0, 1], g.h[0, 1])
            for key in ((0, 0), (1, 0), (1, 1)):
                self.assertEqual(u[key], g.unit)
            for l, m in u:
                for i, j in ((1, 0), (0, 1)):
                    plus, minus = (l+i, m+j), (l-i, m-j)
                    if plus not in u or minus not in u:
                        continue
                    with self.subTest(p=g.p, center=(l, m), step=(i, j)):
                        pair = g.product(u[l, m], u[i, j])
                        den = g.denominator((l, m), (i, j))
                        self.assertEqual(g.product(u[plus], u[minus]),
                                         g.product(g.product(pair, pair), den))

    def test_mixed_power(self):
        for g in self.grids:
            with self.subTest(p=g.p):
                pair = g.product(g.h[0, 1], g.h[DELTA, 0])
                den = g.denominator((0, 1), (DELTA, 0))
                rhs = g.product(g.product(pair, pair), den)
                shifted = g.rescale(g.h[0, 1], (1, 1))

                def lhs(c, u):
                    return g.product(g.power(c, 2*DELTA), g.product(u, shifted))

                self.assertEqual(lhs(g.c, g.u[DELTA, 1]), rhs)
                # Recover C from its 14th power by inverting 14 modulo
                # the exponent bound for principal units.
                outer = g.quotient(rhs, g.product(g.u[DELTA, 1], shifted))
                inverse = pow(2*DELTA, -1, g.q**(g.d+1))
                self.assertEqual(g.power(outer, inverse), g.c)

                # Recompute U with a damaged C. The correction absorbs
                # only seven of the fourteen spurious factors.
                bad = g.c.copy()
                bad[2] = g.add(bad[2], ONE)
                self.assertFalse(g.divisible(bad))
                damaged = g.quotient(g.h[DELTA, 1], g.power(bad, DELTA))
                self.assertNotEqual(lhs(bad, damaged), rhs)


if __name__ == "__main__":
    unittest.main()
