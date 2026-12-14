#!/usr/bin/env python3
"""Gaussian correction and the degree-seven factor at the ramified prime."""

from fractions import Fraction
from math import comb, factorial
import unittest

if __package__:
    from .divided_theta import residue
else:
    from divided_theta import residue


def weights(p, d, q):
    # Reduce only after cancelling powers of p over the rationals.
    return [residue(Fraction(p**j, factorial(j)), q) for j in range(d + 1)]


class GaussianQuotient(unittest.TestCase):
    def test_gaussian_rows(self):
        d = 31
        for p in (2, 3, 5, 7):
            for q in (p, p**2, p**(2*d)):
                weight = weights(p, d, q)
                for u in (-11, 0, 1, 4):
                    with self.subTest(p=p, q=q, u=u):
                        # G' = -e t G, with -e = 2u.
                        e = -2*u % q
                        raw = [1, 0]
                        for n in range(1, d):
                            raw.append(-e*n*raw[n-1] % q)
                        actual = [w*t % q for w, t in zip(weight, raw)]
                        expected = [0] * (d + 1)
                        for j in range(d//2 + 1):
                            expected[2*j] = weight[j] * pow(p*u, j, q) % q
                        self.assertEqual(actual, expected)

    def test_septic_factor(self):
        # Work over (Z/qZ)[k]/(k²-7). All series are even, so we only
        # need the square of the speed. This test concerns the factor
        # identity alone. Seven is not a unit here.
        p, d = 7, 32
        q = p**(2*d)
        zero, one, k = (0, 0), (1, 0), (0, 1)

        def add(*values):
            return tuple(sum(row) % q for row in zip(*values))

        def scale(n, a):
            return (n*a[0] % q, n*a[1] % q)

        def mul(a, b):
            return ((a[0]*b[0] + 7*a[1]*b[1]) % q,
                    (a[0]*b[1] + a[1]*b[0]) % q)

        def row(f, g, n):
            return add(*(scale(comb(n, j), mul(f[j], g[n-j])) for j in range(n+1)))

        # Raw derivatives with a² = 3k and b = 0.
        x, v, t = [zero, zero], [zero], [one]
        for n in range(d):
            x.append(add(scale(2*(n == 0), one), scale(6, row(x, x, n)),
                         scale(3, mul(k, x[n]))))
            v.append(x[n])
            t.append(scale(-1, row(t, v, n)))
        weight = weights(p, d, q)
        x = [scale(w, a) for w, a in zip(weight, x)]
        t = [scale(w, a) for w, a in zip(weight, t)]
        self.assertEqual(t[1::2], [zero] * (d//2))

        def product(f, g):
            return [add(*(mul(f[i], g[n-i]) for i in range(n+1))) for n in range(d+1)]

        square = product(x, x)
        cube = product(x, square)
        poly = [add(scale(n == 0, one), scale(2, mul(k, x[n])),
                    scale(7, square[n]), mul(k, cube[n])) for n in range(d+1)]

        def sides(h):
            # Compare F(zt) and F(t)^7 P(x(pt)) with z² = -7 and
            # F(t) = T(pt) exp(p h t²).
            power, correction = one, [zero] * (d+1)
            for j in range(d//2 + 1):
                correction[2*j] = scale(weight[j], power)
                power = mul(h, power)
            f = product(t, correction)
            rhs = poly
            for _ in range(7):
                rhs = product(rhs, f)
            return [scale((-7)**(n//2), a) for n, a in enumerate(f)], rhs

        h = scale(-1, k)
        self.assertEqual(*sides(h))
        self.assertNotEqual(*sides(add(h, one)))


if __name__ == "__main__":
    unittest.main()
