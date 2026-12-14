#!/usr/bin/env python3
"""Check theta addition and the discriminant -7 quotient on raw tables."""

from math import comb
import unittest

if __package__:
    from .divided_theta import divided
else:
    from divided_theta import divided


def mul(f, g, q):
    """Multiply derivative tables over Z/qZ."""
    return [sum(comb(n, j) * f[j] * g[n-j] for j in range(n+1)) % q
            for n in range(len(f))]


def scale(f, r, q):
    return [v * pow(r, j, q) % q for j, v in enumerate(f)]


class ThetaProducts(unittest.TestCase):
    def test_addition(self):
        for q in (2, 4, 9, 25, 49, 81, 143):
            for a, b in ((0, 0), (-3, 4), (7, 5)):
                x, _, _, t = divided(a, b, 24, q)
                for r, s in ((0, 0), (1, 1), (2, -2), (3, 2), (5, 7)):
                    with self.subTest(q=q, a=a, b=b, r=r, s=s):
                        left = mul(scale(t, r+s, q), scale(t, r-s, q), q)
                        pair = mul(scale(t, r, q), scale(t, s, q), q)
                        xx = mul(scale(x, r, q), scale(x, s, q), q)
                        den = [1] + [-v for v in xx[1:]]
                        right = mul(mul(pair, pair, q), den, q)
                        self.assertEqual(left, right)
                        den[-1] += 1
                        self.assertNotEqual(left, mul(mul(pair, pair, q), den, q))

    def test_septic(self):
        for q in (37**2, 53**2):
            root = {v*v % q: v for v in range(q)}
            k, i = root[7], root[q-1]
            a = root[3*k % q]
            b = 2 * pow(k, -1, q) % q
            x, _, _, t = divided(a, b, 32, q)
            x2 = mul(x, x, q)
            x3 = mul(x2, x, q)
            poly = [((j == 0) + 2*k*u + 7*v + k*w) % q
                    for j, (u, v, w) in enumerate(zip(x, x2, x3))]
            result = poly
            for _ in range(7):
                result = mul(result, t, q)
            self.assertEqual(scale(t, i*k, q), result)


if __name__ == "__main__":
    unittest.main()
