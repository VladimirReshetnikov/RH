#!/usr/bin/env python3
"""The translated cubic before and after factorial clearing."""

from fractions import Fraction
from math import comb, factorial
import unittest

if __package__:
    from .divided_theta import divided, ordinary, product, residue
    from .sparse_substitution import compose_exact, evaluate, inverse_exact
else:
    from divided_theta import divided, ordinary, product, residue
    from sparse_substitution import compose_exact, evaluate, inverse_exact


def cubic(a, x, y, q, mul):
    xx = mul(x, x)
    return [(u + a*v - w) % q for u, v, w in zip(mul(y, y), mul(x, y), mul(xx, x))]


def iterate(a, d, q):
    y = [0, 1] + [0]*(d-1)
    x = [0]*(d+1)
    for _ in range(d):
        x = cubic(a, x, y, q, lambda u, v: product(u, v, d))
        yield x


class TranslatedCubic(unittest.TestCase):
    def test_derivatives(self):
        d = 19

        def mul(x, y):
            return [sum(comb(n, i)*x[i]*y[n-i] for i in range(n+1)) for n in range(d+1)]

        for q in (4, 9, 30, 143, 2**40, 3**40):
            for a in (-3, 0, 4):
                with self.subTest(q=q, a=a):
                    x, y, _, _ = divided(a, 5, d, q)
                    self.assertEqual(cubic(a, x, y, q, mul), x)

    def test_outer_iteration(self):
        d = 17
        for a in (-3, 0, 1):
            x, y, _, _ = ordinary(a, 0, d)
            # Use the rational series at z, where y has tangent one.
            expected = compose_exact(x, inverse_exact(y))
            self.assertTrue(all(v.denominator == 1 for v in expected))
            self.assertEqual(expected[:4], [0, 0, 1, a])
            for q in (4, 15, 2**34, 3**34):
                row = [residue(v, q) for v in expected]
                for i, polynomial in enumerate(iterate(a, d, q), 1):
                    with self.subTest(a=a, q=q, i=i):
                        self.assertEqual(polynomial[:i+1], row[:i+1])

    def test_cleared_coordinate(self):
        d = 17
        for p in (2, 3, 5, 7):
            for a in (-3, 0, 4):
                q = p**(2*d)
                raw = divided(a, 0, d, q)
                weights = [residue(Fraction(p**n, factorial(n)), q) for n in range(d+1)]
                x, y = [[u*w % q for u, w in zip(v, weights)] for v in raw[:2]]
                with self.subTest(p=p, a=a):
                    self.assertEqual(y[1], p)
                    self.assertEqual(cubic(a, x, y, q, lambda u, v: product(u, v, d)), x)
                    outer = list(iterate(a, d, q))[-1]
                    self.assertEqual(evaluate(outer, y, q), x)
                    # The nonunit tangent hides changes to the outer polynomial.
                    other = outer.copy()
                    other[d] = (other[d]+p**d) % q
                    self.assertEqual(evaluate(other, y, q), x)


if __name__ == "__main__":
    unittest.main()
