#!/usr/bin/env python3
"""Check the signed unit action and the timing of coefficient projection."""

from itertools import product
from math import gcd
import unittest

if __package__:
    from .routed_forms import Polynomials
else:
    from routed_forms import Polynomials


def sites(h):
    return [u for u in range(h) if gcd(u, h) == 1]


def action(h, multiplier):
    labels = sites(h)
    return [sum(v < multiplier * u % h for v in labels) for u in labels]


class CyclotomicFrame(unittest.TestCase):
    def test_site_permutations(self):
        for h, p in product(range(1, 36), (2, 3, 5, 7)):
            if h % p == 0:
                continue
            labels = sites(h)
            phi = len(labels)
            order = next(n for n in range(1, phi + 1) if pow(p, n, h) == 1 % h)
            for width in (1, 2, 5):
                degree = order * width
                self.assertGreaterEqual(degree, width)
                self.assertEqual(pow(p, degree, h), 1 % h)
            for e in range(6):
                route = action(h, -pow(p, e, h))
                back = action(h, -pow(p, e * (phi - 1), h))
                for i, u in enumerate(labels):
                    self.assertEqual(back[route[i]], i)
                    self.assertEqual(route[back[i]], i)
                    self.assertEqual((p**e * u + labels[route[i]]) % h, 0)

    def test_restrict_after_resolution(self):
        # H = B = c = 5, k = 1. The scalar 1/(Bk) is 1 in characteristic 2.
        # Use an explicit field of degree ord_5(2) * 2, independently of search.
        field = Polynomials(2, 4, (1, 1, 0, 1, 1, 0, 0, 0))
        small = Polynomials(2, 4, (0, 0))
        g = field.add((1, field.x), (1, field.one))
        self.assertEqual(field.power(g, 255), field.one)
        for q in (3, 5, 17):
            self.assertNotEqual(field.power(g, 255 // q), field.one)
        z = field.power(g, 255 // 5)
        self.assertEqual(field.power(z, 5), field.one)
        for t in range(1, 5):
            a = field.power(z, t)
            diff = field.add((1, field.one), (-1, a))
            d = field.power(diff, 254)
            self.assertEqual(d, field.add((1, field.one), (1, field.mul(a, d))))

        rows = [(5, [field.power(z, r * u) for u in sites(5)]) for r in range(5)]
        route = action(5, -2)
        self.assertEqual(route, [2, 0, 3, 1])
        for u, v in product(range(4), repeat=2):
            self.assertEqual(field.gram(rows, 1, u, v), field.one if v == route[u] else {})

        def restrict(poly):
            return {key: c for key, c in poly.items() if key[0] < 2}

        scale = field.add((1, field.power(field.x, 7)), (1, g))
        for j in range(3):
            self.assertEqual(field.forms(rows, 1, j), field.routed(route, 1, j))
            terms = [(w, restrict(field.mul(scale, field.forms([(1, row)], 1, j))))
                     for w, row in rows]
            self.assertEqual(small.add(*terms), small.mul(restrict(scale), small.routed(route, 1, j)))

    def test_early_projection_loses_terms(self):
        # In the auxiliary field X * X^7 reduces to 1 + X + X^3 + X^4.
        field = Polynomials(2, 4, (1, 1, 0, 1, 1, 0, 0, 0))
        small = Polynomials(2, 4, (0, 0))
        full = field.mul(field.x, field.power(field.x, 7))
        self.assertEqual({k: c for k, c in full.items() if k[0] < 2},
                         small.add((1, small.one), (1, small.x)))
        self.assertEqual(small.mul(small.x, small.power(small.x, 7)), {})


if __name__ == "__main__":
    unittest.main()
