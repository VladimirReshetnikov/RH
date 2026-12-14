#!/usr/bin/env python3
"""Check the copied Fourier construction by direct polynomial arithmetic."""

from itertools import product
import unittest

if __package__:
    from .routed_forms import Polynomials
else:
    from routed_forms import Polynomials


def fourier_rows(ring, labels, order, width, copies, bound, k):
    assert order * copies == bound**2
    a = pow(bound * k, -1, ring.p)
    weight = copies * k**2
    assert (order * weight * a**2) % ring.p == 1
    for h, c in product(range(order), range(width)):
        yield weight, [
            ring.add((a, ring.power(ring.x, h * label))) if i == c else {}
            for label in labels for i in range(width)
        ]


class FourierFrame(unittest.TestCase):
    def check_frame(self, p, relation, order, labels, width, copies, bound, k, gaps):
        ring = Polynomials(p, len(labels) * width, relation)
        self.assertEqual(ring.power(ring.x, order), ring.one)
        for j in range(1, order):
            diff = ring.add((1, ring.one), (-1, ring.power(ring.x, j)))
            # In these two fields, check the inverse by multiplication.
            inv = ring.power(diff, p**len(relation) - 2)
            self.assertEqual(ring.mul(diff, inv), ring.one)
        rows = list(fourier_rows(ring, labels, order, width, copies, bound, k))
        self.assertEqual(len(rows), order * width)
        for e in gaps:
            route = [
                width * labels.index((-p**e * label) % order) + c
                for label in labels for c in range(width)
            ]
            for u, v in product(range(ring.n), repeat=2):
                self.assertEqual(ring.gram(rows, e, u, v), ring.one if v == route[u] else {})
            self.assertEqual(ring.forms(rows, e, 0), ring.routed(route, e, 0))

    def test_ninth_roots(self):
        # Phi_9(X) = X^6 + X^3 + 1. The three labels cycle at gap 1.
        self.check_frame(2, (1, 0, 0, 1, 0, 0), 9, [1, 7, 4], 2, 1, 3, 3, [1, 3, 5])

    def test_seventh_roots(self):
        # Phi_7(X) = 1 + X + ... + X^6. Scale 1/14 and weight 28.
        self.check_frame(5, (4,) * 6, 7, [1, 2, 4], 2, 7, 7, 2, [1, 3])

    def test_exact_order_is_insufficient(self):
        # X in F_5[X]/(X^2-1) has order two but 1-X is a zero divisor.
        ring = Polynomials(5, 2, (1, 0))
        self.assertNotEqual(ring.x, ring.one)
        self.assertEqual(ring.power(ring.x, 2), ring.one)
        plus = ring.add((1, ring.one), (1, ring.x))
        minus = ring.add((1, ring.one), (-1, ring.x))
        self.assertTrue(plus)
        self.assertEqual(ring.mul(plus, minus), {})
        rows = list(fourier_rows(ring, [0, 1], 2, 1, 2, 2, 1))
        self.assertEqual(ring.gram(rows, 0, 0, 0), ring.one)
        self.assertNotEqual(ring.gram(rows, 0, 0, 1), {})


if __name__ == "__main__":
    unittest.main()
