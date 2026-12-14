#!/usr/bin/env python3
"""Euler addition on raw derivatives and factorial-cleared ordinary series."""

from fractions import Fraction
from math import comb, factorial
import unittest

if __package__:
    from .divided_theta import divided, ordinary, residue
else:
    from divided_theta import divided, ordinary, residue


def errors(a, p1, p2, total, q, raw):
    """Return both remainders through the last stored coefficient."""
    x, y = p1
    z, w = p2
    X, Y = total
    one = [1] + [0] * (len(x) - 1)

    def add(*rows):
        return [sum(col) % q for col in zip(*rows)]

    def scale(n, row):
        return [(n * c) % q for c in row]

    def mul(u, v):
        return [sum((comb(n, i) if raw else 1) * u[i] * v[n-i]
                    for i in range(n+1)) % q for n in range(len(x))]

    t, u, v = mul(x, z), mul(y, w), add(mul(x, w), mul(y, z))
    L = add(one, scale(-1, t))
    P = add(mul(add(one, t), add(x, z)), scale(2, u), scale(a, v), scale(a*a, t))
    Q = add(mul(L, add(mul(add(one, t), add(y, w)), scale(-a, u))),
            mul(add(mul(add(scale(3, one), t), add(x, z)), scale(a*a, t)),
                add(v, scale(a, t))))
    square = mul(L, L)
    return (add(mul(square, X), scale(-1, P)),
            add(mul(mul(square, L), Y), scale(-1, Q)))


def rescale(point, z, q):
    return [[c * pow(z, i, q) % q for i, c in enumerate(row)] for row in point]


class EulerAddition(unittest.TestCase):
    def test_raw(self):
        for d in (0, 1, 18):
            zero = [0] * (d+1)
            for q in (2, 3, 8, 9, 35, 72, 5**19):
                for a in (0, -3, 4):
                    point = divided(a, 0, d, q)[:2]
                    for r, s in ((0, 0), (0, 1), (1, -1), (2, 2), (3, -4), (-5, 7)):
                        with self.subTest(d=d, q=q, a=a, r=r, s=s):
                            pts = [rescale(point, z, q) for z in (r, s, r+s)]
                            self.assertEqual(errors(a, *pts, q, True), (zero, zero))

    def test_ordinary_after_clearing(self):
        d = 16
        zero = [0] * (d+1)
        for p in (2, 3, 5, 7):
            q = p**(d+2)
            weights = [residue(Fraction(p**i, factorial(i)), q) for i in range(d+1)]
            for a in (-3, 4):
                point = [[w*c % q for w, c in zip(weights, row)]
                         for row in divided(a, 0, d, q)[:2]]
                exact = ordinary(a, 0, d)[:2]
                for r, s in ((1, 1), (p, -p), (-3, 5)):
                    with self.subTest(p=p, a=a, r=r, s=s):
                        pts = [rescale(point, z, q) for z in (r, s, r+s)]
                        expected = [[residue(c * (p*(r+s))**i, q) for i, c in enumerate(row)]
                                    for row in exact]
                        self.assertEqual(pts[2], expected)
                        self.assertEqual(errors(a, *pts, q, False), (zero, zero))

    def test_last_coefficient(self):
        # A wrong final row cannot hide behind a zero divisor of the modulus.
        d, q, a = 12, 8, -3
        point = divided(a, 0, d, q)[:2]
        total = rescale(point, 2, q)
        total[0][-1] += 4
        total[1][-1] += 2
        self.assertEqual(errors(a, point, point, total, q, True),
                         ([0] * d + [4], [0] * d + [2]))


if __name__ == "__main__":
    unittest.main()
