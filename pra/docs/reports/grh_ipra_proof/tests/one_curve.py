#!/usr/bin/env python3
"""Compare the one-curve formulas with direct finite coefficient recursion.

The test uses scalar residues. The formal proofs cover general packed
monic residues. The tests start after the reduction by the parameter.
"""

import unittest


def multiply(a, b, p):
    """Convolution through the last stored degree."""
    c = [0] * len(a)
    for i, x in enumerate(a):
        if x:
            for j in range(len(c) - i):
                c[i + j] = (c[i + j] + x * b[j]) % p
    return c


def solve(p, d, ramified, weight):
    """Solve Y=z+Y^q one coefficient at a time, then solve for E."""
    q = p if ramified else p * p
    y = [0] * (d + 1)
    for i in range(1, d + 1):
        y[i] = int(i == 1) + (y[i // q] if i % q == 0 else 0)
    # Compute the ordinary power without using the gap decomposition.
    e = y
    for _ in range(1 if ramified else p):
        e = multiply(y, e, p)
    if ramified and d >= 2:
        e[2] = e[2] * pow(2, -1, p) % p
    return [weight * x % p for x in e]


def gaps(p, d, ramified, weight):
    """Group terms by the smaller index j and the difference of indices."""
    out = [0] * (d + 1)
    lower = 1
    while 2 * lower <= d:
        if ramified:
            out[2 * lower] = weight * (pow(2, -1, p) if lower == 1 else 1) % p
        higher = p * lower
        while higher + lower <= d:
            i = higher + lower
            out[i] = (out[i] + (2 if ramified else 1) * weight) % p
            higher *= p if ramified else p * p
        lower *= p
    return out


class OneCurve(unittest.TestCase):
    def test_inert(self):
        for p in (2, 3, 5, 7):
            for d in (0, 1, p, p + 1, p * (p + 1), 256):
                with self.subTest(p=p, degree=d):
                    self.assertEqual(solve(p, d, False, p - 1), gaps(p, d, False, p - 1))

    def test_ramified(self):
        for p in (3, 5, 7):
            for d in (0, 1, 2, p, p + 1, 2 * p, 256):
                with self.subTest(p=p, degree=d):
                    self.assertEqual(solve(p, d, True, p - 1), gaps(p, d, True, p - 1))

    def test_initial_and_later_diagonals(self):
        e = solve(5, 10, True, 1)
        self.assertEqual([(i, x) for i, x in enumerate(e) if x], [(2, 3), (6, 2), (10, 1)])

    def test_signed_units(self):
        # Inert exponent in degree n has divisor 1 - p^(n-2).
        # Ramified exponent in degree 2m has divisor 1 + (-p)^(m-1).
        for p in (3, 5, 7):
            for h in range(1, 6):
                modulus = p**h
                for m in range(2, 9):
                    for r in (p ** (m - 1), -((-p) ** (m - 1))):
                        x = sum(r**j for j in range(h)) % modulus
                        self.assertEqual(x, pow(1 - r, -1, modulus))
                        self.assertEqual(x % p, 1)


if __name__ == "__main__":
    unittest.main()
