#!/usr/bin/env python3
"""Check rational coefficient scaling and local recovery with exact arithmetic."""

from fractions import Fraction
from math import factorial
import unittest


def residue(x, q):
    return x.numerator * pow(x.denominator, -1, q) % q


def recover(p, k, d, factor, r):
    """Recover p^d times a coefficient from the residue after clearing."""
    v = 0
    while factor % p == 0:
        factor //= p
        v += 1
    q = p**k
    return r * p**(d-v) * pow(factor, -1, q) % q


def coefficient(a, h, p, d):
    return sum(Fraction(a[d-2*j] * h**j, factorial(d-2*j) * p**j * factorial(j))
               for j in range(d//2 + 1))


def weighted(a, h, p, k, d):
    q = p**k
    w = [residue(Fraction(p**i, factorial(i)), q) for i in range(d+1)]
    return sum(w[d-2*j] * a[d-2*j] * w[j] * h**j for j in range(d//2+1)) % q


class TaylorTest(unittest.TestCase):
    def test_recovery(self):
        for p in (3, 5, 7):
            for d in range(25):
                factor = p**(d//2) * factorial(d)
                for k in (1, 2, 5, max(1, 2*d)):
                    q = p**k
                    for u in (-13, 0, 1, 14):
                        x = Fraction(u, factor * (p+1))
                        r = residue(factor*x, q)
                        self.assertEqual(recover(p, k, d, factor, r+q), residue(p**d*x, q))

    def test_quadratic_correction(self):
        # The independent recurrence follows from f' = (b + 2h Z/p) f.
        for p in (2, 3, 5, 7):
            for b, h in ((-3, 0), (0, 1), (1, -5), (-2, 3)):
                a = [b**i for i in range(25)]
                prev, cur = Fraction(0), Fraction(1)
                for d in range(len(a)):
                    x = coefficient(a, h, p, d)
                    self.assertEqual(cur, x)
                    self.assertEqual((x * factorial(d) * p**(d//2)).denominator, 1)
                    for k in (1, 3, max(1, 2*d)):
                        self.assertEqual(weighted(a, h, p, k, d), residue(p**d*x, p**k))
                    prev, cur = cur, (b*cur + Fraction(2*h, p)*prev)/(d+1)

    def test_extra_denominator(self):
        # A bare factorial is insufficient when the quadratic parameter has a pole.
        x = coefficient([1, 0, 0], 1, 3, 2)
        self.assertEqual((factorial(2)*x).denominator, 3)
        self.assertEqual(3*factorial(2)*x, 2)


if __name__ == "__main__":
    unittest.main()
