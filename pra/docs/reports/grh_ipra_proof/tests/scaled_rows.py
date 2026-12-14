#!/usr/bin/env python3
"""Check both slope congruences after losing p(j−1) in a derivative."""

from math import gcd
import unittest


def solve(c, b, q):
    g = gcd(c, q)
    if b % g:
        raise ValueError("insoluble")
    return (b//g)*pow(c//g, -1, q//g) % (q//g)


class ScaledRows(unittest.TestCase):
    def test_product_bound(self):
        for p in (3, 5, 7, 11, 13, 17):
            for d in (2, 3, 4, 6, 12, 33, 80):
                q = p**(2*d)
                for j in range(2, d+1):
                    c = j*p**(j-1)
                    t = p*(j-1)
                    self.assertLess(t*c*p, q)
                    self.assertEqual(q % (gcd(t, q)*gcd(c*p, q)), 0)
                    for multiplier in (c, c*p):
                        x = 2*j+3
                        # Pick the smallest invisible perturbation.
                        b = (multiplier*x + q//gcd(t, q)) % q
                        self.assertNotEqual(b, multiplier*x % q)
                        self.assertEqual(t*(b-multiplier*x) % q, 0)
                        self.assertEqual(solve(multiplier, b, q) % p, x % p)
                        with self.assertRaises(ValueError):
                            solve(multiplier, b+1, q)

    def test_last_digit(self):
        # Equality in the size bound can conceal a change modulo p.
        for p in (3, 5, 7):
            q = p**8
            c, t = p**5, p**3
            self.assertEqual(c*t % q, 0)
            self.assertNotEqual(solve(c, c, q) % p, solve(c, 0, q) % p)


if __name__ == "__main__":
    unittest.main()
