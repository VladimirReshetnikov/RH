#!/usr/bin/env python3
"""Check the inert derivative test on scalar examples."""

from fractions import Fraction
from math import factorial
import unittest

if __package__:
    from .divided_theta import divided, residue
    from .scalar_action import multiple
else:
    from divided_theta import divided, residue
    from scalar_action import multiple


class InertDerivative(unittest.TestCase):
    def test_factorial_cofactor(self):
        for p in (2, 3, 5, 7, 11, 13, 17, 19):
            unit, r = divmod(factorial(p*p), p**(p+1))
            self.assertEqual(r, 0)
            self.assertEqual(unit % p, 1)

    def test_cleared_and_raw_conditions(self):
        # Compare the two tests for every residue, including a = 1 where
        # the congruence may fail for all proposed residues.
        for p in (2, 3, 5, 7):
            m = p*p
            for d in (m, m+2):
                k = 2*d
                q = p**k
                w = residue(Fraction(p**m, factorial(m)), q)
                for a in (0, 1, p):
                    A = divided(a, 0, d, q)[1][m]
                    self.assertEqual(A % p**(p+1), divided(a, 0, m, p**(p+1))[1][m])
                    T = w*A % q
                    for b in range(p):
                        raw = (A + p**p*b) % p**(p+1)
                        cleared = (p**(k-m)*T + p**(k-1)*b) % q
                        self.assertEqual(raw == 0, cleared == 0)

    def test_lemniscatic_case(self):
        for p in (3, 7, 11):
            m, modulus = p*p, p**(p+1)
            for a in (0, p):
                self.assertEqual(divided(a, 0, m, modulus)[1][m], p**p)
                if p <= 7:
                    # Compare with the original polynomial criterion.
                    f = multiple(a, m, p, p)[1]
                    self.assertEqual(f, [0]*m + [p-1])
        for p in (5, 13):
            A = divided(0, 0, p*p, p**(p+1))[1][-1]
            self.assertNotEqual(A % p**p, 0)


if __name__ == "__main__":
    unittest.main()
