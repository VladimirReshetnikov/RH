#!/usr/bin/env python3
"""Compare the filtered curve program with two rows of the endomorphism.

The examples use the inert exponents and scalar parameters. They test
the local computation only, without asserting a CM realization.
"""

from fractions import Fraction
from math import factorial
import unittest

if __package__:
    from .curve_derivatives import divided, ordinary, product, residue
else:
    from curve_derivatives import divided, ordinary, product, residue


def series_power(f, k, q):
    d = len(f) - 1
    g = [1] + [0]*d
    for _ in range(k):
        g = [x % q for x in product(g, f, d)]
    return g


def cleared_parameter(p, a, d):
    q, width = p**(2*d), p*p-1
    table = divided(a, 0, d, q)[1]
    return [c * residue(Fraction(p**j, factorial(j)), q) % q if (j-1) % width == 0 else 0
            for j, c in enumerate(table)]


class CurveParameter(unittest.TestCase):
    def test_filtered_endomorphism(self):
        p, m = 3, 9
        d = 2*m-1
        q = p**(2*d)
        for a in (0, 3):
            with self.subTest(a=a):
                # Eliminate the second coordinate over Q, independently of
                # the divided-power program. T(pz) = g(T(z)) forces b and w.
                y = ordinary(a, Fraction(0), d)[1]
                b = (p**m-p)*y[m]
                w = (p**d-p)*y[d] - m*b*y[m]
                if a == 0:
                    self.assertEqual(y[m], Fraction(2, 15))
                    self.assertEqual(b, 2624)
                b, w = residue(b, q), residue(w, q)
                self.assertNotEqual(b % p, 0)
                t = cleared_parameter(p, a, d)
                self.assertEqual(t[0:2], [0, p])
                self.assertEqual(t, [residue(p**j*c, q) if (j-1) % (m-1) == 0 else 0
                                     for j, c in enumerate(y)])
                high, last = series_power(t, m, q), series_power(t, d, q)
                self.assertEqual([(p**j * z) % q for j, z in enumerate(t)],
                                 [(p*z + b*u + w*v) % q for z, u, v in zip(t, high, last)])

                # X^(m-1) = -p/b. Only exponents 1 mod (m-1) survive.
                root = -p * pow(b, -1, q) % q
                self.assertEqual((root*b+p) % q, 0)
                scaled = [0] + [c * pow(root, (j-1)//(m-1), q) % q
                                for j, c in enumerate(t) if j]
                result = [z//p**j for j, z in enumerate(scaled)]
                self.assertEqual([c*p**j for j, c in enumerate(result)], scaled)
                power = series_power(result, m, p)
                self.assertEqual([c % p for c in result],
                                 [(v + (j == 1)) % p for j, v in enumerate(power)])

    def test_arbitrary_curve_can_fail_at_first_nonlinear_term(self):
        for p, a in ((3, 1), (5, 0)):
            m = p*p
            t = cleared_parameter(p, a, m)
            # At degree m an integral coefficient b would have to solve
            # p^m b = (p^m-p) t_m modulo p^(2m).
            self.assertNotEqual((p**m-p)*t[m] % p**m, 0)


if __name__ == "__main__":
    unittest.main()
