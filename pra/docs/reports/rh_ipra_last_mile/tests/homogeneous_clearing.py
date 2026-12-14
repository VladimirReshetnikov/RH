#!/usr/bin/env python3
"""Test homogeneous clearing against exact bivariate exponential coefficients."""

from collections import Counter
from fractions import Fraction
from math import factorial
import unittest

if __package__:
    from .one_curve import multiply
else:
    from one_curve import multiply


def exact_exp(p, d, x, a):
    """Solve the Euler derivative equation for exp(x^(p+1) A / p) over Q."""
    e = Counter({(0, 0): Fraction(1)})
    for j in range(1, d + 1):
        for b in range(j + 1):
            c = j - b
            e[b, c] = Fraction(x**(p + 1), p * j) * sum(
                (u + v) * w * e[b - u, c - v] for (u, v), w in a.items())
    return e


class HomogeneousClearing(unittest.TestCase):
    def check(self, p, d, x):
        a = {(2, 0): 1, (1, 1): -1, (0, 3): 2, (2, 2): 3}
        w = {(0, 0): 1, (1, 0): -3, (0, 1): 1, (2, 1): 5}
        q = p**(2 * d)
        block = (d + 1)**2
        size = block * (d + 1)

        def index(b, c):
            return (b + c) * block + b + (d + 1) * c

        def pack(poly):
            tape = [0] * size
            for (b, c), value in poly.items():
                if b + c <= d:
                    tape[index(b, c)] = value % q
            return tape

        def clear(tape):
            return [c * p**(i // block) % q for i, c in enumerate(tape)]

        # Use finite powers and remove all p-factors before modular inversion.
        fixed = [0] * size
        graded = [0] * size
        by_order = [0] * size
        shifted = pack({key: p**(sum(key) - 2) * z for key, z in a.items()})
        power = shifted_power = pack({(0, 0): 1})
        for m in range(d // 2 + 1):
            unit, cost = factorial(m), m
            while unit % p == 0:
                unit //= p
                cost += 1
            scale = pow(x, (p + 1) * m, q) * pow(unit, -1, q) % q
            for i, c in enumerate(power):
                if c:
                    j = i // block
                    self.assertLessEqual(cost, j)
                    fixed[i] = (fixed[i] + c * scale * p**(d - cost)) % q
                    graded[i] = (graded[i] + c * scale * p**(j - cost)) % q
            weight = scale * p**(2 * m - cost)
            by_order = [(u + weight * v) % q for u, v in zip(by_order, shifted_power)]
            shifted_power = multiply(shifted_power, shifted, q)
            power = multiply(power, pack(a), q)
        self.assertEqual(by_order, graded)

        def residue(value):
            self.assertNotEqual(value.denominator % p, 0)
            return value.numerator * pow(value.denominator, -1, q) % q

        e = exact_exp(p, d, x, a)
        if 2 * p <= d:
            # The pure z_0^(2p) term divides by p^p p!, with no other contributions.
            self.assertEqual(e[2 * p, 0].denominator % p**(p + 1), 0)
        original = multiply(pack(w), fixed, q)
        distributed = multiply(clear(pack(w)), graded, q)
        expected = [0] * size
        for b, c in e:
            j = b + c
            self.assertEqual(graded[index(b, c)], residue(p**j * e[b, c]))
            self.assertEqual(fixed[index(b, c)], residue(p**d * e[b, c]))
            coeff = sum(weight * e[b - u, c - v] for (u, v), weight in w.items())
            expected[index(b, c)] = residue(p**j * coeff)
        self.assertEqual(distributed, expected)
        self.assertEqual(original, [v * p**(d - i // block) % q for i, v in enumerate(expected)])
        self.assertEqual(original[d * block:], distributed[d * block:])

        # Check multiplication with independently computed rational coefficients.
        def cleared_exp(arg):
            return pack({key: residue(p**sum(key) * z)
                         for key, z in exact_exp(p, d, x, arg).items()})

        other = {(2, 0): -1, (0, 2): 2, (2, 1): -5}
        total = Counter(a)
        total.update(other)
        right = cleared_exp(other)
        both = cleared_exp(total)
        self.assertEqual(multiply(graded, right, q), both)
        v = pack({(0, 0): 3, (1, 0): 1, (1, 1): -2})
        product = multiply(distributed, multiply(clear(v), right, q), q)
        self.assertEqual(product, multiply(clear(multiply(pack(w), v, q)), both, q))

    def test_degrees(self):
        for p, x in ((2, 3), (3, 2)):
            for d in (1, 2, 3, 4, 5, 6, 7, 8):
                with self.subTest(p=p, degree=d):
                    self.check(p, d, x)

    def test_double_clearing_loses_the_top_coefficient(self):
        # At degree 2 use E = 1 + z²/p and W = 1 or 1 + z².
        for p in (2, 3):
            q = p**4
            fixed = [p**2, 0, p]
            w, v = [1, 0, 0], [1, 0, 1]
            self.assertNotEqual(multiply(w, fixed, q)[2], multiply(v, fixed, q)[2])
            self.assertEqual(multiply([p**2 * c for c in w], fixed, q),
                             multiply([p**2 * c for c in v], fixed, q))


if __name__ == "__main__":
    unittest.main()
