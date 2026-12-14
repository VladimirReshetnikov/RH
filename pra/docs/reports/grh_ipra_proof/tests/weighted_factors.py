#!/usr/bin/env python3
"""Check repeated cleared factors against one rational exponential."""

from collections import Counter
from fractions import Fraction
import unittest

if __package__:
    from .homogeneous_clearing import exact_exp
    from .one_curve import multiply
    from .parameter_quotient import multiply as ring_product
else:
    from homogeneous_clearing import exact_exp
    from one_curve import multiply
    from parameter_quotient import multiply as ring_product


def product(a, b, d):
    """Ordinary bivariate product through total degree d over Q."""
    out = Counter()
    for (i, j), u in a.items():
        for (r, s), v in b.items():
            if i + j + r + s <= d:
                out[i + r, j + s] += u * v
    return out


class WeightedFactors(unittest.TestCase):
    def check(self, p, d, copies, weights):
        q, x = p**(2 * d), p + 1
        block = (d + 1)**2

        def clear(a):
            tape = [0] * (block * (d + 1))
            for (i, j), z in a.items():
                v = p**(i + j) * z
                self.assertNotEqual(v.denominator % p, 0)
                idx = block * (i + j) + i + (d + 1) * j
                tape[idx] = v.numerator * pow(v.denominator, -1, q) % q
            return tape

        # The residual integral series occurs just once, even for an empty family.
        prefactor = {(0, 0): 1, (1, 0): -1, (1, 1): 2}
        total = Counter()
        tape = residual = clear(prefactor)
        plain = clear({(0, 0): 1})
        for i in range(copies):
            for h, m in enumerate(weights):
                u, v = h + 1, i + 1
                arg = {(2, 0): u * u, (1, 1): -2 * u * v, (0, 2): v * v, (0, 3): -u}
                w = {(0, 0): 1, (1, 0): -v, (0, 1): u, (1, 1): -1}
                factor = multiply(clear(w), clear(exact_exp(p, d, x, arg)), q)
                plain = multiply(plain, factor, q)
                for _ in range(m):
                    tape = multiply(tape, factor, q)
                # Compute w^m independently by squaring over Q.
                e = m
                while e:
                    if e % 2:
                        prefactor = product(prefactor, w, d)
                    e //= 2
                    if e:
                        w = product(w, w, d)
                total.update({key: m * z for key, z in arg.items()})

        if weights and len(set(weights)) == 1:
            power = clear({(0, 0): 1})
            for _ in range(weights[0]):
                power = multiply(power, plain, q)
            self.assertEqual(multiply(residual, power, q), tape)

        full = product(prefactor, exact_exp(p, d, x, total), d)
        self.assertEqual(tape, clear(full))

    def test_common_multiplicity(self):
        # H c = B² with B = H, and both B and k are units at p.
        for p, h, k in ((2, 3, 3), (3, 2, 2)):
            c = h
            self.check(p, 6, 2, [c * k**2] * h)

    def test_degree_normalization(self):
        for p, width, unit in ((2, 3, 3), (3, 8, 1), (7, 12, -1)):
            for d in range(1, 2 * width + 2):
                q = p**(2 * d)
                t, r = divmod(d, width)
                # The coefficient needs every one of the d+t clearing powers.
                coeff = Fraction(-11, 5 * p**(d + t))

                def residue(z):
                    return z.numerator * pow(z.denominator, -1, q) % q

                value = [0] * width
                value[r] = residue(p**(d + t) * coeff) * pow(unit, t, q)
                generator = (0, 1) + (0,) * (width - 2)
                for _ in range((width - 1) * d):
                    value = ring_product(value, generator, q, width, p * unit)
                scaled = tuple(z * pow(unit, -d, q) % q for z in value)
                expected = (residue(q * coeff),) + (0,) * (width - 1)
                self.assertEqual(scaled, expected)

    def test_unequal_and_empty(self):
        for copies, weights in ((2, [0, 1, 3]), (2, [0]), (0, [2]), (2, [])):
            self.check(3, 6, copies, weights)


if __name__ == "__main__":
    unittest.main()
