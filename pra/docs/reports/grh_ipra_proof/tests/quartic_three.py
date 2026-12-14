#!/usr/bin/env python3
"""Check the two shifted squares, the computed fifth root and the four-site read."""

from collections import Counter
from itertools import product
from math import comb
import unittest

from four_site import D, DEGREE, LABELS, P, Q, SITES, WORDS, contract, rank, residue


class Quartic:
    """Power basis in Z with X = (Z² + 1)² + 1 and 2 X⁸ = −3."""

    def __init__(self, k):
        self.q = q = P**k
        self.n = n = 4 * D
        self.zero = (0,) * n
        self.one = (1,) + self.zero[1:]
        self.z = (0, 1) + self.zero[2:]
        self.half = pow(2, -1, q)
        # Expand ((Z²+1)²+1)^D and solve for the leading power of Z.
        rel = [0] * n
        rel[0] = -P * self.half
        for i in range(D + 1):
            for j in range(2 * i + 1):
                if 2 * j < n:
                    rel[2 * j] -= comb(D, i) * comb(2 * i, j)
        self.rel = [(i, x % q) for i, x in enumerate(rel) if x % q]
        self.y = self.add(self.mul(self.z, self.z), self.one)
        self.x = self.add(self.mul(self.y, self.y), self.one)
        self.steps = D * k

    def add(self, *args):
        return tuple(sum(row) % self.q for row in zip(*args))

    def scale(self, c, a):
        return tuple(c * x % self.q for x in a)

    def mul(self, a, b):
        n = self.n
        c = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    c[i + j] += x * y
        for i in reversed(range(n - 1)):
            t = c[n + i] % self.q
            if t:
                for j, r in self.rel:
                    c[i + j] += t * r
        return tuple(x % self.q for x in c[:n])

    def power(self, a, exponent):
        result = self.one
        for _ in range(exponent):
            result = self.mul(result, a)
        return result

    def inverse_shift(self, x):
        s = self.zero
        for _ in range(self.steps):
            s = self.add(self.one, self.mul(x, s))
        return self.scale(-1, s)

    def adjustment(self, y, inverse, gap):
        b = self.scale(-8 * pow(32, -1, self.q), self.mul(inverse, gap))
        u = self.zero
        for _ in range(self.steps):
            u = self.add(b, self.mul(self.x, self.mul(u, u)))
        return self.scale(-4 * self.half, self.mul(y, u))

    def fifth(self):
        x, y, z = self.x, self.y, self.z
        x7 = self.power(x, 7)
        gap = self.scale(-1, self.add(self.one, self.scale(4, x7)))
        h = self.adjustment(y, self.inverse_shift(x), gap)
        a = self.scale(self.half, self.add(y, self.mul(x, h), self.scale(-1, self.one)))
        v = self.mul(self.add(y, self.one), self.inverse_shift(self.scale(self.half, x)))
        gap = self.add(self.mul(x7, self.add(self.one, y)), self.scale(-self.half, h))
        b = self.add(z, self.mul(x, self.adjustment(z, self.scale(self.half, v), gap)))
        return self.scale(self.half, self.add(a, b))


class QuarticThree(unittest.TestCase):
    def test_root_and_basis(self):
        for k in (1, 2, 8):
            with self.subTest(k=k):
                r = Quartic(k)
                w = r.fifth()
                self.assertEqual(r.scale(2, r.power(r.x, D)), r.scale(-P, r.one))
                self.assertEqual(r.power(r.x, r.steps), r.zero)
                powers = [r.power(w, i) for i in range(SITES)]
                self.assertEqual(r.mul(powers[-1], w), r.one)
                self.assertEqual(r.add(*powers), r.zero)
                for i in range(1, SITES):
                    gap = r.add(r.one, r.scale(-1, powers[i]))
                    poly = r.add(*(r.scale(4-j, powers[i*j % SITES]) for j in range(4)))
                    inv = r.scale(pow(SITES, -1, r.q), poly)
                    self.assertEqual(r.mul(gap, inv), r.one)
                basis = [r.mul(r.power(r.x, i), a) for i in range(D) for a in powers[:4]]
                self.assertEqual(rank(basis), r.n)

    def test_cyclic_taylor_sum(self):
        """Compare cyclic convolution with direct evaluation at each Fourier point."""
        for k in (1, 2, 8):
            r = Quartic(k)
            z = r.fifth()
            # Include a constant and coefficients outside the scalar subring.
            coeffs = [r.add(r.power(r.x, j % D), r.scale(2*j + 1, r.one))
                      for j in range(9)]
            for copies in (0, 1, 3):
                with self.subTest(k=k, copies=copies):
                    forms = [[0] + [(3*c + u*u + 1) * pow(SITES, -1, r.q) % r.q
                                    for u in LABELS] for c in range(copies)]
                    # Multiply by each form modulo X^5 - 1 and take coordinate zero.
                    base = r.zero
                    for form in forms:
                        power = [1] + [0] * (SITES - 1)
                        for a in coeffs:
                            base = r.add(base, r.scale(SITES * power[0], a))
                            power = [sum(power[i] * form[(j-i) % SITES]
                                         for i in range(SITES)) % r.q for j in range(SITES)]
                    # Vary the primitive root, sum in row order and use Horner's rule.
                    for step in LABELS:
                        points = [r.power(z, step*h % SITES) for h in range(SITES)]
                        direct = r.zero
                        for h in range(SITES):
                            for form in forms:
                                arg = r.add(*(r.scale(form[u], points[u*h % SITES]) for u in LABELS))
                                value = r.zero
                                for a in reversed(coeffs):
                                    value = r.add(a, r.mul(value, arg))
                                direct = r.add(direct, r.scale(SITES, value))
                        self.assertEqual(direct, r.scale(SITES, base))

    def test_separation_needed(self):
        # Repeating the root 1 gives fifth power 1 and nonzero trace on X.
        r = Quartic(2)
        self.assertEqual(r.power(r.one, SITES), r.one)
        self.assertNotEqual(r.add(*([r.one] * SITES)), r.zero)

    def test_four_site(self):
        r = Quartic(2 * DEGREE)
        self.assertEqual(r.q, Q)
        w = r.fifth()
        factors = [[r.scale(pow(SITES, -1, Q), r.power(w, j * u))
                    for u in LABELS] for j in range(SITES)]

        def summed(n):
            sums = {}
            for row in factors:
                for labels in product(LABELS, repeat=n):
                    term = r.one
                    for u in labels:
                        term = r.mul(term, row[u - 1])
                    key = tuple(sorted(labels))
                    sums[key] = r.add(sums.get(key, r.zero), r.scale(SITES, term))
            for key, ref in contract(n).items():
                self.assertEqual(sums[key], r.scale(residue(ref[0]), r.one))
            return sums

        f2, f4 = summed(2), summed(4)
        prefactor = {}
        for a, b in product(f2, repeat=2):
            key = tuple(sorted(a + b))
            term = r.scale(pow(14, -1, Q), r.mul(f2[a], f2[b]))
            prefactor[key] = r.add(prefactor.get(key, r.zero), term)
        routes = Counter(tuple(sorted((u, u, u, -P*u % SITES))) for u in LABELS)
        # The sign and the factor 2 here compensate X^8 = −3/2.
        read = r.scale((-2)**DEGREE, r.power(r.x, (D - 1) * DEGREE))
        self.assertEqual(set(f4), set(WORDS))
        for key in WORDS:
            value = r.add(r.scale(P**4, prefactor[key]), r.scale(-P**3 * pow(4, -1, Q), f4[key]))
            packed = r.mul(r.power(r.x, DEGREE), value)
            self.assertEqual(r.mul(read, packed), r.scale(4374 * routes[key], r.one))


if __name__ == "__main__":
    unittest.main()
