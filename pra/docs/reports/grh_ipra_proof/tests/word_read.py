#!/usr/bin/env python3
"""Finite occurrence regression for the two-variable example of the word read.

Two variables, p=3, X^8=3, U=V=1, E=0, scalar W and Lambda. Each list
entry (e, routes, weights) labels a sum of z_s^(3^e) z_t over routes (s,t).
weights[j] multiplies its (3^j)-th power. Missing weights are zero.
We check decoded polynomial identities only. Formal labels need not be
realizable networks, and the scalar comparison is a separate obligation.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, prod
import unittest


def ordered(d, edges, prefactor, shift):
    """Expand ordered choices as exact rationals before taking residues."""
    choices = []
    for e, routes, weights in edges:
        for j, weight in enumerate(weights):
            if (3**e + 1) * 3**j > d:
                continue
            for terms in product(routes, repeat=3**j):
                powers = [0, 0]
                for s, t in terms:
                    powers[s] += 3**e
                    powers[t] += 1
                choices.append((*powers, weight))
    sums = Counter()
    for i in range(d // 2 + 1):
        n, k = divmod(shift + 4 * i, 8)
        ratio = Fraction(3**(d + n), 3**i * factorial(i))
        for seq in product(choices, repeat=i):
            for (u, v), w in prefactor.items():
                a = u + sum(t[0] for t in seq)
                b = v + sum(t[1] for t in seq)
                if a + b <= d:
                    sums[a, b, k] += w * prod(t[2] for t in seq) * ratio
    q = 3**(2 * d)
    return {key: c.numerator * pow(c.denominator, -1, q) % q
            for key, c in sums.items() if c.numerator % q}


def multiply(d, left, right):
    """Cauchy product on (packed position, X coordinate) with X^8=3."""
    out = Counter()
    for (i, k), a in left.items():
        for (j, l), b in right.items():
            if i + j < (d + 1)**3:
                n, r = divmod(k + l, 8)
                out[i + j, r] += a * b * 3**n
    q = 3**(2 * d)
    return {key: c % q for key, c in out.items() if c % q}


def packed(d, edges, prefactor):
    """Build W M_d(A) by truncated convolution on the graded tape."""
    base = d + 1
    block = base**2
    exponent = Counter()
    for e, routes, weights in edges:
        gamma = Counter((block * (3**e + 1) + 3**e * base**s + base**t, 0)
                        for s, t in routes)
        for j, weight in enumerate(weights):
            term = {(0, 0): weight}
            for _ in range(3**j):
                term = multiply(d, term, gamma)
            exponent.update(term)
    series = Counter()
    power = {(0, 0): 1}
    for i in range(d // 2 + 1):
        num, den = 3**(d - i), factorial(i)
        while den % 3 == 0:
            num //= 3
            den //= 3
        weight = num * pow(den, -1, 3**(2 * d))
        series.update(multiply(d, power, {(0, 4 * i): weight}))
        power = multiply(d, power, exponent)
    table = {(block * (u + v) + u + base * v, 0): w for (u, v), w in prefactor.items()}
    return multiply(d, table, series)


ONE = {(0, 0): 1}
EDGE = (0, [(0, 1)], [1])


class WordRead(unittest.TestCase):
    def check(self, d, edges, prefactor=ONE):
        # Compare every position, including off-degree terms. normalizedRead
        # selects only degree d after the common X^(7d) multiplication.
        raw = packed(d, edges, prefactor)
        for shift in (0, 7 * d, 7 * d + 7):
            data = multiply(d, raw, {(0, shift): 1})
            decoded = {}
            for (pos, k), c in data.items():
                degree, word = divmod(pos, (d + 1)**2)
                b, a = divmod(word, d + 1)
                self.assertLessEqual(degree, d)
                self.assertEqual(a + b, degree)
                decoded[a, b, k] = c
            self.assertEqual(decoded, ordered(d, edges, prefactor, shift))
        return raw

    def test_worked_example(self):
        # Two labels give four ordered pairs. One two-site swap also has
        # two occurrences of the monomial, this time within a single label.
        raw = self.check(4, [EDGE, EDGE])
        self.assertEqual(raw, self.check(4, [(0, [(0, 1), (1, 0)], [1])]))
        self.assertEqual(divmod(112, 25), (4, 12))
        at_word = {key: c for key, c in raw.items() if key[0] == 112}
        self.assertEqual(at_word, {(112, 0): 54})
        normalized = multiply(4, at_word, {(0, 28): 1})
        self.assertEqual(normalized, {(112, 4): 1458})  # scalar coordinate zero
        twisted = multiply(4, normalized, {(0, 7): 1})
        self.assertEqual(twisted, {(112, 3): 4374})
        self.assertEqual(divmod(twisted[112, 3], 3**4), (54, 0))

    def test_empty_and_zero(self):
        self.assertEqual(self.check(3, [EDGE], {}), {})
        for edges in ([], [(0, [], [1])], [(0, [(0, 1)], [0, 0])]):
            self.assertEqual(self.check(3, edges), {(0, 0): 27})

    def test_boundary_loop_and_overflow(self):
        self.assertEqual(self.check(1, [EDGE]), {(0, 0): 3})
        self.assertEqual(self.check(2, [EDGE]), {(0, 0): 9, (22, 4): 3})
        loop = (0, [(0, 0)], [1])
        # At d=3, z_0^4 would collide with z_1 on a plain radix tape.
        self.assertEqual(self.check(3, [loop], {(1, 0): 1, (2, 0): 2}),
                         {(17, 0): 27, (34, 0): 54, (51, 4): 9})
        self.check(3, [EDGE, loop, (1, [(1, 0)], [1])], {(0, 1): 2, (0, 0): 1})

    def test_mixed_terms_and_truncation(self):
        linear = {(17, 0): 1, (20, 0): 1}
        square = multiply(3, linear, linear)
        self.assertEqual(square, {(34, 0): 1, (37, 0): 2, (40, 0): 1})
        self.assertEqual(multiply(3, square, square), {})

    def test_zero_divisor(self):
        edge = (0, [(0, 1)], [81])  # 81^2 = 0 mod 3^8
        self.assertEqual(self.check(4, [edge]), {(0, 0): 81, (56, 4): 2187})

    def test_powered_occurrences(self):
        # The cubic power and 3! both enter for the first time at d=6.
        self.check(6, [(0, [(0, 0), (1, 1)], [1, 2]), (1, [(1, 0)], [3])])


if __name__ == "__main__":
    unittest.main()
