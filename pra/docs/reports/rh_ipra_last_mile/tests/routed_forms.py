#!/usr/bin/env python3
"""Independent polynomial checks for the resolution of routed pairings."""

from itertools import product
import unittest


class Polynomials:
    """Keys are exponents of X and then of the variables z_0, ..., z_(n-1)."""

    def __init__(self, p, n, relation):
        self.p = p
        self.n = n
        # X^width = sum_i relation[i] X^i.
        self.relation = relation
        self.one = {(0,) * (n + 1): 1}
        self.x = {(1,) + (0,) * n: 1}
        self.z = [{(0,) + tuple(int(i == j) for i in range(n)): 1} for j in range(n)]

    def add(self, *terms):
        ans = {}
        for w, poly in terms:
            for key, c in poly.items():
                ans[key] = (ans.get(key, 0) + w * c) % self.p
        return {key: c for key, c in ans.items() if c}

    def mul(self, a, b):
        width = len(self.relation)
        ans = {}
        for i, u in a.items():
            for j, v in b.items():
                key = tuple(x + y for x, y in zip(i, j))
                ans[key] = ans.get(key, 0) + u * v
        for k in range(2 * width - 2, width - 1, -1):
            for key in [t for t in ans if t[0] == k]:
                c = ans.pop(key)
                for i, w in enumerate(self.relation):
                    if w:
                        t = (k - width + i,) + key[1:]
                        ans[t] = ans.get(t, 0) + w * c
        return self.add((1, ans))

    def power(self, a, n):
        # Direct convolution throughout, including at multiples of p.
        ans = self.one
        while n:
            for _ in range(n % self.p):
                ans = self.mul(ans, a)
            n //= self.p
            if n:
                base = a
                for _ in range(1, self.p):
                    a = self.mul(a, base)
        return ans

    def gram(self, rows, e, u, v):
        return self.add(*[(w, self.mul(self.power(row[u], self.p**e), row[v]))
                          for w, row in rows])

    def forms(self, rows, e, j):
        terms = []
        for w, row in rows:
            form = self.add(*[(1, self.mul(c, z)) for c, z in zip(row, self.z)])
            terms.append((w, self.power(form, (self.p**e + 1) * self.p**j)))
        return self.add(*terms)

    def routed(self, route, e, j):
        pair = self.add(*[(1, self.mul(self.power(z, self.p**e), self.z[v]))
                          for z, v in zip(self.z, route)])
        return self.power(pair, self.p**j)


class Resolution(unittest.TestCase):
    def check_route(self, ring, rows, route, e):
        for u, v in product(range(ring.n), repeat=2):
            expected = ring.one if route[u] == v else {}
            self.assertEqual(ring.gram(rows, e, u, v), expected)
        for j in range(3):
            self.assertEqual(ring.forms(rows, e, j), ring.routed(route, e, j))

    def test_three_cycle(self):
        # X^3 = X + 1. Cubing advances the column by one modulo three.
        ring = Polynomials(3, 3, (1, 1, 0))

        def element(i):
            y = ring.add((1, ring.x), (i, ring.one))
            return ring.add((1, ring.mul(y, y)), (-1, ring.one))

        rows = [(1, [element(h + u) for u in range(3)]) for h in range(3)]
        for e in range(4):
            route = [(u + e) % 3 for u in range(3)]
            self.check_route(ring, rows, route, e)

    def test_transposition(self):
        # Polarize around D = X z_0 + X^2 z_1, retaining duplicate rows.
        for p, width in [(2, 3), (3, 8), (5, 24), (7, 6)]:
            ring = Polynomials(p, 2, (0,) * width)
            x, y = ring.x, ring.mul(ring.x, ring.x)
            a = ring.add((1, x), (1, ring.one))
            b = ring.add((1, y), (1, ring.one))
            rows = [(1, [a, b]), (1, [a, y]), (p - 2, [a, y]),
                    (p - 1, [x, b]), (1, [x, y])]
            for e in range(3):
                self.check_route(ring, rows, [1, 0], e)

    def test_later_power_loses_information(self):
        ring = Polynomials(3, 2, (0,) * 8)
        rows = [(1, [ring.one, {}]), (1, [{}, ring.one]),
                (1, [ring.power(ring.x, 3), {}])]
        self.assertNotEqual(ring.gram(rows, 0, 0, 0), ring.one)
        self.assertNotEqual(ring.forms(rows, 0, 0), ring.routed([0, 1], 0, 0))
        self.assertEqual(ring.forms(rows, 0, 1), ring.routed([0, 1], 0, 1))


if __name__ == "__main__":
    unittest.main()
