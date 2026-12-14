#!/usr/bin/env python3
"""Select a coordinate by iterating a single action in a quadratic algebra."""

from fractions import Fraction
import unittest

if __package__:
    from .curve_parameter import cleared_parameter
    from .divided_theta import ordinary, residue
    from .sparse_substitution import compose_exact, evaluate, inverse_exact, select
else:
    from curve_parameter import cleared_parameter
    from divided_theta import ordinary, residue
    from sparse_substitution import compose_exact, evaluate, inverse_exact, select


def mul(z, w, q):
    a, b = z
    c, d = w
    return (a*c-b*d) % q, (a*d+b*c) % q


def power(z, n, q):
    v = (1, 0)
    for _ in range(n):
        v = mul(v, z, q)
    return v


def add(z, w, q):
    return (z[0]+w[0]) % q, (z[1]+w[1]) % q


def compose(g, t, q):
    n = len(t)
    a = [(0, 0)]*n
    for c in reversed(g):
        row = [(0, 0)]*n
        for i, z in enumerate(a):
            for j, w in enumerate(t[:n-i]):
                row[i+j] = add(row[i+j], mul(z, w, q), q)
        row[0] = add(row[0], c, q)
        a = row
    return a


def scale(t, z, q):
    return [mul(c, power(z, i, q), q) for i, c in enumerate(t)]


def eighth_root(q):
    # 1+i has order 8 over F_9. Iterating the ninth power lifts the root.
    z = (1, 1)
    for _ in range(q.bit_length()):
        if power(z, 8, q) == (1, 0):
            return z
        z = power(z, 9, q)
    raise ArithmeticError("eighth root failed to lift")


def lifted_action(y, p, q):
    # Extra precision permits reduction after composing the ordinary
    # rational series. Compute in each component separately.
    high = q*p**len(y)
    z = eighth_root(high)
    inv = inverse_exact(y)
    weights = [power(z, i, high) for i in range(len(y))]
    rows = [compose_exact([c*w[j] for c, w in zip(y, weights)], inv) for j in (0, 1)]
    return [(residue(a, q), residue(b, q)) for a, b in zip(*rows)]


class OrbitCoordinate(unittest.TestCase):
    def test_inert_generator(self):
        p, d, m = 3, 17, 8
        q = p**(2*d)
        z = eighth_root(q)
        self.assertEqual(power(z, m, q), (1, 0))
        for i in range(1, m):
            self.assertNotEqual(power(z, i, p), (1, 0))
        for a in (0, 3):
            y = ordinary(Fraction(a), Fraction(0), d)[1]
            u = [(residue(c*p**i, q), 0) for i, c in enumerate(y)]
            g = lifted_action(y, p, q)
            self.assertEqual(compose(g, u, q), scale(u, z, q))
            x = [(0, 0), (1, 0)] + [(0, 0)]*(d-1)
            orbit, total = x, [(0, 0)]*(d+1)
            for i in range(m):
                self.assertEqual(compose(orbit, u, q), scale(u, power(z, i, q), q))
                weight = power(z, (m-i) % m, q)
                total = [add(c, mul(weight, v, q), q) for c, v in zip(total, orbit)]
                orbit = compose(g, orbit, q)
            avg = [mul((pow(m, -1, q), 0), c, q) for c in total]
            base = [c for c, _ in avg]
            self.assertEqual(base, [residue(v, q) for v in compose_exact(select(y, m), inverse_exact(y))])
            self.assertEqual(evaluate(base, [c for c, _ in u], q), cleared_parameter(p, a, d))

    def test_perturbed_scalar_action(self):
        p, d, m = 7, 13, 6
        q = p**(2*d)
        # The lift of 3 has exact order six. Compute the action before
        # discarding the extra digits used by rational composition.
        high = q*p**(d+1)
        z = pow(3, p**(3*d+1), high)
        self.assertEqual(pow(z, m, high), 1)
        self.assertTrue(all(pow(z, i, p) != 1 for i in range(1, m)))
        y = ordinary(Fraction(1), Fraction(0), d)[1]
        u = [residue(c*p**i, q) for i, c in enumerate(y)]
        target = select(u, m)
        g = [residue(c, q) for c in compose_exact(
            [c*pow(z, i, high) for i, c in enumerate(y)], inverse_exact(y))]
        g[1] = (g[1] + q//p) % q
        self.assertEqual(evaluate(g, u, q), [c*pow(z, i, q) % q for i, c in enumerate(u)])
        v = [0, 1] + [0]*(d-1)
        total = [0]*(d+1)
        for i in range(m):
            total = [(c + pow(z, -i, q)*w) % q for c, w in zip(total, v)]
            v = evaluate(g, v, q)
        h = [c*pow(m, -1, q) % q for c in total]
        self.assertNotEqual(h[1], 1)
        self.assertEqual(evaluate(h, u, q), target)
        h[1] = 1
        self.assertEqual(evaluate(h, u, q), target)

    def test_projection_is_only_linear_over_the_base(self):
        q = 81
        self.assertEqual(mul((0, 1), (0, 1), q)[0], q-1)
        self.assertEqual(mul((4, 3), (7, 0), q)[0], 4*7)


if __name__ == "__main__":
    unittest.main()
