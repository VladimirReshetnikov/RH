#!/usr/bin/env python3
"""Selection and linear replacement at finite precision."""

from fractions import Fraction
from math import factorial
import unittest

if __package__:
    from .curve_parameter import cleared_parameter
    from .divided_theta import ordinary, product, residue
else:
    from curve_parameter import cleared_parameter
    from divided_theta import ordinary, product, residue


def select(f, width, a=1):
    return [x if (i-a) % width == 0 else 0 for i, x in enumerate(f)]


def evaluate(g, t, q):
    n = len(t)
    acc = [0]*n
    for v in reversed(g):
        acc = [x % q for x in product(acc, t, n-1)]
        acc[0] = (acc[0]+v) % q
    return acc


def compose_exact(g, t):
    n = len(t)
    v = [0]*n
    for x in reversed(g):
        v = product(v, t, n-1)
        v[0] += x
    return v


def inverse_exact(y):
    # The unit tangent gives a triangular system over the rationals.
    n = len(y)
    assert y[:2] == [0, 1]
    v = [0, 1] + [0]*(n-2)
    for i in range(2, n):
        v[i] = -compose_exact(y[:i+1], v[:i+1])[i]
    return v


class SparseSubstitution(unittest.TestCase):
    def test_all_classes_and_mixed_lengths(self):
        for q in (4, 9, 25):
            for width in range(1, 7):
                t = select([j*j+3*j+1 for j in range(15)], width)
                for length in (1, 7, 17):
                    g = [5*j+7 for j in range(length)]
                    gt = evaluate(g, t, q)
                    for a in range(width):
                        self.assertEqual(select(gt, width, a), evaluate(select(g, width, a), t, q))

    def test_positive_weights_have_a_factor(self):
        for p in (2, 3, 5, 7):
            for j in range(1, 50):
                w = Fraction(p**j, factorial(j))
                for k in (1, 2, 2*j):
                    q = p**k
                    self.assertEqual(residue(w, q), (p*residue(w/p, q)) % q)

    def test_nonunique_solutions_with_the_same_first_nonlinear_row(self):
        p, m = 3, 9
        for d in (1, 2, 8, 9, 16, 17):
            q = p**(2*d)
            t = cleared_parameter(p, 0, d)
            self.assertTrue(all(x % p == 0 for x in t))
            target = [z*pow(p, j, q) % q for j, z in enumerate(t)]
            g = [0]*(d+1)
            g[1] = p + q//p
            if d >= 2:
                g[2] = q//(p*p)
            if d >= m:
                g[m] = 2624 % q
            if d == 17:
                y = ordinary(0, Fraction(0), d)[1]
                g[d] = residue((p**d-p)*y[d] - m*2624*y[m], q)
            self.assertEqual(evaluate(g, t, q), target)
            sparse = select(g, m-1)
            if d >= 2:
                self.assertNotEqual(sparse, g)
            self.assertEqual(evaluate(sparse, t, q), target)
            self.assertNotEqual(sparse[1] % q, p)
            sparse[1] = p
            self.assertEqual(evaluate(sparse, t, q), target)
            self.assertTrue(all(j in (1, m) or j >= 2*m-1 or x == 0
                                for j, x in enumerate(sparse)))

    def test_change_of_coordinate_on_cleared_curve(self):
        p, d = 3, 17
        q = p**(2*d)
        x = [0, 1] + [0]*(d-1)
        for a in (0, 3):
            # Construct H and f independently of finite modular iteration
            # using the ordinary unscaled coordinate over the rationals.
            y = ordinary(Fraction(a), Fraction(0), d)[1]
            inv = inverse_exact(y)
            self.assertEqual(compose_exact(y, inv), x)
            h = [residue(c, q) for c in compose_exact(select(y, 8), inv)]
            f = [residue(c, q) for c in compose_exact([p**i*c for i, c in enumerate(y)], inv)]
            e = [(u-v) % q for u, v in zip(x, h)]
            self.assertEqual(e[:2], [0, 0])
            self.assertTrue(any(e))
            u = [residue(p**i*c, q) for i, c in enumerate(y)]
            t = cleared_parameter(p, a, d)
            self.assertEqual(evaluate(h, u, q), t)
            self.assertEqual(evaluate(f, u, q), [p**i*c % q for i, c in enumerate(u)])
            v = [0]*(d+1)
            for i in range(1, d+1):
                v = [(s+r) % q for s, r in zip(x, evaluate(e, v, q))]
                self.assertEqual(evaluate(v, t, q)[:i+1], u[:i+1])
            self.assertEqual(evaluate(h, v, q), x)
            g = evaluate(evaluate(h, f, q), v, q)
            self.assertEqual(evaluate(g, t, q), [p**i*c % q for i, c in enumerate(t)])
            self.assertEqual(g[9], residue((p**9-p)*y[9], q))
            self.assertNotEqual(g[9] % p, 0)

    def test_tangent_alone_does_not_suffice(self):
        # The coefficient in degree three fails divisibility by 3.
        t = [0, 3, 0, 1]
        self.assertEqual(3*3 % 9, 0)
        self.assertNotEqual(evaluate([0, 3], t, 9), evaluate([0, 0], t, 9))


if __name__ == "__main__":
    unittest.main()
