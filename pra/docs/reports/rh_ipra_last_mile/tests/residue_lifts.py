#!/usr/bin/env python3
"""Residue lifts for the finite curve calculation, with no CM assumptions."""

from fractions import Fraction
import unittest

if __package__:
    from .curve_parameter import cleared_parameter, series_power
    from .divided_theta import ordinary, residue
    from .sparse_substitution import compose_exact, evaluate, inverse_exact, select
else:
    from curve_parameter import cleared_parameter, series_power
    from divided_theta import ordinary, residue
    from sparse_substitution import compose_exact, evaluate, inverse_exact, select


class ResidueLifts(unittest.TestCase):
    def test_inert_original_action_and_distinct_lifts(self):
        p, d, m = 3, 17, 9
        q = p**(2*d)
        for a in (0, 3):
            y = ordinary(Fraction(a), Fraction(0), d)[1]
            inv = inverse_exact(y)
            h = [residue(c, q) for c in compose_exact(select(y, m-1), inv)]
            f = [residue(c, q) for c in compose_exact([p**i*c for i, c in enumerate(y)], inv)]
            self.assertEqual([c % p for c in f[:m]], [0]*m)
            b = f[m] % p
            self.assertEqual(b, 2)
            g = evaluate(evaluate(h, f, q), [residue(c, q) for c in inverse_exact(h)], q)
            self.assertEqual(g[m] % p, b)
            if a == 0:
                self.assertEqual(g[m], 2624)
            t = cleared_parameter(p, a, d)
            roots = set()
            for lift in (b, b+p, g[m]):
                j = pow(lift, -1, q)
                root = -p*j % q
                roots.add(root)
                self.assertEqual((p*j+root) % q, 0)
                self.assertEqual(j*g[m] % p, 1)
                if lift == b:
                    self.assertNotEqual(j*g[m] % q, 1)
                scaled = [0] + [c * pow(root, (i-1)//(m-1), q) % q
                                for i, c in enumerate(t) if i]
                param = [c//p**i for i, c in enumerate(scaled)]
                self.assertEqual([c*p**i for i, c in enumerate(param)], scaled)
                power = series_power(param, m, p)
                self.assertEqual([c % p for c in param],
                                 [(v + (i == 1)) % p for i, v in enumerate(power)])
            self.assertEqual(len(roots), 3)

    def test_ramified_square_and_projection(self):
        # Work in the span of 1 and Y = X^I, with Y² = −p j².
        for p in (3, 5, 7, 11):
            for d in (1, p, 2*p-1):
                q = p**(2*d)
                for b in range(1, p):
                    j = pow(b, -1, q)
                    root = -p*j*j % q

                    def mul(z, w):
                        a, c = z
                        r, s = w
                        return (a*r + root*c*s) % q, (a*s + c*r) % q

                    pi = (0, -b)
                    self.assertEqual(mul(pi, pi), (q-p, 0))
                    self.assertEqual(mul(pi, (j, 0)), (0, q-1))
                    self.assertEqual(mul((-j*j, 0), (-b*b, 0)), (1, 0))
                    for c in (1, p-1):
                        # The actual leading row b + cπ has a nonzero high coordinate.
                        actual = (b, -c*b)
                        value = mul((j, 0), actual)
                        self.assertNotEqual(value, (1, 0))
                        self.assertEqual(value[0] % p, 1)

    def test_first_residue_needs_the_order_hypothesis(self):
        # Conjugate X + X³ by H = X + X². A lower term changes degree four.
        q = 5
        h = [0, 1, 1, 0, 0]
        f = [0, 1, 0, 1, 0]
        g = evaluate(evaluate(h, f, q), inverse_exact(h), q)
        self.assertNotEqual(g[4], f[4])


if __name__ == "__main__":
    unittest.main()
