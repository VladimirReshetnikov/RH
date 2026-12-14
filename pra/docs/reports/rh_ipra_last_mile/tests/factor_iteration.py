#!/usr/bin/env python3
"""Check factor iteration against explicit substitution and a lifted twist."""

import unittest

if __package__:
    from .lifted_twist import power, scalar_lift
else:
    from lifted_twist import power, scalar_lift


class FactorIteration(unittest.TestCase):
    def test_iteration(self):
        for p, d, z in ((2, 3, 3), (3, 4, 2), (5, 5, 3), (7, 3, 5)):
            for k in {d+1, 2*d}:
                with self.subTest(p=p, d=d, k=k):
                    self.check_lift(p, k, d, z)

    def check_lift(self, p, k, d, z):
        q = p**k
        period = q**(d+1)
        unit = [1] + [0]*d

        def mul(a, b):
            return [sum(a[j]*b[n-j] for j in range(n+1)) % q for n in range(d+1)]

        def scale(a, r):
            return [x*pow(r, n, q) % q for n, x in enumerate(a)]

        def exp(a, m):
            return power(a, m, mul, unit)

        # Y(t) = (1 + pt)(1 + t^d) is a principal unit outside
        # the dilation image. The quotient has a dilated last term
        # since z^d - m = -p^d.
        m = z**d + p**d
        g = pow(m, -1, p)
        linear = [1, 1] + [0]*(d-1)
        y = mul(scale(linear, p), [1] + [0]*(d-1) + [1])
        self.assertEqual(y[d] % p, 1)
        w = mul(mul(scale(linear, z), exp(linear, period-m)),
                [1] + [0]*(d-1) + [q-1])
        self.assertEqual(scale(y, z), mul(exp(y, m), scale(w, p)))

        def compose(left, right):
            a, b, u = left
            c, e, v = right
            return a*c % q, b*e % period, mul(exp(u, e), scale(v, a))

        def iterate(i):
            return power((z, m, w), i, compose, (1, 1, unit))

        previous = unit
        for i in range(9):
            speed, exponent, witness = iterate(i)
            self.assertEqual(witness, previous)
            self.assertEqual(scale(y, speed), mul(exp(y, exponent), scale(witness, p)))
            previous = mul(exp(w, exponent), scale(previous, z))

        speed, exponent, witness = iterate(q**k)
        s = scalar_lift(g, p, period)
        self.assertEqual(speed, pow(z, q**k, q))
        self.assertEqual(exponent, pow(m, q**k, period))
        self.assertEqual(s * exponent % period, 1)

        def quotient(weight):
            return mul(y, exp(exp(scale(y, speed), weight), period-1))

        self.assertEqual(quotient(s), scale(exp(witness, s*(period-1)), p))
        self.assertNotEqual(quotient((s+1) % period)[d] % p, 0)


if __name__ == "__main__":
    unittest.main()
