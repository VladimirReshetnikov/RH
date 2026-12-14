#!/usr/bin/env python3
"""Polynomial actions in (Z/q)[i] on the translated curve with a = 0."""

from functools import reduce
import unittest

if __package__:
    from .divided_theta import ordinary, residue
    from .scalar_action import multiple
else:
    from divided_theta import ordinary, residue
    from scalar_action import multiple


def power(x, n, unit, mul):
    y = unit
    while n:
        if n & 1:
            y = mul(y, x)
        x = mul(x, x)
        n //= 2
    return y


class LinearAction(unittest.TestCase):
    def test_gaussian_lift(self):
        p, k, d = 3, 18, 9
        q = p**k
        zero, unit = (0, 0), (1, 0)
        one = [unit] + [zero]*d
        t = [zero, unit] + [zero]*(d-1)

        def plus(x, y):
            return (x[0]+y[0]) % q, (x[1]+y[1]) % q

        def times(x, y):
            a, b = x
            c, e = y
            return (a*c-b*e) % q, (a*e+b*c) % q

        def add(*rows):
            return [reduce(plus, col) for col in zip(*rows)]

        def scale(x, row):
            return [times(x, c) for c in row]

        def mul(f, g):
            h = [zero]*(d+1)
            for i, c in enumerate(f):
                for j, b in enumerate(g[:d+1-i]):
                    h[i+j] = plus(h[i+j], times(c, b))
            return h

        def compose(f, g):
            h = [zero]*(d+1)
            for c in reversed(f):
                h = mul(h, g)
                h[0] = plus(h[0], c)
            return h

        # Y(iz) = iY(z) and X(iz) = -X(z) when a = 0.
        y0 = ordinary(0, 0, d)[1]
        T = [(residue(c*p**n, q), 0) for n, c in enumerate(y0)]
        U = [(v, 0) for v in multiple(0, d, q, 1)[0]]

        def check(g, speed):
            direct = [times(c, power(speed, n, unit, times)) for n, c in enumerate(T)]
            self.assertEqual(compose(g, T), direct)

        check(scale((0, 1), t), (0, 1))
        for l, m in ((1, 1), (2, 1), (1, 2), (3, 1)):
            with self.subTest(l=l, m=m):
                y = [(v, 0) for v in multiple(0, d, q, l)[1]]
                w = [(0, v) for v in multiple(0, d, q, m)[1]]
                x, z = compose(U, y), compose(U, w)
                self.assertEqual(z, [((-v) % q, 0) for v in multiple(0, d, q, m)[0]])

                # Euler addition in the outer variable, with both X values recovered.
                xz = mul(x, z)
                L = add(one, scale((-1, 0), xz))
                inv = power(L, q**(d+1)-1, one, mul)
                self.assertEqual(mul(inv, L), one)
                numerator = add(mul(L, mul(add(one, xz), add(y, w))),
                                mul(mul(add(scale((3, 0), one), xz), add(x, z)),
                                    add(mul(x, w), mul(z, y))))
                g = mul(numerator, power(inv, 3, one, mul))
                check(g, (l, m))

                # Binary powering gives the same composition iterate as the linear loop.
                speed = power((l, m), q**k, unit, times)
                lift = power(g, q**k, t, compose)
                check(lift, speed)
                self.assertEqual(power(speed, 8, unit, times), unit)
                self.assertEqual(power(speed, 4, unit, times) == unit, l % p == 0)


if __name__ == "__main__":
    unittest.main()
