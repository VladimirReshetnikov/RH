#!/usr/bin/env python3
"""Twist lifts and dilation descent over quadratic coefficient extensions."""

from math import factorial
import unittest


def power(base, exponent, mul, unit):
    out = unit
    while exponent:
        if exponent % 2:
            out = mul(out, base)
        base = mul(base, base)
        exponent //= 2
    return out


def scalar_lift(g, p, period):
    # period is a positive power of p.
    return pow(g, period // p, period)


class LiftedTwist(unittest.TestCase):
    def test_prime_field(self):
        for p, a in ((3, 2), (5, 2), (7, 3)):
            d, m = p - 1, p - 1
            q = p**(2*d)
            period = q**(d+1)
            z = scalar_lift(a, p, q)
            s = scalar_lift(pow(a, p-3, p), p, period)
            self.assertEqual(z % p, a)
            self.assertEqual(len({pow(z, i, q) for i in range(m)}), m)
            self.assertEqual(pow(z, m, q), 1)
            self.assertEqual(pow(s, m, period), 1)
            self.assertEqual(z**(p+1) * s % q, 1)
            self.assertNotEqual(pow(scalar_lift(p, p, period), m, period), 1)
            for j in range(3*m + 1):
                ratio = pow(z, j, q) * s % q
                value = sum(pow(ratio, i, q) for i in range(m)) % q
                self.assertEqual(value, m if (j-p-1) % m == 0 else 0)

    def test_euler_residual(self):
        # Here the corrected norm has derivative zero and is not one.
        for p, a in ((3, 2), (5, 2), (7, 3)):
            d, m = 2*p, p-1
            q = p**(2*d)
            period = q**(d+1)
            z = scalar_lift(a, p, q)
            s = scalar_lift(pow(a, p-3, p), p, period)
            unit = [1] + [0]*d

            def mul(f, g):
                return [sum(f[j]*g[i-j] for j in range(i+1)) % q for i in range(d+1)]

            def delta(f):
                return [i*c % q for i, c in enumerate(f)]

            def rescale(f, c):
                return [v*pow(c, j, q) % q for j, v in enumerate(f)]

            y = [1, p] + [0]*(d-1)
            orbit, norm = y, unit
            for _ in range(m):
                norm = mul(norm, orbit)
                orbit = power(rescale(orbit, z), s, mul, unit)
            self.assertEqual(orbit, y)
            self.assertNotEqual(norm, unit)
            u = [0] + [-(-p)**i % q for i in range(1, d+1)]
            self.assertEqual(delta(y), mul(y, u))
            v = [c if (j-p-1) % m == 0 else 0 for j, c in enumerate(u)]
            self.assertEqual(delta(norm), mul(norm, [m*c for c in v]))
            h = power(norm, pow(-m, -1, period), mul, unit)
            self.assertEqual(mul(norm, power(h, m, mul, unit)), unit)
            h[p] = (h[p] + q//p) % q
            # The perturbation at degree p is killed by both p and v.
            self.assertEqual(delta(h), mul(h, [-c for c in v]))
            residual = mul(norm, power(h, m, mul, unit))
            self.assertNotEqual(residual, unit)
            self.assertEqual(delta(residual), [0]*(d+1))
            for f in (residual, mul(y, h)):
                self.assertTrue(all(c % p**i == 0 for i, c in enumerate(f)))

    def test_quadratic(self):
        for p, a in ((2, -1), (3, 2), (5, 2), (7, 3)):
            with self.subTest(p=p):
                self.check_extension(p, a)

    def check_extension(self, p, a):
        d, m = p - 1, p*p - 1
        k = 2*d
        q = p**k
        period = q**(d+1)
        if p > 2:
            self.assertEqual(pow(a, (p-1)//2, p), p-1)
        # (x,y) represents x + y*u with u^2 = a + b*u.
        b = -1 if p == 2 else 0
        one, zero = (1, 0), (0, 0)

        def mul(t, c):
            x, y = t
            v, w = c
            return ((x*v + a*y*w) % q, (x*w + y*v + b*y*w) % q)

        def cp(b, n):
            return power(b, n, mul, one)

        def residue(b):
            return (b[0] % p, b[1] % p)

        def primitive(b):
            return len({residue(cp(b, i)) for i in range(m)}) == m

        seed = next((x, 1) for x in range(1, p) if primitive((x, 1)))
        z = cp(seed, q**k)
        self.assertEqual(residue(z), seed)
        self.assertTrue(primitive(z))
        self.assertEqual(cp(z, m), one)
        g = pow(seed[0]**2 + b*seed[0] - a, -1, p)
        s = scalar_lift(g, p, period)
        self.assertEqual(pow(s, m, period), 1)
        self.assertEqual(mul(cp(z, p+1), (s, 0)), one)
        self.assertNotEqual(mul(cp(z, p+1), (scalar_lift(g+1, p, period), 0)), one)
        for j in range(2*m + 1):
            ratio = mul(cp(z, j), (s, 0))
            value = tuple(sum(t) % q for t in zip(*(cp(ratio, i) for i in range(m))))
            self.assertEqual(value, (m, 0) if (j-p-1) % m == 0 else zero)

        def product(f, h):
            out = []
            for i in range(d+1):
                pairs = (mul(f[j], h[i-j]) for j in range(i+1))
                out.append(tuple(sum(t) % q for t in zip(*pairs)))
            return out

        unit = [one] + [zero]*d

        def rescale(f, c):
            return [mul(v, cp(c, i)) for i, v in enumerate(f)]

        def twist(f):
            return power(rescale(f, z), s, product, unit)

        def exp(c):
            # exp(c X) through degree d < p.
            return [mul(cp(c, i), (pow(factorial(i), -1, q), 0)) for i in range(d+1)]

        y = exp((p, 0))
        x, t = mul(z, (s, 0))
        witness = exp((1-x, -t))
        # Perturb the witness in the kernel of degree dilation. Choose
        # the direction so the recovered lift still has a u-coordinate.
        v, w = witness[d]
        shift = p**(k-d)
        witness[d] = ((v + shift) % q, w) if p == 2 else (v, (w + shift) % q)
        self.assertEqual(product(twist(y), rescale(witness, (p, 0))), y)

        orbit = y
        norm = factor = total = unit
        for _ in range(m):
            self.assertEqual(product(orbit, rescale(factor, (p, 0))), y)
            norm = product(norm, orbit)
            total = product(total, factor)
            orbit = twist(orbit)
            factor = product(twist(factor), witness)
        self.assertEqual(orbit, y)
        self.assertEqual(norm, unit)
        lifted = power(total, pow(m, -1, period), product, unit)
        self.assertEqual(rescale(lifted, (p, 0)), y)
        self.assertNotEqual(lifted[d][1], 0)
        # The coordinate projection commutes with scalar dilation.
        base = [x for x, _ in lifted]
        self.assertEqual([(x*p**i % q, 0) for i, x in enumerate(base)], y)


if __name__ == "__main__":
    unittest.main()
