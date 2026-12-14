#!/usr/bin/env python3
"""Solve the cleared functional equation in the inert and ramified packets."""

from random import Random
import unittest

if __package__:
    from .slope_quotient import Packet
else:
    from slope_quotient import Packet


class FunctionalEquation(unittest.TestCase):
    def check(self, p, inert):
        u = p*p if inert else p
        d = u+p if inert else p*p+1
        width = u-1
        degree = width if inert else 2*width
        ring = Packet(p, d, degree, (1,) if inert else (-1,))
        rng = Random(p+d)
        mul, q = ring.multiply, ring.q
        zero = (0,)*degree
        one = (1,) + zero[1:]
        pi = mul((0,)*width + (1,), one)

        def add(a, b):
            return tuple((x+y) % q for x, y in zip(a, b))

        def lift(a):
            return add(a, mul(pi, tuple(rng.randrange(q) for _ in zero)))

        def project(a):
            return tuple(x % p for x in a[:width])

        # Lift Y = t + t^u + ... with arbitrary terms in the parameter ideal.
        powers = [1]
        while powers[-1]*u <= d:
            powers.append(powers[-1]*u)
        y = [zero] + [lift(one if i in powers else zero) for i in range(1, d+1)]
        m = p+1 if inert else 2
        lam = lift((1, 1) + zero[2:])
        h = [lam] + [zero]*d
        for _ in range(m):
            row = [zero]*(d+1)
            for i, a in enumerate(h):
                if a != zero:
                    for j in range(1, d-i+1):
                        row[i+j] = add(row[i+j], mul(a, y[j]))
            h = row

        # Independently predict the reduced coefficients from Frobenius pairs.
        pairs = [i + (p*j if inert else j) for i in powers for j in powers]
        self.assertLessEqual(u+m-1, d)
        for j in range(m, d+1):
            with self.subTest(p=p, inert=inert, j=j):
                c = j*p**(j-1)
                H = lift(h[j]) if (j-m) % width == 0 else zero
                self.assertEqual(project(H), project(mul((pairs.count(j),), lam)))
                if j == u+m-1:
                    self.assertNotEqual(project(H), project(zero))
                rhs = ring.image(c, H)
                # Generate B independently by rationalizing 1-N. In the
                # ramified packet pi^2 = -p, so N^2 is scalar.
                if inert:
                    N = (p**(j-2),)
                    B = mul((pow(1-N[0], -1, q),), rhs)
                elif j == 2:
                    N = (-1,)
                    B = mul((pow(2, -1, q),), rhs)
                else:
                    N = (-1,)
                    for _ in range(j-2):
                        N = mul(N, pi)
                    factor = pow(1-(-p)**(j-2), -1, q)
                    B = mul((factor,), add(rhs, mul(N, rhs)))
                self.assertEqual(B, add(rhs, mul(N, B)))

                # Recover f from H by the finite geometric sum or by halving.
                if j == 2:
                    f = mul(((q+1)//2,), H)
                    self.assertNotEqual(project(f), project(H))
                else:
                    f = zero
                    for _ in range(4*d):
                        f = add(H, mul(N, f))
                    self.assertEqual(f, add(H, mul(N, f)))
                self.assertEqual(ring.image(c, f), B)
                self.assertTrue(ring.accepts(c, B))
                self.assertEqual(project(ring.solve(c, B)), project(f))
                weight = pow(2, -1, p) if j == 2 else pairs.count(j)
                self.assertEqual(project(f), project(mul((weight,), lam)))

                # A top-digit error can pass both gcd checks but fail the
                # functional equation for this H.
                bad = add(B, (q//p,) + zero[1:])
                self.assertTrue(ring.accepts(c, bad))
                self.assertNotEqual(bad, add(rhs, mul(N, bad)))

    def test_inert(self):
        for p in (2, 3, 5):
            self.check(p, True)

    def test_ramified(self):
        for p in (3, 5):
            self.check(p, False)


if __name__ == "__main__":
    unittest.main()
