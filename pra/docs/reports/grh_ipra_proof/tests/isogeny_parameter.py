#!/usr/bin/env python3
"""Check shifted rescaling and recovery from a finite isogeny equation."""

import unittest

if __package__:
    from .slope_quotient import Packet
else:
    from slope_quotient import Packet


class IsogenyParameter(unittest.TestCase):
    def check(self, p, inert, sign, d=None, twist=False):
        nu = p*p if inert else p
        I = nu-1
        D = I if inert else 2*I
        d = d or max(2*I+1, nu*nu if nu <= 5 else 0)
        ring = Packet(p, d, D, (sign,) if inert else (-1,))
        zero = (0,)*D
        one = (1,)+zero[1:]
        mul, q = ring.multiply, ring.q
        tail = (1, 1)+zero[2:]
        x = (0, 1)+zero[2:]

        def add(a, b, sign=1):
            return tuple((x+sign*y) % q for x, y in zip(a, b))

        def power(a, n):
            v = one
            for _ in range(n):
                v = mul(v, a)
            return v

        def term(t, m, j):
            # Coefficient of z^j in t(z)^m, with t(0)=0.
            v = [one]+[zero]*j
            for _ in range(m):
                w = [zero]*(j+1)
                for i, a in enumerate(v):
                    if a != zero:
                        for h in range(1, j-i+1):
                            if t[h] != zero:
                                w[i+h] = add(w[i+h], mul(a, t[h]))
                v = w
            return v[j]

        # In the signed examples pi=p or pi^2=-p. Also test the
        # general theorem by multiplying pi by the unit 1+X.
        u = add(one, x) if twist else one
        v = one
        if twist:
            for _ in range(2*d*D):
                v = add(one, mul(x, v), -1)
        self.assertEqual(mul(u, v), one)
        b, inv = mul((-sign,), u), mul((-sign,), v)
        pi = mul((sign,), mul(power(x, I), u))
        k = mul(power(x, D-I), mul(ring.inverse, mul((sign,), v)))
        self.assertEqual(mul(b, inv), one)
        self.assertEqual(add(mul(pi, inv), power(x, I)), zero)
        self.assertEqual(mul(k, pi), mul((p,), one))
        high = mul(inv, mul(power(x, I), tail))
        self.assertTrue(all(c % p == 0 for c in high[:I]))

        # T(pi z) = pi T + b T^nu + (1+X) T^(2nu-1), T'(0) = p.
        t = [zero, mul((p,), one)]+[zero]*(d-1)
        for j in range(2, d+1):
            rhs = add(zero, add(mul(b, term(t, nu, j)), mul(tail, term(t, 2*nu-1, j))), -1)
            row = mul(v, rhs)
            self.assertTrue(all(c % p == 0 for c in row[:I]))
            initial = tuple(sign*c for c in row[I:]) + tuple(
                (1 if inert else -sign)*(c//p) for c in row[:I])
            z = power(pi, j-1)
            for _ in range(4*d):
                t[j] = add(initial, mul(z, t[j]))
            self.assertEqual(mul(pi, t[j]), add(rhs, mul(power(pi, j), t[j])))

        a = [zero]+[mul(power(x, j-1), t[j]) for j in range(1, d+1)]
        # A different lift with the same isogeny equation at the cutoff.
        if d >= 2:
            delta = mul((q//p,), k)
            self.assertNotEqual(delta, zero)
            self.assertEqual(mul(pi, delta), zero)
            a[d] = add(a[d], delta)
        y = [tuple(c//p**j for c in v) for j, v in enumerate(a)]
        for j in range(d+1):
            self.assertEqual(mul((p**j,), y[j]), a[j])
            r = add(term(a, nu, j), mul(high, term(a, 2*nu-1, j)))
            self.assertEqual(mul(power(pi, j), a[j]), mul(pi, add(a[j], r, -1)))
            target = add(one if j == 1 else zero, term(y, nu, j))
            self.assertTrue(all(c % p == 0 for c in add(target, y[j], -1)[:I]))

    def test_inert(self):
        for p in (2, 3):
            for sign in (1, -1):
                self.check(p, True, sign)

    def test_ramified(self):
        for p in (3, 5):
            for sign in (1, -1):
                self.check(p, False, sign)

    def test_nonscalar_leading_unit(self):
        self.check(2, True, 1, 16, twist=True)
        self.check(3, False, -1, 9, twist=True)

    def test_below_first_nonlinear_degree(self):
        self.check(2, True, -1, 1)
        self.check(3, False, 1, 2)

    def test_cancellation_needs_room(self):
        # Inert at 2, d=2, E=z^4. Take Y=z+z^2, A=Y(2z).
        # The quadratic row 2 A_2 = 2^2 A_2 holds modulo 8 only.
        p, j = 2, 2
        y = 1
        a = p**j * y
        error = p*a - p**j*a
        self.assertEqual(error % p**(j+1), 0)
        self.assertNotEqual(error % p**(2*j), 0)
        self.assertNotEqual(y % p, 0)  # Y_2 cannot equal [Y^4]_2 modulo p.


if __name__ == "__main__":
    unittest.main()
