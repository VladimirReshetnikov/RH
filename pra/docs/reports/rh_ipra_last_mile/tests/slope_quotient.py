#!/usr/bin/env python3
"""Check c X^b f = B in (Z/qZ)[X]/(X^D - p U), including a nonconstant U."""

from itertools import product
from math import gcd
from random import Random
import unittest


class Packet:
    def __init__(self, p, d, degree, unit):
        self.p, self.q = p, p**(2*d)
        self.degree, self.b = degree, p+1
        self.unit = unit
        # For U = 1-X, (1-X)(1+X+...+X^(D-1)) = 1-p(1-X).
        self.inverse = (p+1,) + (1,)*(degree-1) if unit == (1, -1) else unit

    def multiply(self, a, b):
        """Convolve over Z, then reduce by the monic relation."""
        v = [0] * max(self.degree, len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    v[i+j] += x*y
        while len(v) > self.degree:
            c = self.p * v.pop()
            for i, u in enumerate(self.unit):
                v[len(v)-self.degree+i] += c*u
        return tuple(x % self.q for x in v)

    def image(self, c, f):
        return self.multiply((0,)*self.b + (c,), f)

    def accepts(self, c, target):
        g, h = gcd(c, self.q), gcd(c*self.p, self.q)
        return all(v % g == 0 for v in target) and all(v % h == 0 for v in target[:self.b])

    def solve(self, c, target):
        # Solve c W = B before dividing W by the parameter power.
        g = gcd(c, self.q)
        if any(v % g for v in target):
            raise ValueError("no scalar solution")
        inv = pow(c//g, -1, self.q//g)
        w = [v//g * inv % (self.q//g) for v in target]
        if any(v % self.p for v in w[:self.b]):
            raise ValueError("parameter division fails")
        # W = p H + T with X^b dividing T. Return X^(D-b) U^(-1) H + T/X^b.
        h = self.multiply(self.inverse, [v//self.p for v in w])
        lift = self.multiply((0,)*(self.degree-self.b) + (1,), h)
        tail = [v % self.p for v in w[self.b:]] + [0]*self.b
        return tuple((x+y) % self.q for x, y in zip(lift, tail))


class SlopeQuotient(unittest.TestCase):
    def test_exhaustive_at_two(self):
        for degree, unit in ((3, (1,)), (4, (1, -1))):
            ring = Packet(2, 2, degree, unit)
            c = 4
            images = {}
            for f in product(range(ring.q), repeat=degree):
                target = ring.image(c, f)
                residue = tuple(x % 2 for x in f)
                self.assertEqual(images.setdefault(target, residue), residue)
            for target in product(range(ring.q), repeat=degree):
                self.assertEqual(ring.accepts(c, target), target in images)
                if target in images:
                    self.assertEqual(ring.image(c, ring.solve(c, target)), target)

    def test_losing_one_digit_can_break_uniqueness(self):
        # p = d = j = 2, so c X^3 = 8. Precision 2^3 loses the constant term.
        ring = Packet(2, 2, 3, (1,))
        left = ring.image(4, (0, 0, 0))
        right = ring.image(4, (1, 0, 0))
        self.assertNotEqual(left, right)
        self.assertTrue(all((x-y) % 8 == 0 for x, y in zip(left, right)))

    def test_derivative_weights(self):
        rng = Random(7619)
        for p in (2, 3, 5):
            packets = [(p*p-1, (1,)), (p+2, (1, -1))]
            if p > 2:
                packets.append((2*(p-1), (-1,)))
            for degree, unit in packets:
                for d in (p, 2*p):
                    ring = Packet(p, d, degree, unit)
                    self.assertEqual(ring.multiply(unit, ring.inverse), (1,) + (0,)*(degree-1))
                    for j in range(2, d+1):
                        with self.subTest(p=p, d=d, degree=degree, j=j):
                            c = j * p**(j-1)
                            f = tuple(rng.randrange(ring.q) for _ in range(degree))
                            target = ring.image(c, f)
                            self.assertTrue(ring.accepts(c, target))
                            found = ring.solve(c, target)
                            self.assertEqual(ring.image(c, found), target)
                            self.assertTrue(all((x-y) % p == 0 for x, y in zip(f, found)))

                            # Generate admissible targets independently of multiplication.
                            g, h = gcd(c, ring.q), gcd(c*p, ring.q)
                            divisors = [h]*ring.b + [g]*(degree-ring.b)
                            target = tuple(m * rng.randrange(ring.q//m) for m in divisors)
                            self.assertEqual(ring.image(c, ring.solve(c, target)), target)

                            # Exercise each obstruction separately.
                            bad = [0] * degree
                            bad[0] = g
                            self.assertFalse(ring.accepts(c, bad))
                            with self.assertRaises(ValueError):
                                ring.solve(c, bad)
                            if degree > ring.b:
                                bad[0], bad[ring.b] = 0, 1
                                self.assertFalse(ring.accepts(c, bad))
                                with self.assertRaises(ValueError):
                                    ring.solve(c, bad)


if __name__ == "__main__":
    unittest.main()
