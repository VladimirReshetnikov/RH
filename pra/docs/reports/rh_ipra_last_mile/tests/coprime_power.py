#!/usr/bin/env python3
"""Finite power recovery and cyclic norm tests in (Z/p^k)[X]/(X^(d+1))."""

import unittest


def unit(d):
    return [1] + [0] * d


def mul(a, b, q):
    return [sum(a[j] * b[i-j] for j in range(i+1)) % q for i in range(len(a))]


def power(a, n, q):
    result = unit(len(a) - 1)
    while n:
        if n % 2:
            result = mul(result, a, q)
        n //= 2
        a = mul(a, a, q)
    return result


def reciprocal(a, q):
    """Use triangular substitution so inversion is independent of the period."""
    assert a[0] == 1
    b = [1]
    for i in range(1, len(a)):
        b.append(-sum(a[j] * b[i-j] for j in range(1, i+1)) % q)
    return b


def scale(a, z, q):
    return [c * pow(z, i, q) % q for i, c in enumerate(a)]


class CoprimePower(unittest.TestCase):
    def test_root(self):
        for p, k, d, m in ((2, 4, 0, 3), (2, 2, 5, 3), (3, 5, 8, 8), (5, 4, 7, 24)):
            with self.subTest(p=p, k=k, d=d, m=m):
                q = p**k
                t = max(1, d.bit_length())
                period = q**t
                a = [1] + [(2*i-3) % q for i in range(1, d+1)]
                self.assertEqual(power(a, period, q), unit(d))
                u = scale(a, p, q)
                b = power(a, m, q)
                self.assertEqual(power(u, m, q), scale(b, p, q))
                r = pow(m, -1, period)
                self.assertEqual(u, scale(power(b, r, q), p, q))

    def test_norm(self):
        for p, g in ((3, 2), (5, 2), (7, 3)):
            with self.subTest(p=p):
                m, d = p - 1, p + 1
                q = p**(d+2)
                period = q**(d+1)
                # Teichmüller lift of a primitive root to the exponent modulus.
                z = pow(g, period//p, period)
                self.assertEqual(pow(z, m, period), 1)
                self.assertEqual(len({pow(z, i, p) for i in range(m)}), m)
                s = pow(z, -(p+1), period)
                self.assertEqual(pow(s, m, period), 1)

                def tau(a):
                    return power(scale(a, z, q), s, q)

                def quotient(a):
                    return mul(a, reciprocal(tau(a), q), q)

                # P = Q/τQ and W = P₀/τP₀ with Q = D(Q₀) and P = D(P₀).
                # Working before dilation avoids dividing residues by p.
                base = [1, 1, q-2, 3] + [0] * (d-3)
                source = scale(base, p, q)
                u = quotient(source)
                witness = quotient(quotient(base))
                self.assertNotEqual(u, unit(d))
                self.assertEqual(u, mul(tau(u), scale(witness, p, q), q))

                c = norm = product = unit(d)
                orbit, twist = u, source
                for _ in range(m):
                    self.assertEqual(u, mul(orbit, scale(c, p, q), q))
                    norm = mul(norm, orbit, q)
                    product = mul(product, c, q)
                    c = mul(tau(c), witness, q)
                    orbit, twist = tau(orbit), tau(twist)
                self.assertEqual(twist, source)
                self.assertEqual(orbit, u)
                self.assertEqual(norm, unit(d))
                self.assertEqual(power(u, m, q), scale(product, p, q))
                r = pow(m, -1, period)
                self.assertEqual(u, scale(power(product, r, q), p, q))

                # Add back a fixed series E with a genuine quadratic term.
                # Identify E again from the norm of the uncorrected Y.
                def orbit_product(a):
                    b = unit(d)
                    for _ in range(m):
                        b, a = mul(b, a, q), tau(a)
                    return b, a

                e, end = orbit_product(base)
                self.assertEqual(end, base)
                self.assertEqual(tau(e), e)
                self.assertNotEqual(e[2], 0)
                y = mul(u, e, q)
                self.assertEqual(y, mul(tau(y), scale(witness, p, q), q))
                total, end = orbit_product(y)
                self.assertEqual(end, y)
                self.assertEqual(total, power(e, m, q))
                self.assertEqual(power(total, r, q), e)
                self.assertEqual(mul(y, reciprocal(e, q), q), u)

                # A fixed leading quadratic coefficient spoils the norm.
                bad = [1, 0, p*p] + [0] * (d-2)
                norm, _ = orbit_product(bad)
                self.assertEqual(norm[2], m*p*p)
                self.assertNotEqual(norm, unit(d))

    def test_hypotheses(self):
        # A non-dilatable unit can have a dilatable p-th power.
        for p in (2, 3, 5):
            q = p**3
            a = [1, 0, 0, p*p]
            self.assertNotEqual(a[3] % (p**3), 0)
            self.assertEqual(power(a, p, q), unit(3))
            with self.assertRaises(ValueError):
                pow(p, -1, q**4)
        # Modulo 9 the degree-three term of (1 + X)^9 survives.
        a = [1, 1, 0, 0]
        self.assertNotEqual(power(a, 2 * pow(2, -1, 9), 9), a)


if __name__ == "__main__":
    unittest.main()
