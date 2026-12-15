#!/usr/bin/env python3
"""Compare the actual inert parameters with an independent scalar ODE."""

from fractions import Fraction
from math import comb, factorial
import unittest

from quadratic_taylor import residue, weighted


def root(k):
    q = 3**k
    b = -2 * pow(32, -1, q)
    u = 0
    for _ in range(k):
        u = (b + 3*u*u) % q
    return (2 - 12*u) % q


def scalar_rows(c, d, forcing=2):
    """Exact derivatives from x'' = forcing + 6x² + cx and T' = -vT."""
    x, u, v, t = [0], [0], [0], [1]
    for i in range(d):
        def conv(f, g):
            return sum(comb(i, j)*f[j]*g[i-j] for j in range(i+1))

        x.append(u[i])
        u.append(forcing*(i == 0) + 6*conv(x, x) + c*x[i])
        v.append(x[i])
        t.append(-conv(v, t))
    return t


def curve_rows(c, d, q):
    """Original two-coordinate motion in (Z/q)[a]/(a²-c)."""
    zero = (0, 0)

    def add(*terms):
        return tuple(sum(cs) % q for cs in zip(*terms))

    def scale(r, z):
        return tuple(r*b % q for b in z)

    def mul(z, w):
        return ((z[0]*w[0] + c*z[1]*w[1]) % q, (z[0]*w[1] + z[1]*w[0]) % q)

    x, y, v, t = [zero], [zero], [zero], [(1, 0)]
    for i in range(d):
        def conv(f, g):
            return add(*(scale(comb(i, j), mul(f[j], g[i-j])) for j in range(i+1)))

        x.append(add(scale(2, y[i]), mul((0, 1), x[i])))
        y.append(add((int(i == 0), 0), scale(3, conv(x, x)), mul((0, -1), y[i])))
        v.append(x[i])
        t.append(scale(-1, conv(v, t)))
    return t


class InertCurveTest(unittest.TestCase):
    def test_selected_root(self):
        s = 2
        for k in range(1, 53):
            q = 3**k
            s, = [z for z in range(s, q, q//3) if (z*z-7) % q == 0]
            self.assertEqual(root(k), s)
            self.assertEqual(s % 3, 2)

    def test_corrected_curve(self):
        for d in range(1, 27):
            k = 2*d
            q = 3**k
            s = root(k)
            h = 3*s*pow(7, -1, q) % q
            a = scalar_rows(-7*h, d)
            self.assertEqual(curve_rows(-3*s, d, q), [(z % q, 0) for z in a])
            # Directly differentiate T times exp(h Z²/3).
            g = [1]
            for i in range(1, d+1):
                g.append(2*(h//3)*(i-1)*g[i-2] if i >= 2 else 0)
            t = sum(comb(d, i)*g[i]*a[d-i] for i in range(d+1))
            self.assertEqual(weighted(a, h, 3, k, d), residue(Fraction(3**d*t, factorial(d)), q))

    def test_other_signed_representatives(self):
        for d in range(1, 17):
            q = 3**(2*d)
            h = 3*root(2*d)*pow(7, -1, q) % q
            a = scalar_rows(-7*h, d)
            for z in (h-q, h+2*q):
                b = scalar_rows(-7*z, d)
                self.assertEqual([x % q for x in a], [x % q for x in b])
                self.assertEqual(weighted(a, h, 3, 2*d, d), weighted(b, z, 3, 2*d, d))

    def test_fixed_precision_all_orders(self):
        for k in (1, 2, 3, 7, 18):
            q = 3**k
            h = 3*root(k)*pow(7, -1, q) % q - q
            t = scalar_rows(-7*h, 19)
            g = [1, 0]
            for i in range(2, 20):
                g.append(2*(h//3)*(i-1)*g[i-2])
            for m in range(20):
                self.assertEqual(t[:m+1], scalar_rows(-7*h, m))
                z = sum(comb(m, j)*g[j]*t[m-j] for j in range(m+1))
                expected = residue(Fraction(3**m*z, factorial(m)), q)
                self.assertEqual(weighted(t, h, 3, k, m), expected)

    def test_fixed_integer_scale(self):
        # The same signed derivative table is used for every precision.
        fixed = scalar_rows(-42, 36, forcing=56)
        self.assertEqual(fixed[:7], [1, 0, 0, 0, -56, 0, 2352])
        for k in (1, 2, 3, 6, 12, 30, 48):
            q = 3**k
            s = root(k)
            h = 3*s*pow(7, -1, q) % q
            self.assertEqual(2*s*h % q, 6 % q)
            local = curve_rows(-3*s, 36, q)
            for i, (t, imag) in enumerate(local):
                self.assertEqual(imag, 0)
                if i % 2:
                    self.assertEqual((t, fixed[i]), (0, 0))
                scale = pow(2*s, i//2, q)
                self.assertEqual(t*scale % q, fixed[i] % q)
                # Compare the entire corrected coefficient after clearing.
                coeff = weighted([a for a, _ in local], h, 3, k, i)
                self.assertEqual(coeff*scale % q, weighted(fixed, 6, 3, k, i))
                if i % 4 == 0:
                    self.assertEqual(scale, pow(28, i//4, q))

    def test_product_of_forms(self):
        # A coefficient of total degree t always carries X^t.
        # Work on the left in the packet with 2 X^8 = -3.
        # On the right expand the fixed rational source first.
        d = 12
        fixed = scalar_rows(-42, d, forcing=56)
        exact = [sum(Fraction(fixed[i-2*j] * 2**j, factorial(i-2*j) * factorial(j))
                     for j in range(i//2+1)) for i in range(d+1)]
        self.assertEqual(exact[4]/28, Fraction(-1, 84))
        forms = [(1, 1), (2, -1), (-1, 3)]

        def product(table, inputs, modulus=None):
            out = {(0, 0): 1}
            for a, b in inputs:
                new = {}
                for (t, u), old in out.items():
                    for i in range(d+1-t):
                        if not table[i]:
                            continue
                        for j in range(i+1):
                            pos = (t+i, u+j)
                            term = old * table[i] * comb(i, j) * a**j * b**(i-j)
                            if modulus and t % 8 + i % 8 >= 8:
                                term *= -3 * pow(2, -1, modulus)
                            value = new.get(pos, 0) + term
                            new[pos] = value % modulus if modulus else value
                out = new
            return out

        for r in (0, 1, 3):
            target = product(exact, forms*r)
            for k in (1, 8, 24):
                q = 3**k
                s = root(k)
                raw = [t for t, _ in curve_rows(-3*s, d, q)]
                h = 3*s*pow(7, -1, q) % q
                local = [weighted(raw, h, 3, k, i) * pow(-3*pow(2, -1, q), i//8, q) % q
                         for i in range(d+1)]
                actual = product(local, forms*r, q)
                for t in range(0, d+1, 4):
                    for u in range(t+1):
                        coeff = Fraction(target.get((t, u), 0)) * 3**t * Fraction(-3, 2)**(t//8)
                        self.assertEqual(actual.get((t, u), 0)*28**(t//4) % q, residue(coeff, q))

                # For a dilated residual table, X only comes from the
                # curve factors. Combine contributions in the same X slot.
                residual = [(2, 1, 5), (4, 3, -1), (8, 1, 7), (10, 4, -2)]
                for t in range(4, d+1, 4):
                    for u in range(t+1):
                        left, right = [0]*8, [0]*8
                        for a, j, val in residual:
                            if a > t:
                                continue
                            i = t-a
                            row = (i, u-j)
                            w = val * 3**a
                            left[i % 8] += w * actual.get(row, 0)
                            coeff = Fraction(target.get(row, 0)) * 3**i * Fraction(-3, 2)**(i//8)
                            right[i % 8] += w * pow(2*s, a//2, q) * residue(coeff, q)
                        self.assertEqual([v*28**(t//4) % q for v in left], [v % q for v in right])
                        inv = pow(28**(t//4), -1, q)
                        self.assertEqual([v % q for v in left], [v*inv % q for v in right])

    def test_sign_matters(self):
        q = 3**12
        c = -3 * root(12)
        self.assertNotEqual(scalar_rows(c, 6)[6] % q, scalar_rows(-c, 6)[6] % q)


if __name__ == "__main__":
    unittest.main()
