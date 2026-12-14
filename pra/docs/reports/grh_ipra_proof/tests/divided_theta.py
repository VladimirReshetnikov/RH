#!/usr/bin/env python3
"""Check the divided-power theta recurrences against ordinary Taylor series.

These are formal scalar examples. In particular p = 2 exercises the
arithmetic at two, and a denominator p for b tests the weaker bound on
p*b used in the quadratic split.
"""

from fractions import Fraction
from math import comb, factorial
import unittest


def product(a, b, d):
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(d + 1)]


def ordinary(a, b, d):
    """Eliminate y, integrate g'' = b+x and expand exp(-g) over Q."""
    x = [Fraction(0), Fraction(0)]
    for n in range(d):
        square = sum(x[i] * x[n - i] for i in range(n + 1))
        # x'' = 2 + 6 x² + a² x
        x.append((2 * (n == 0) + 6 * square + a*a * x[n]) / ((n + 1) * (n + 2)))
    y = [((n + 1) * x[n + 1] - a * x[n]) / 2 for n in range(d + 1)]
    v = [Fraction(0)] + [(b * (n == 0) + x[n]) / (n + 1) for n in range(d)]
    neg_g = [Fraction(0)] + [-v[n] / (n + 1) for n in range(d)]
    theta = term = [Fraction(1)] + [Fraction(0)] * d
    for j in range(1, d // 2 + 1):
        term = [u / j for u in product(term, neg_g, d)]
        theta = [u + w for u, w in zip(theta, term)]
    return x[:d + 1], y, v, theta


def divided(a, b, d, q):
    """Compute n! times each coefficient in Z/qZ without division."""
    x, y, v, theta = [0], [0], [0], [1]
    for n in range(d):
        def convolution(f, g):
            return sum(comb(n, i) * f[i] * g[n - i] for i in range(n + 1))

        x.append((2 * y[n] + a * x[n]) % q)
        y.append(((n == 0) + 3 * convolution(x, x) - a * y[n]) % q)
        v.append((b * (n == 0) + x[n]) % q)
        theta.append(-convolution(theta, v) % q)
    return x, y, v, theta


def residue(z, q):
    return z.numerator * pow(z.denominator, -1, q) % q


class DividedTheta(unittest.TestCase):
    def test_all_four_series(self):
        d = 18
        for p in (2, 3, 5, 7):
            q = p**(2 * d)
            for a, b in ((-3, Fraction(5, 11)), (4, Fraction(-1))):
                with self.subTest(p=p, a=a, b=b):
                    tables = divided(a, residue(b, q), d, q)
                    for terms, table in zip(ordinary(a, b, d), tables):
                        expected = [residue(factorial(n) * z, q) for n, z in enumerate(terms)]
                        self.assertEqual(table, expected)

    def test_quadratic_split(self):
        d, a = 18, -3
        for p in (2, 3, 5, 7):
            q = p**(2 * d)
            b = Fraction(-1, 11 if p == 2 else 11 * p)
            # Separate exp(-b z²/2) before reducing the remaining recurrence.
            h = residue(-p * b / 2, q)
            weight = [residue(Fraction(p**n, factorial(n)), q) for n in range(d + 1)]
            core = [w * t % q for w, t in zip(weight, divided(a, 0, d, q)[3])]
            gaussian = [0] * (d + 1)
            for j in range(d // 2 + 1):
                gaussian[2*j] = weight[j] * pow(h, j, q) % q
            expected = [residue(p**n * z, q) for n, z in enumerate(ordinary(a, b, d)[3])]
            self.assertEqual([z % q for z in product(core, gaussian, d)], expected)

    def test_prefactor_recovery(self):
        # Work with X = 1 and Z = 2z. Construct the correction independently
        # over Q so that theta(2z) = W(z) exp(A(z)/p).
        for p in (3, 5, 7):
            d, a, b = 2*p - 1, -3, Fraction(-1, 11*p)
            q = p**(2*d)
            _, _, v, theta = ordinary(a, b, d)
            w = [1, 0, 3, -2] + [0] * (d - 3)
            u = [0] + w[1:]
            correction = [Fraction(0)] + [
                -p * 2**n * v[n-1] / n for n in range(1, d+1)]
            term = w[:1] + [0] * d
            for j in range(1, d//2+1):
                term = product(term, u, d)
                correction = [x + Fraction((-1)**j * p * y, j)
                              for x, y in zip(correction, term)]
            table = [residue(x, q) for x in correction]
            source = [residue((2*p)**n * c, q) for n, c in enumerate(theta)]

            def exp_table(coeffs):
                power = [1] + [0] * d
                total = power.copy()
                for j in range(1, d//2+1):
                    power = [x % q for x in product(power, coeffs, d)]
                    for n in range(2*j, d+1):
                        weight = residue(Fraction(p**(n-j), factorial(j)), q)
                        total[n] = (total[n] + weight * power[n]) % q
                return total

            def recover(coeffs):
                inverse = exp_table([-x for x in coeffs])
                return [x % q for x in product(source, inverse, d)]

            recovered = recover(table)
            self.assertEqual(recovered, [x * p**n % q for n, x in enumerate(w)])
            self.assertEqual(source, [x % q for x in product(recovered, exp_table(table), d)])
            table[2] += 1
            self.assertNotEqual(recover(table)[2] % (p*p), 0)

if __name__ == "__main__":
    unittest.main()
