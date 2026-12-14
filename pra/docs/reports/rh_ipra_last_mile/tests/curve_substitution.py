#!/usr/bin/env python3
"""Transport one univariate twist witness to several bivariate linear forms."""

from fractions import Fraction
from math import factorial
import unittest

if __package__:
    from .curve_derivatives import split, substitute
    from .divided_theta import divided, residue
    from .lifted_twist import power, scalar_lift
    from .one_curve import multiply
else:
    from curve_derivatives import split, substitute
    from divided_theta import divided, residue
    from lifted_twist import power, scalar_lift
    from one_curve import multiply


def curve(p, d, x, a, h):
    """Multiply the two univariate factors before making any substitution."""
    q = p**(2*d)
    theta = divided(a, 0, d, q)[3]
    weights = [residue(Fraction(p**j, factorial(j)), q) for j in range(d+1)]
    core = [c * weights[j] * x**j % q for j, c in enumerate(theta)]
    gaussian = [0] * (d+1)
    for j in range(d//2+1):
        gaussian[2*j] = weights[j] * (h*x*x)**j % q
    return multiply(core, gaussian, q)


class CurveSubstitution(unittest.TestCase):
    def check(self, p, seed, g, x, h):
        d, a = 5, 7
        q = p**(2*d)
        one, zero = (1, 0), (0, 0)

        # u² = -1-u at 2 and u² = -1 at 3. At 5 use only the scalar part.
        b = -1 if p == 2 else 0

        def mul(c, e):
            r, s = c
            v, w = e
            return ((r*v - s*w) % q, (r*w + s*v + b*s*w) % q)

        z = power(seed, q**(2*d), mul, one)
        t = scalar_lift(g, p, q**(d+1))
        self.assertEqual(mul(power(z, p+1, mul, one), (t, 0)), one)
        m = p*p-1 if seed[1] else p-1
        roots = [power(z, j, mul, one) for j in range(max(d+1, m))]
        self.assertEqual(len({(r % p, s % p) for r, s in roots[:m]}), m)

        def product(f, other):
            out = [zero] * len(f)
            terms = [(j, e) for j, e in enumerate(other) if e != zero]
            for i, c in enumerate(f):
                if c == zero:
                    continue
                for j, e in terms:
                    if i+j >= len(out):
                        break
                    r, s = mul(c, e)
                    v, w = out[i+j]
                    out[i+j] = ((r+v) % q, (s+w) % q)
            return out

        def twist(y, block):
            scaled = [mul(c, roots[i // block]) for i, c in enumerate(y)]
            return power(scaled, t, product, [one] + [zero] * (len(y)-1))

        def dilate(w, block):
            return [mul(c, (p**(i // block), 0)) for i, c in enumerate(w)]

        # Divide Y by T(Y) in one variable with constant coefficient one.
        y = [(c, 0) for c in curve(p, d, x, a, h)]
        twisted = twist(y, 1)
        quotient, witness = [], []
        for i, (r, s) in enumerate(y):
            for j, c in enumerate(quotient):
                v, w = mul(c, twisted[i-j])
                r, s = (r-v) % q, (s-w) % q
            quotient.append((r, s))
            self.assertEqual((r % p**i, s % p**i), zero)
            witness.append((r // p**i, s // p**i))
        # Check the closed inverse used by jetQuotient against the triangular division.
        inverse = power(twisted, q**(d+1)-1, product, [one] + [zero] * d)
        self.assertEqual(product(inverse, y), quotient)
        self.assertEqual(product(twisted, dilate(witness, 1)), y)
        # Preserve all coefficients modulo p but break index-two divisibility.
        damaged = quotient.copy()
        r, s = damaged[2]
        damaged[2] = ((r+p) % q, s)
        self.assertNotEqual(damaged[2][0] % (p*p), 0)
        self.assertEqual(damaged[2][0] % p, r % p)

        block = (d+1)**2
        for form in ((1, -2), (-3, 1)):
            def evaluate(rows):
                return list(zip(*(substitute(col, form, q) for col in zip(*rows))))

            direct = split(p, d, x, form, a, h)[0]
            target = [(c, 0) for c in direct]
            self.assertEqual(evaluate(y), target)
            left = twist(target, block)
            right = dilate(evaluate(witness), block)
            self.assertEqual(left, evaluate(twisted))
            self.assertEqual(right, evaluate(quotient))
            self.assertEqual(product(left, right), target)
            if seed[1]:
                # Forgetting the extension coordinate loses the twist witness.
                self.assertNotEqual(product(left, [(c, 0) for c, _ in right]), target)

    def test_univariate_reduced_exponent(self):
        # Work in F_p. Compare evaluating the common polynomial with solving
        # the Frobenius equation anew on each packed linear form.
        for p, step in ((2, 2), (3, 1), (3, 2), (5, 1)):
            for d in (1, 2, p, p+1, p*step+2):
                q = p**step
                y = [0] * (d+1)
                i = 1
                while i <= d:
                    y[i] = 1
                    i *= q
                exponent = p+1 if step == 2 else 2

                def exp_series(series):
                    unit = [1] + [0] * (len(series)-1)
                    return power(series, exponent, lambda a, b: multiply(a, b, p), unit)

                e = exp_series(y)
                if step == 1 and d >= 2:
                    e[2] = e[2] * pow(2, -1, p) % p
                for form in ((1, 1), (1, -2)):
                    with self.subTest(p=p, step=step, d=d, form=form):
                        z = substitute([0, 1] + [0] * (d-1), form, p)
                        v = substitute(y, form, p)
                        unit = [1] + [0] * (len(z)-1)
                        tail = power(v, q, lambda a, b: multiply(a, b, p), unit)
                        self.assertEqual(v, [(a+b) % p for a, b in zip(z, tail)])
                        direct = exp_series(v)
                        if step == 1:
                            square = multiply(z, z, p)
                            direct = [(a-pow(2, -1, p)*b) % p for a, b in zip(direct, square)]
                        self.assertEqual(substitute(e, form, p), direct)

    def test_scalar_and_quadratic(self):
        cases = ((5, (2, 0), 4, 1, 1), (3, (1, 1), 2, 1, 3), (2, (0, 1), 1, 2, 1))
        for p, seed, g, x, h in cases:
            with self.subTest(p=p):
                self.check(p, seed, g, x, h)


if __name__ == "__main__":
    unittest.main()
