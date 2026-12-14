#!/usr/bin/env python3
"""Check the split curve and inverse correction on packed bivariate forms."""

from fractions import Fraction
from math import comb, factorial
import unittest

if __package__:
    from .divided_theta import divided, ordinary, residue
    from .one_curve import multiply
else:
    from divided_theta import divided, ordinary, residue
    from one_curve import multiply


def substitute(rows, form, q):
    """Expand a univariate series at B = u x + v y by the binomial theorem."""
    u, v = form
    n = len(rows)
    tape = [0] * n**3
    for j, value in enumerate(rows):
        for i in range(j + 1):
            index = j*n*n + i + n*(j-i)
            tape[index] = value * comb(j, i) * u**i * v**(j-i) % q
    return tape


def exponential(p, d, x, arg):
    """Clear exp(X^(p+1) A / p) degree by degree, assuming A starts in degree 2."""
    q, block = p**(2*d), (d+1)**2
    power = [1] + [0] * (len(arg) - 1)
    out = power.copy()
    for r in range(1, d//2 + 1):
        power = multiply(power, arg, q)
        for i, value in enumerate(power):
            if value:
                j = i // block
                weight = Fraction(p**(j-r) * x**((p+1)*r), factorial(r))
                out[i] = (out[i] + value * residue(weight, q)) % q
    return out


def delta(tape, d, q):
    block = (d+1)**2
    return [(i // block) * c % q for i, c in enumerate(tape)]


def project(tape, p, d, m):
    block = (d+1)**2
    return [c if (i // block) % m == (p+1) % m else 0 for i, c in enumerate(tape)]


def split(p, d, x, form, a, h):
    """Construct Y and its Euler multiplier using the divided recurrence at b = 0."""
    q = p**(2*d)
    z = substitute([0, x] + [0] * (d-1), form, q)
    _, _, velocity, theta = divided(a, 0, d, q)
    weights = [residue(Fraction((p*x)**j, factorial(j)), q) for j in range(d+1)]
    core = substitute([w*c for w, c in zip(weights, theta)], form, q)
    v = substitute([w*c for w, c in zip(weights, velocity)], form, q)
    quadratic = [h*c for c in multiply(z, z, q)]
    y = multiply(core, exponential(p, d, 1, quadratic), q)
    slope = [(2*p*b - p*c) % q for b, c in zip(quadratic, multiply(z, v, q))]
    return y, slope


class CurveDerivatives(unittest.TestCase):
    def check(self, p, d, x, form):
        a, h = 7, -1
        q = p**(2*d)

        def evaluate(rows):
            return substitute(rows, form, q)

        y, slope = split(p, d, x, form, a, h)
        self.assertEqual(delta(y, d, q), multiply(y, slope, q))

        # Compute the unsplit series over Q. Select rows before substituting B.
        _, _, v0, t0 = ordinary(a, Fraction(-2*h, p), d)
        self.assertEqual(y, evaluate([residue((p*x)**j * c, q) for j, c in enumerate(t0)]))
        rows = [0] + [residue(-(p*x)**j * v0[j-1], q) for j in range(1, d+1)]
        self.assertEqual(slope, evaluate(rows))
        for m in (p-1, p*p-1):
            selected = [c if (j-p-1) % m == 0 else 0 for j, c in enumerate(rows)]
            self.assertEqual(project(slope, p, d, m), evaluate(selected))

        # Test arbitrary correction rows, including nonzero terms beyond degree two.
        coeffs = [0, 0] + [(-1)**j * (j-1) for j in range(2, d+1)]
        arg = evaluate(coeffs)
        inverse = exponential(p, d, x, [-c for c in arg])
        deriv = evaluate([p * j * p**max(j-2, 0) * x**(p+1) * c
                          for j, c in enumerate(coeffs)])
        self.assertEqual(delta(inverse, d, q), multiply(inverse, [-c for c in deriv], q))
        self.assertEqual(multiply(inverse, exponential(p, d, x, arg), q),
                         [1] + [0] * (len(arg) - 1))

    def test_linear_forms(self):
        for p in (2, 3, 5):
            for d in (1, p, 2*p, 2*p+2):
                for x, form in ((p+1, (1, -2)), (p, (-3, 1)), (1, (0, 0))):
                    with self.subTest(p=p, d=d, x=x, form=form):
                        self.check(p, d, x, form)

    def test_projected_inverse_needs_more_than_mod_p(self):
        # At p = 3 only degree four is selected modulo eight through degree six.
        # V_3 = 1/3, so the exact correction is A = -B^4/4.
        p, d, x, form = 3, 6, 2, (1, -2)
        q = p**(2*d)
        _, slope = split(p, d, x, form, 7, -1)
        negative_slope = [-c for c in project(slope, p, d, p*p-1)]

        def error(coeff):
            arg = substitute([0, 0, 0, 0, -coeff, 0, 0], form, q)
            inverse = exponential(p, d, x, arg)
            expected = multiply(inverse, negative_slope, q)
            return [(u - v) % q for u, v in zip(delta(inverse, d, q), expected)]

        a = -pow(4, -1, q)
        self.assertFalse(any(error(a)))
        perturbed = error(a+p)
        self.assertTrue(any(perturbed))
        self.assertTrue(all(c % p == 0 for c in perturbed))


if __name__ == "__main__":
    unittest.main()
