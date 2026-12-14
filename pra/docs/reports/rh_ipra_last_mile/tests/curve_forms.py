#!/usr/bin/env python3
"""Compare rescaled formal parameters with the two finite gap expansions."""

import unittest

if __package__:
    from .routed_forms import Polynomials
else:
    from routed_forms import Polynomials


def truncate(poly, d):
    # X belongs to the coefficient field. Only degrees in the z's count.
    return {key: value for key, value in poly.items() if sum(key[1:]) <= d}


class CurveForms(unittest.TestCase):
    def setUp(self):
        # X^3 - X - 1 has no root in F_3, so this is a field of order 27.
        f = self.field = Polynomials(3, 3, (1, 1, 0))
        x = f.x
        self.scale = x
        self.common = f.add((1, f.mul(x, x)), (1, f.one))
        for a in (self.scale, self.common):
            self.assertNotEqual(f.power(a, f.p), a)
        row = [f.one, f.add((1, x), (-1, f.one)), f.mul(x, x)]
        self.form = f.add(*[(1, f.mul(c, z)) for c, z in zip(row, f.z)])

    def direct(self, d, inert):
        f = self.field
        p = f.p
        q = p**2 if inert else p
        a = truncate(f.mul(self.scale, self.form), d)
        y = {}
        # Iterate the equation independently of the cutoff used by the gap sum.
        for _ in range(d + 1):
            rhs = truncate(f.add((1, a), (1, f.power(y, q))), d)
            if rhs == y:
                break
            y = rhs
        self.assertEqual(y, truncate(f.add((1, a), (1, f.power(y, q))), d))
        if inert:
            exponent = f.power(y, p + 1)
        else:
            exponent = f.add((1, f.mul(y, y)), (-pow(2, -1, p), f.mul(a, a)))
        return truncate(f.mul(self.common, exponent), d)

    def gaps(self, d, inert, *, scale_mode='full', power_common=False):
        f = self.field
        p = f.p
        t = next(k for k in range(d + 1) if d < p**k)
        terms = []
        for j in range(d):
            for i in range(t if inert else t + 1):
                e = 2 * i + 1 if inert else i
                degree = (p**e + 1) * p**j
                if degree > d:
                    break
                weight = 1
                if not inert:
                    weight = 2 if e else (1 if j else pow(2, -1, p))
                c = f.power(self.common, p**j) if power_common else self.common
                if scale_mode != 'omit':
                    k = degree if scale_mode == 'full' else p**e + 1
                    c = f.mul(c, f.power(self.scale, k))
                terms.append((weight, f.mul(c, f.power(self.form, degree))))
        return f.add(*terms)

    def test_degree_boundaries(self):
        # 12 includes the first shifted odd gap, 28 the next odd gap.
        for d in (0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 18, 27, 28, 36):
            for inert in (True, False):
                with self.subTest(degree=d, inert=inert):
                    self.assertEqual(self.direct(d, inert), self.gaps(d, inert))

    def test_half_differs_from_double(self):
        # Over F_3 the half-weight and the doubled weight coincide.
        # Use F_5[X]/(X²−2) to distinguish them in the ramified case.
        f = self.field = Polynomials(5, 2, (2, 0))
        self.form = f.add((1, f.z[0]), (1, f.mul(f.x, f.z[1])))
        self.scale = f.add((1, f.one), (1, f.x))
        self.common = f.x
        for d in (2, 6, 10, 26, 30):
            self.assertEqual(self.direct(d, False), self.gaps(d, False))

    def test_scale_is_required(self):
        for inert in (True, False):
            for mode in ('omit', 'unshifted'):
                self.assertNotEqual(self.direct(12, inert), self.gaps(12, inert, scale_mode=mode))

    def test_common_coefficient_stays_outside_frobenius(self):
        for inert in (True, False):
            self.assertNotEqual(self.direct(12, inert), self.gaps(12, inert, power_common=True))


if __name__ == "__main__":
    unittest.main()
