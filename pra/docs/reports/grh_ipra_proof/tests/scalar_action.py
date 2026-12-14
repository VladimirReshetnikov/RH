#!/usr/bin/env python3
"""Check the polynomial for integer multiplication on the translated cubic."""

import unittest

if __package__:
    from .divided_theta import ordinary, product, residue
    from .sparse_substitution import compose_exact, evaluate, inverse_exact
    from .translated_cubic import iterate
else:
    from divided_theta import ordinary, product, residue
    from sparse_substitution import compose_exact, evaluate, inverse_exact
    from translated_cubic import iterate


def multiple(a, d, q, m):
    """Use the same denominator exponent and truncation as the finite program."""
    assert d >= 1 and m >= 1
    one = [1] + [0]*d
    x = list(iterate(a, d, q))[-1]
    y = [0, 1] + [0]*(d-1)

    def mul(f, g):
        return [v % q for v in product(f, g, d)]

    def add(*rows):
        return [sum(col) % q for col in zip(*rows)]

    def scale(c, f):
        return [c*v % q for v in f]

    def inverse(L):
        e = q**(d+1)-1
        v, t = one, L
        while e:
            if e & 1:
                v = mul(v, t)
            t = mul(t, t)
            e //= 2
        assert mul(v, L) == one
        return v

    z, w = x, y
    for _ in range(m-1):
        t, u, v = mul(x, z), mul(y, w), add(mul(x, w), mul(z, y))
        L = add(one, scale(-1, t))
        inv = inverse(L)
        square = mul(inv, inv)
        P = add(mul(add(one, t), add(x, z)), scale(2, u), scale(a, v), scale(a*a, t))
        Q = add(mul(L, add(mul(add(one, t), add(y, w)), scale(-a, u))),
                mul(add(mul(add(scale(3, one), t), add(x, z)), scale(a*a, t)),
                    add(v, scale(a, t))))
        z, w = mul(square, P), mul(mul(square, inv), Q)
    return z, w


class ScalarAction(unittest.TestCase):
    def test_rational_and_cleared(self):
        d = 11
        for a in (-3, 0, 4):
            x, y = ordinary(a, 0, d)[:2]
            inv = inverse_exact(y)
            for p in (2, 3, 5):
                q = p**(2*d)
                t = [residue(c * p**i, q) for i, c in enumerate(y)]
                for m in (1, 2, p, p+1):
                    with self.subTest(p=p, a=a, m=m):
                        for row, image in zip((x, y), multiple(a, d, q, m)):
                            scaled = [c * m**i for i, c in enumerate(row)]
                            outer = compose_exact(scaled, inv)
                            self.assertTrue(all(c.denominator == 1 for c in outer))
                            self.assertEqual(image, [residue(c, q) for c in outer])
                            self.assertEqual(evaluate(image, t, q),
                                             [residue(c * p**i, q) for i, c in enumerate(scaled)])

    def test_lifted_generator(self):
        # At p=3 and k=2, the lift of 2 is 2^3 = 8, congruent to -1.
        # Negation of the translated parameter sends (x,y) to (x,-y-ax).
        p, k, d = 3, 2, 9
        q, m = p**k, 2**(p**(k-1))
        for a in (0, 3):
            x = list(iterate(a, d, q))[-1]
            y = [0, 1] + [0]*(d-1)
            image = multiple(a, d, q, m)
            self.assertEqual(image[0], x)
            negative = [(-v-a*u) % q for u, v in zip(x, y)]
            # The lifts 8 and -1 give different outer polynomials.
            self.assertEqual(image[1][:-1], negative[:-1])
            self.assertEqual((image[1][-1] - negative[-1]) % q, 6)
            raw_y = ordinary(a, 0, d)[1]
            t = [residue(c * p**i, q) for i, c in enumerate(raw_y)]
            self.assertEqual(evaluate(image[1], t, q), evaluate(negative, t, q))
            self.assertEqual(evaluate(image[1], t, q), [(-1)**i * c % q for i, c in enumerate(t)])

    def test_first_survivor(self):
        for p, a, degree in ((3, 0, 9), (3, 3, 9), (3, 1, 3), (5, 0, 5), (7, 0, 49)):
            with self.subTest(p=p, a=a):
                f = multiple(a, p*p, p, p)[1]
                self.assertEqual(next(i for i, v in enumerate(f) if v), degree)
                if degree == p*p:
                    self.assertEqual(f[degree], p-1)


if __name__ == "__main__":
    unittest.main()
