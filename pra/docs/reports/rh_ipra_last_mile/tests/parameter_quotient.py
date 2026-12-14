#!/usr/bin/env python3
"""Independent checks of the parameter quotient in the two binomial examples."""

from itertools import product
from random import Random
import unittest


def multiply(a, b, modulus, degree, root):
    """Convolve over the integers and then impose X^degree = root."""
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    for i in range(len(c) - 1, degree - 1, -1):
        c[i - degree] += root * c[i]
    return tuple(x % modulus for x in c[:degree])


def project(a, p, width):
    return tuple(x % p for x in a[:width])


def quotient(a, b, p, modulus, width, sign):
    """Lift the p-part by the inverse unit, then lower the remaining powers."""
    d = len(a)
    diff = [(x - y) % modulus for x, y in zip(a, b)]
    if any(project(diff, p, width)):
        raise ValueError("different images")
    out = [0] * d
    for i, x in enumerate(diff):
        h, tail = divmod(x, p)
        if i < width:
            out[d - width + i] += sign * h
        else:
            out[i - width] += p * h + tail
    return tuple(x % modulus for x in out)


class ParameterQuotient(unittest.TestCase):
    def check_lift(self, a, b, p, modulus, width, sign):
        e = quotient(a, b, p, modulus, width, sign)
        power = (0,) * width + (1,)
        diff = multiply(power, e, modulus, len(a), sign * p)
        self.assertEqual(diff, tuple((x - y) % modulus for x, y in zip(a, b)))
        return e

    def test_image_and_kernel(self):
        for p, q, d in [(2, 4, 3), (2, 8, 3), (3, 6, 3), (3, 9, 3)]:
            vectors = list(product(range(q), repeat=d))
            for width, sign in product(range(1, d + 1), (1, -1)):
                power = (0,) * width + (1,)
                image = {multiply(power, e, q, d, sign * p) for e in vectors}
                kernel = {v for v in vectors if not any(project(v, p, width))}
                self.assertEqual(image, kernel)
                for v in kernel:
                    self.check_lift(v, (0,) * d, p, q, width, sign)
                with self.assertRaises(ValueError):
                    quotient((1,) * d, (0,) * d, p, q, width, sign)

    def test_precision(self):
        rng = Random(7600)
        for p, sign in [(3, 1), (5, 1), (7, -1), (23, -1)]:
            d = p * p - 1 if sign == 1 else 2 * (p - 1)
            width = d if sign == 1 else p - 1
            for degree in range(1, 4):
                q = p ** (2 * degree)
                for _ in range(30):
                    a, b = [tuple(rng.randrange(5 * q) for _ in range(d)) for _ in range(2)]
                    self.assertEqual(
                        project(multiply(a, b, q, d, sign * p), p, width),
                        multiply(project(a, p, width), project(b, p, width), p, width, 0),
                    )
                    c = tuple(x - x % p + y % p if i < width else x
                              for i, (x, y) in enumerate(zip(a, b)))
                    self.check_lift(c, b, p, q, width, sign)

    def test_ramified_sign_and_zero_divisor(self):
        # X^12 = -7, so X^6 (2 - X^6) = 7 + 2 X^6.
        a = (7,) + (0,) * 5 + (2,) + (0,) * 5
        e = self.check_lift(a, (0,) * 12, 7, 49, 6, -1)
        self.assertEqual(e, (2,) + (0,) * 5 + (48,) + (0,) * 5)
        # A zero product does not determine a unique quotient.
        self.assertEqual(multiply((0,) * 6 + (1,), (0,) * 6 + (7,) + (0,) * 5,
                                  49, 12, -7), (0,) * 12)


if __name__ == "__main__":
    unittest.main()
