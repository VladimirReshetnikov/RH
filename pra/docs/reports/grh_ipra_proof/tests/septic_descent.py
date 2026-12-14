#!/usr/bin/env python3
"""Exact and finite-ring checks of a degree-seven map on a different marked cubic.

All symbolic coefficients belong to Q[alpha]/(alpha^2+7). The tests check
the polynomial identities directly, including their signs and normalization.
No division by alpha enters the formulas for the new map.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import comb
import unittest


@dataclass(frozen=True)
class Quad:
    """A + B alpha with alpha^2 = -7."""

    a: Fraction
    b: Fraction = Fraction(0)

    def __add__(self, other):
        t = quad(other)
        return Quad(self.a + t.a, self.b + t.b)

    __radd__ = __add__

    def __neg__(self):
        return Quad(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        t = quad(other)
        return Quad(self.a * t.a - 7 * self.b * t.b, self.a * t.b + self.b * t.a)

    __rmul__ = __mul__

    def norm(self):
        return self.a * self.a + 7 * self.b * self.b

    def __truediv__(self, other):
        t = quad(other)
        return self * Quad(Fraction(t.a, t.norm()), Fraction(-t.b, t.norm()))

    def __pow__(self, n):
        assert n >= 0
        z = quad(1)
        for _ in range(n):
            z *= self
        return z

    def mod(self, q):
        def reduce(c):
            return c.numerator * pow(c.denominator, -1, q) % q
        return Quad(reduce(self.a), reduce(self.b))

    def residue(self):
        """Reduction modulo alpha in the integral quadratic order at 7."""
        reduced = self.mod(7)
        return reduced.a


def quad(x):
    return x if isinstance(x, Quad) else Quad(Fraction(x))


alpha = Quad(0, 1)
r = (1 + 3 * alpha) / 8
u = (3 + alpha) / 8
lam = (1 + alpha) / 2
a2 = (15 + 3 * alpha) / 2
e = alpha + 7
A0 = (1 - alpha) / 4


def trim(f):
    f = list(map(quad, f))
    while len(f) > 1 and f[-1] == quad(0):
        f.pop()
    return f


def add(*terms):
    out = [quad(0)] * max(map(len, terms))
    for term in terms:
        for j, c in enumerate(term):
            out[j] += c
    return trim(out)


def mul(*terms):
    out = [quad(1)]
    for term in terms:
        prod = [quad(0)] * (len(out) + len(term) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(term):
                prod[i+j] += a * b
        out = prod
    return trim(out)


def scale(c, f):
    return mul([c], f)


def diff(f):
    return trim([j * f[j] for j in range(1, len(f))] or [0])


def compose(f, g):
    out = [quad(0)]
    for c in reversed(f):
        out = add([c], mul(out, g))
    return out


def descended_map():
    """Translate at r and rescale the signed cubic x - x^3 + (3 alpha/4) x^2."""
    signed_a = [0, -7, -14*alpha, 77, 30*alpha, -42, -4*alpha, 1]
    signed_p = [1, 2*alpha, -7, -alpha]
    signed_c = [alpha, -28, -47*alpha, 316, 201*alpha, -668, -267*alpha,
                668, 201*alpha, -316, -47*alpha, 28, alpha]
    t = [r, u]
    a = compose(signed_a, t)
    p = compose(signed_p, t)
    b = mul(p, p)
    c = compose(signed_c, t)
    denom = p[0]
    assert denom.residue() != 0
    return (scale(quad(1)/(u*b[0]), add(a, scale(-r, b))),
            scale(quad(1)/b[0], b), scale(quad(1)/(b[0]**2), c),
            scale(quad(1)/denom, p))


def integral_map():
    """Direct row formulas with w^2 + 2 = w, avoiding scalar denominators."""
    w = lam
    b = trim([1, 2*w+6, 11*w+5, 18*w-16, 14*w-21, -14, -7])
    c = [2*w-1, 8*w-4, 19*w+36, 120*w+172, 312*w+309, 412*w+304, 369*w+302]
    p = trim([1, w+3, 2*w-1, 2*w-1])
    return trim([0] + b[::-1]), b, trim(c + c[-2::-1]), p


def lift_a(q):
    """Newton lift of a^2=(15+3 alpha)/2, starting at a = 2 modulo alpha."""
    a = quad(2)
    for _ in range(20):
        if (a*a - a2).mod(q) == quad(0):
            return a
        a = ((a + a2/a)/2).mod(q)
    raise ArithmeticError("insufficient Newton steps")


def curve_rows(a, d, q):
    x, y = [quad(0)], [quad(0)]
    for j in range(d):
        square = sum(comb(j, k)*x[k]*x[j-k] for k in range(j+1))
        x.append((2*y[j] + a*x[j]).mod(q))
        y.append(((1 if j == 0 else 0) + 3*square - a*y[j]).mod(q))
    return x, y


def divided_product(f, g, q):
    """Multiply two exponential generating functions through their common length."""
    return [sum(comb(j, i)*f[i]*g[j-i] for i in range(j+1)).mod(q)
            for j in range(min(len(f), len(g)))]


def evaluate_on_curve(f, x, q):
    z = [quad(0)]*len(x)
    for c in reversed(f):
        z = divided_product(z, x, q)
        z[0] = (z[0] + c).mod(q)
    return z


class SepticDescent(unittest.TestCase):
    def test_change_of_chart(self):
        self.assertEqual(alpha**2, quad(-7))
        self.assertEqual(lam**2+2, lam)
        self.assertEqual(2*lam-1, alpha)
        self.assertEqual(a2, 6+3*lam)
        self.assertEqual(e, 6+2*lam)
        self.assertEqual(descended_map(), integral_map())
        self.assertEqual(4*u**2, r)
        self.assertEqual(lam**2*u, quad(-1))
        self.assertEqual(a2**2, (81 + 45*alpha)/2)
        self.assertEqual(e, lam**2 * (4*alpha - 14*r))
        self.assertEqual(e, -4*(-alpha)*A0)
        signed = [0, 1, 3*alpha/4, -1]
        self.assertEqual(scale(lam**2/(u**2), compose(signed, [r, u])),
                         trim([0, 1, a2/4, 1]))
        # j = (a^4-48)^3/(a^4-64), with unit denominator.
        t = a2**2
        self.assertEqual((t-48)**3, -3375*(t-64))
        self.assertNotEqual((t - 64).residue(), 0)

    def test_mark_change(self):
        # The rational involution F(X)=N(X)/D(X) exchanges the marks 0 and r.
        # Twice the signed logarithmic derivative is computed using (X')²=4 W(X).
        t = (-1+3*alpha)/8
        W = trim([0, 1, 3*alpha/4, -1])
        x = trim([0, 1])
        d = trim([-t, 1])
        n = add(scale(t, d), [t*(t-r)])
        self.assertEqual(n[0]/d[0], r)
        j = add(mul(diff(n), d), scale(-1, mul(n, diff(d))))
        self.assertEqual(mul(W, j, j),
                         mul(d, add(mul(n, d, d), scale(3*alpha/4, mul(n, n, d)),
                                    scale(-1, mul(n, n, n)))))
        # (1/2)(log(1-X/t))'' = F(X)-X.
        self.assertEqual(add(mul(diff(W), d), scale(-2, W)),
                         mul(d, add(n, scale(-1, mul(x, d)))))
        self.assertEqual(scale(-quad(1)/t, add(n, scale(-t, d))), trim([r-t]))
        self.assertEqual(u*e/14, r-2*alpha/7)

    def test_polynomial_certificate(self):
        # Test the two motion identities and the second logarithmic derivative
        # on the final positive-sign model, independently of their derivation.
        a, b, c, p = descended_map()
        h, k = [0, 4, a2, 4], [2, a2, 6]
        self.assertEqual([a[0], b[0], c[0], p[0]], [quad(0), quad(1), alpha, quad(1)])
        self.assertEqual(b, mul(p, p))
        self.assertEqual(add(mul(b, diff(a)), scale(-1, mul(a, diff(b)))), scale(alpha, c))
        velocity = add(mul(add(mul(b, diff(c)), scale(-2, mul(c, diff(b)))), h),
                       mul(c, b, k))
        target = scale(alpha, mul(b, add(scale(2, mul(b, b)), scale(6, mul(a, a)),
                                          scale(a2, mul(a, b)))))
        self.assertEqual(velocity, target)
        theta = add(mul(h, add(mul(diff(diff(p)), p), scale(-1, mul(diff(p), diff(p))))),
                    mul(k, diff(p), p))
        self.assertEqual(theta, add(mul([e, 7], b), scale(7, a)))

    def test_frobenius(self):
        a, b, c, p = descended_map()
        def reduce(f):
            return trim([z.residue() for z in f])
        self.assertEqual(reduce(a), trim([0]*7 + [1]))
        self.assertEqual(reduce(b), trim([1]))
        self.assertEqual(reduce(p), trim([1]))
        # C mod alpha must equal (x + x^2 + x^3)^3 for w^2=x+x^2+x^3.
        cubic = [0, 1, 1, 1]
        self.assertEqual(reduce(c), reduce(mul(cubic, cubic, cubic)))

    def test_quadratic_iteration(self):
        # Compare the explicit 2k steps from the Lean lift with Newton's root.
        rho = -alpha
        for k in (1, 2, 3, 4, 16, 64):
            q = 7**k
            b = ((3 + rho) / 32).mod(q)
            v = quad(0)
            for _ in range(2 * k):
                v = (b + rho * v**2).mod(q)
            self.assertEqual((b + rho * v**2).mod(q), v)
            a = (2 - 4 * rho * v).mod(q)
            self.assertEqual(a, lift_a(q))
            self.assertEqual(a.residue(), 2)
            self.assertEqual((a**2 - a2).mod(q), quad(0))

    def test_finite_packets(self):
        for precision in (2, 4, 16, 64):
            q = 7**precision
            a = lift_a(q)
            self.assertEqual(a.residue(), 2)
            self.assertEqual((a*a - a2).mod(q), quad(0))
            x, y = curve_rows(a, 16, q)
            self.assertEqual(x[6], (225+45*alpha).mod(q))
            self.assertEqual(x[6].residue(), (4*A0).residue())
            # rho = -alpha. Check rho*y_7 + 7 belongs to 7 rho.
            error = 7-alpha*y[7]
            self.assertEqual(error.a % 49, 0)
            self.assertEqual(error.b % 7, 0)
            # Verify x(alpha z) and the transformed velocity independently
            # by divided-power expansion, without dividing by 7 or a factorial.
            ax, bx, cx, _ = (evaluate_on_curve(f, x, q) for f in integral_map())
            rescale = [alpha**j for j in range(len(x))]
            x_alpha = [rj*xj for rj, xj in zip(rescale, x)]
            v = [(2*yj + a*xj).mod(q) for xj, yj in zip(x, y)]
            v_alpha = [rj*vj for rj, vj in zip(rescale, v)]
            self.assertEqual(divided_product(x_alpha, bx, q), ax)
            self.assertEqual(divided_product(v_alpha, divided_product(bx, bx, q), q),
                             divided_product(v, cx, q))


if __name__ == "__main__":
    unittest.main()
