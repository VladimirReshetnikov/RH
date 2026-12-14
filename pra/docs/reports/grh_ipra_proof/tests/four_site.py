#!/usr/bin/env python3
"""Reproduce the Fourier obstruction and the four-site scalar read."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb
import unittest


P, D, DEGREE, SITES = 3, 8, 4, 5
Q = P**(2*DEGREE)
LABELS = range(1, SITES)
WORDS = tuple(combinations_with_replacement(LABELS, DEGREE))


def root(i):
    """w^i in the power basis of Z[w]/(1+w+w²+w³+w⁴)."""
    i %= SITES
    return (-1,)*4 if i == 4 else tuple(int(i == j) for j in range(4))


def rank(rows):
    """Rank over F_3 by column elimination on fresh vectors."""
    pivots = {}
    for row in rows:
        v = [x % P for x in row]
        for j in range(len(v)):
            x = v[j]
            if x == 0:
                continue
            if j in pivots:
                v = [(a-x*b) % P for a, b in zip(v, pivots[j])]
            else:
                pivots[j] = [a*pow(x, -1, P) % P for a in v]
                break
    return len(pivots)


def gamma(m):
    """(w+X)^m in the basis w^i X^j, reduced by X^8 = 3."""
    v = [0]*(4*D)
    for j in range(m+1):
        crossings, slot = divmod(j, D)
        for i, a in enumerate(root(m-j)):
            v[i+4*slot] += comb(m, j) * P**crossings * a
    return [x % Q for x in v]


def power_coordinates(basis, vector):
    """Solve in the power basis, using only pivots prime to 3."""
    a = [list(row)+[x] for row, x in zip(zip(*basis), vector)]
    for j in range(len(a)):
        pivot = next(i for i in range(j, len(a)) if a[i][j] % P)
        a[j], a[pivot] = a[pivot], a[j]
        inv = pow(a[j][j], -1, Q)
        a[j] = [x*inv % Q for x in a[j]]
        for i, row in enumerate(a):
            if i != j:
                a[i] = [(x-row[j]*y) % Q for x, y in zip(row, a[j])]
    return [row[-1] for row in a]


def multiply(a, b, relation):
    """Multiply modulo T^n = sum_j relation[j] T^j and modulo Q."""
    n = len(relation)
    c = [0]*(2*n-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for i in range(n-2, -1, -1):
        for j, r in enumerate(relation):
            c[i+j] += c[n+i]*r
    return [x % Q for x in c[:n]]


def contract(n):
    """Compute F_n = 5 sum_j L_j^n by ordered choices in the extension."""
    rows = defaultdict(lambda: [0]*4)
    for j in range(SITES):
        for indices in product(LABELS, repeat=n):
            row = rows[tuple(sorted(indices))]
            for i, x in enumerate(root(j*sum(indices))):
                row[i] += x
    return {w: tuple(Fraction(x, SITES**(n-1)) for x in v) for w, v in rows.items()}


def residue(x):
    return x.numerator*pow(x.denominator, -1, Q) % Q


class FourSite(unittest.TestCase):
    def test_first_visible_coordinate(self):
        # Check all 80 possible nonzero F_3-linear functionals on F_81.
        for functional in product(range(P), repeat=4):
            if not any(functional):
                continue

            def read(v):
                return sum(x*y for x, y in zip(v, functional))

            for j in range(1, SITES):
                rows = [[read(root(j*(P*u+v))) for v in LABELS] for u in LABELS]
                self.assertEqual(rank(rows), 4)

    def test_power_basis(self):
        # Invertibility modulo 3 suffices for invertibility modulo 3^8.
        n = 4*D
        basis = [gamma(i) for i in range(n)]
        self.assertEqual(rank(basis), n)
        relation = power_coordinates(basis, gamma(n))
        unit = [1]+[0]*(n-1)
        X = power_coordinates(basis, [0]*4+[1]+[0]*(n-5))
        self.assertNotEqual(gamma(D), [P]+[0]*(n-1))
        # Decode each power in the tower, including the first crossing.
        v = unit
        for j in range(D+1):
            value = [sum(x*y for x, y in zip(v, row)) % Q for row in zip(*basis)]
            expected = [0]*n
            expected[4*(j % D)] = P**(j//D)
            self.assertEqual(value, expected)
            v = multiply(v, X, relation)

    def test_fourier_order(self):
        # After summing, the coefficient matrix is a nonsymmetric permutation.
        # A sum of scalar fourth powers would give symmetric entries at u != v.
        f = contract(4)
        rows = [[residue(f[tuple(sorted((u, u, u, v)))][0]) % P
                 for v in LABELS] for u in LABELS]
        self.assertEqual(rows, [[int((P*u+v) % SITES == 0) for v in LABELS] for u in LABELS])
        self.assertEqual((rows[0][1], rows[1][0]), (1, 0))

    def test_scalar_read(self):
        f2, f4 = contract(2), contract(4)
        self.assertEqual(set(f4), set(WORDS))
        for row in (*f2.values(), *f4.values()):
            self.assertEqual(row[1:], (0, 0, 0))

        prefactor = Counter()
        for x, y in product(f2, repeat=2):
            prefactor[tuple(sorted(x+y))] += f2[x][0]*f2[y][0]/14
        route = Counter(tuple(sorted((u, u, u, -P*u % SITES))) for u in LABELS)
        hits = {}
        for word in WORDS:
            address = DEGREE*5**4 + sum(5**(i-1) for i in word)
            W, F, edge = prefactor[word], f4[word][0], route[word]
            G = W-F/12
            error = -(F-edge)/12
            self.assertNotEqual(error.denominator % P, 0)
            self.assertEqual(G, W+error-Fraction(edge, 4*P))
            packed = residue(P**4*W+P**3*(-Fraction(edge, 4)+P*error))
            # The coefficient sits at X^4. Multiply by X^28 in the tower.
            crossings, slot = divmod(DEGREE+(D-1)*DEGREE, D)
            self.assertEqual(slot, 0)
            scalar = packed*P**crossings % Q
            self.assertEqual(scalar, residue(P**8*G))
            self.assertEqual(scalar, residue(-P**7*Fraction(edge, 4)))
            if scalar:
                hits[address] = scalar
            if word == (1, 1, 1, 2):
                self.assertEqual((address, F, W, error, G, packed, scalar),
                                 (2508, Fraction(4, 25), 0, Fraction(7, 100),
                                  Fraction(-1, 75), 1836, 4374))
        self.assertEqual(len(WORDS), 35)
        self.assertEqual(len(hits), 4)
        self.assertEqual(set(hits.values()), {4374})


if __name__ == "__main__":
    unittest.main()
