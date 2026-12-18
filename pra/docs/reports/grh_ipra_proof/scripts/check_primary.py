"""Exhaust the small primary matrix examples in the single-place packet note.

Run with python3 check_primary.py. Only the standard library is needed.
"""

from collections import Counter
from itertools import product
from math import prod


def divides(coefficients, divisor, p):
    """Polynomials are stored constant coefficient first. The divisor is monic."""
    remainder = list(coefficients)
    for i in range(len(remainder) - 1, len(divisor) - 2, -1):
        leading = remainder[i]
        for j, entry in enumerate(reversed(divisor)):
            remainder[i - j] = (remainder[i - j] - leading * entry) % p
    return not any(remainder)


def irreducibles(p, degree):
    """Monic irreducibles over the prime field, excluding X."""
    factors = [f for i in range(1, degree // 2 + 1) for f in irreducibles(p, i)]
    for lower in product(range(p), repeat=degree):
        polynomial = lower + (1,)
        if lower[0] and not any(divides(polynomial, f, p) for f in factors):
            yield polynomial


def rank(matrix, n, p):
    """Modular elimination on a row-major square matrix."""
    a = list(matrix)
    r = 0
    for j in range(n):
        i = next((i for i in range(r, n) if a[i*n + j]), None)
        if i is None:
            continue
        a[i*n:i*n+n], a[r*n:r*n+n] = a[r*n:r*n+n], a[i*n:i*n+n]
        inverse = pow(a[r*n + j], -1, p)
        for i in range(r + 1, n):
            factor = inverse * a[i*n + j] % p
            for k in range(j, n):
                a[i*n + k] = (a[i*n + k] - factor * a[r*n + k]) % p
        r += 1
    return r


def multiply(a, b, n, p):
    return tuple(sum(x*y for x, y in zip(a[i*n:i*n+n], b[j::n])) % p
                 for i in range(n) for j in range(n))


def split_keys(g, n):
    """Each block triangular matrix contributes once for each possible split."""
    for s in range(1, n):
        if any(g[i*n+j] for i in range(s, n) for j in range(s)):
            continue
        first = tuple(g[i*n+j] for i in range(s) for j in range(s))
        last = tuple(g[i*n+j] for i in range(s, n) for j in range(s, n))
        yield s, first, last


def check(p, n):
    order = prod(p**n - p**i for i in range(n))
    polynomials = [f for d in range(1, n + 1) if n % d == 0 for f in irreducibles(p, d)]
    identity = tuple(int(i == j) for i in range(n) for j in range(n))
    norms = Counter()
    blocks = Counter()
    seen = 0
    for g in product(range(p), repeat=n*n):
        if rank(g, n, p) < n:
            continue
        seen += 1
        powers = [identity, g]
        for _ in range(2, n + 1):
            powers.append(multiply(g, powers[-1], n, p))
        for f in polynomials:
            d = len(f) - 1
            h = tuple(sum(x*y for x, y in zip(f, entries)) % p
                      for entries in zip(*powers[:d+1]))
            nullity = n - rank(h, n, p)
            if not nullity:
                continue
            if nullity % d:
                raise ArithmeticError((p, n, f, g, nullity))
            # A primary matrix has P(g)^(n/d) = 0 by Cayley-Hamilton.
            power = h
            for _ in range(1, n // d):
                power = multiply(power, h, n, p)
            if any(power):
                continue
            b = nullity // d
            value = prod(1 - p**(d*i) for i in range(1, b))
            norms[f] += value**2
            for key in split_keys(g, n):
                blocks[f, key] += value
            # Primary supports are disjoint for distinct irreducibles.
            break
    if seen != order:
        raise ArithmeticError((p, n, seen, order))
    for f in polynomials:
        d = len(f) - 1
        if norms[f] * (p**n - 1) != order * (n // d):
            raise ArithmeticError((p, n, f, norms[f]))
    for key, total in blocks.items():
        if total:
            raise ArithmeticError((p, n, key, total))
    print(f"p={p} n={n} group order={order} primary norms={len(polynomials)} "
          f"nonempty block sums={len(blocks)}")
    return len(polynomials), len(blocks)


if __name__ == "__main__":
    cases = [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]
    totals = list(zip(*(check(p, n) for p, n in cases)))
    print(f"Verified {sum(totals[0])} primary norms and {sum(totals[1])} block cancellations.")
