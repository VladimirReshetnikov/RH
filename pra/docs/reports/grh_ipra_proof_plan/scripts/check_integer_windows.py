"""Integer diagnostics for the report, with Python 3.9+ and no third-party modules.

Source conventions at RH 3beda4b3: Riemann/Hypotheses; GRH/Primes/
Progressions/WindowEndpoint; GRH/Contours/Rectangles/OneSidedReportScaleTerms;
GRH/Disk/Certificates/CountedGridResolutionTerm; GRH/Evaluators/Quartic/Taylor/
QuarticTaylorBudgets (binaryLength = ceil(log2), strictBinaryLength = 1+floor(log2)).
All tested products are positive. The power-of-two payments at growing q are
compared by their exact exponents. Run without Python's assertion opt-out (-O).
"""

from math import isqrt, lcm


def blog(x):
    assert x > 0
    return x.bit_length() - 1


def ceil_log2(x):
    assert x > 0
    return (x - 1).bit_length()


def monus(a, b):
    return max(a - b, 0)


def literal_excess(low, high, n, allowance):
    hi, lo = blog(high), 2 * blog(low)
    gap = monus(hi, lo) + monus(lo, hi)
    return monus(gap * gap, n * allowance * allowance)


def window_exponents(low, n, allowance):
    center = 2 * blog(low)
    radius = isqrt(n * allowance * allowance)
    return monus(center, radius), center + radius + 1


def exhaustive_tests():
    count = 0
    for low in range(1, 18):
        for n in (1, 2, 3, 4, 7, 10, 15):
            for allowance in range(7):
                left, right = window_exponents(low, n, allowance)
                lower, upper = 1 << left, 1 << right
                values = set(range(1, 100))
                values.update([max(1, lower - 1), lower, upper - 1, upper])
                budget = isqrt(n) * allowance
                for high in values:
                    passes = literal_excess(low, high, n, allowance) == 0
                    assert passes == (lower <= high < upper)
                    if 2 * high <= low * low * (1 << budget) and low * low <= high * (1 << budget):
                        assert passes
                    count += 1
    assert window_exponents(1, 9, 2) == (0, 7)
    assert literal_excess(4, 4, 4, 1) == 0     # gap=2, square exactly 4
    assert literal_excess(4, 2, 4, 1) == 5     # gap=3, square minus 4
    assert literal_excess(1, 1 << 7, 2, 5) == 0  # exact radius 7, sufficient radius 5
    print(f"Generic matrix/window comparisons passed: {count:,} (including both endpoints).")


def small_cyclotomic_examples():
    # For X-1 the only irreducible divisor is linear. For X²-1 there are
    # two distinct linear divisors at odd primes and one in characteristic 2.
    # Every positive prime-power index includes degree one.
    def products(x):
        first = lcm(*range(1, x + 1))
        second = first * first // (1 << blog(x))
        return first, second
    for n in (100, 137):
        for m, (low, high) in enumerate(zip(products(n), products(2 * n)), start=1):
            allowance = 4000 * (m + 1)**4 * (1 + blog(2 * n))**2
            left, right = window_exponents(low, n, allowance)
            assert left <= blog(high) < right     # never materialize 2^right
            assert literal_excess(low, high, n, allowance) == 0
            print(f"m={m} N={n} b(A(N))={blog(low)} b(A(2N))={blog(high)} excess=0")


def exact_resolution_log2(q, n, y):
    h = isqrt(y)
    if h * h != y:
        h += 1
    ell = 1 + blog(2 * n)
    j = h + 10 + 10**6 * (q + 20)**2 * (y + h + 1)**3
    majorant = 256 * (q + 1) * (j + 8 + 8)**2   # H=J+8, then (H+8)^2
    return 1 + ceil_log2(2 * majorant) * (13 + 11 * ceil_log2(128 * ell))


def mersenne_prime(e):
    assert e > 2 and all(e % d for d in range(2, isqrt(e) + 1))
    q = (1 << e) - 1
    residue = 4
    for _ in range(e - 2):
        residue = (residue * residue - 2) % q
    assert residue == 0     # Lucas-Lehmer criterion for prime e
    return q


def payment_tests():
    print("Necessary payment under P/T >= 2 and A/B <= 1:")
    print("e in q=2^e-1 | both range guards | c=q-2 | log2(4D_N²), log2(4D_2N²)")
    for e in (31, 61, 89, 127):
        q = mersenne_prime(e)
        n = q**8
        ell = 1 + blog(2 * n)
        eligible = n > 250000 * (q + 1)**6 and n > 361 * (q + 1)**7 * ell**4
        assert q <= isqrt(n) and eligible == (e >= 61)
        caps = [2 + 2 * exact_resolution_log2(q, n, y) for y in (n, 2*n)]
        assert q - 2 > max(caps)   # exponent of 2^c exceeds both right exponents
        print(f"{e:3} | {str(eligible):5} | {q - 2} | {caps[0]}, {caps[1]}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Rerun without -O to enable the diagnostic assertions.")
    exhaustive_tests()
    small_cyclotomic_examples()
    payment_tests()
