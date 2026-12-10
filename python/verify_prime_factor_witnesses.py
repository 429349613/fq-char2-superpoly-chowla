"""Exact finite checks for the two-axis witness moment over F_2[T]."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product


def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


@cache
def primes(deg):
    return tuple(p for p in range(1 << deg, 2 << deg)
                 if all(rem(p, divisor) for divisor in range(2, 2 << (deg // 2))))


def odd_part(f):
    result, power = 0, 1
    while f:
        if f & 2:
            result ^= power
        f >>= 2
        power <<= 1
    return result


def axis(pi, f):
    return odd_part(mul(pi, f))


def bit_rank(vecs):
    pivots = {}
    for v in vecs:
        while v:
            bit = v.bit_length() - 1
            if bit in pivots:
                v ^= pivots[bit]
            else:
                pivots[bit] = v
                break
    return len(pivots)


def uniformity_check():
    n, marker_degrees = 36, (4, 5)
    axes = primes(3)
    assert len(axes) == 2
    tuples = list(product(*(primes(t) for t in marker_degrees)))
    offsets = (0, 4, 9, 13)
    counts = Counter()
    for left, right in product(tuples, repeat=2):
        columns = []
        for ell in range(n):
            a0, a1 = (axis(pi, 1 << ell) for pi in axes)
            values = [rem(a0, left[0]), rem(a0, left[1]),
                      rem(a1, right[0]), rem(a1, right[1])]
            columns.append(sum(v << s for v, s in zip(values, offsets)))
        assert bit_rank(columns) == 18, (axes, left, right)
        counts[sum(p == q for p, q in zip(left, right))] += 1
    print("CRT matrix rank 18 for all", sum(counts.values()),
          "four-marker tuples; by shared factors", sorted(counts.items()))


def exact_moment_check():
    n, t1, t2 = 20, 2, 3
    shift = 0b101  # T²+1. The moment identity does not require distinct shifts.
    # Axes T and T+1 give projections f_even and f_even+f_odd.
    degree_bound = n // 2
    def table(pi):
        delta = axis(pi, shift)
        table = []
        for projection in range(1 << degree_bound, 2 << degree_bound):
            cnt1 = sum(rem(projection, p) == 0 for p in primes(t1))
            cnt2 = sum(rem(projection ^ delta, p) == 0 for p in primes(t2))
            table.append(cnt1 * cnt2)
        return table
    a, b = (table(pi) for pi in (2, 3))
    # Exhaustively loop over all monic f of degree 20 in its two free coordinates.
    s0, s1, s01 = 0, 0, 0
    for e in range(1 << degree_bound):
        for o in range(1 << degree_bound):
            v, w = a[e], b[e ^ o]
            s0 += v
            s1 += w
            s01 += v*w
    ay = Fraction(len(primes(t1))*len(primes(t2)), 1 << (t1+t2))
    assert Fraction(s0, 1 << n) == Fraction(s1, 1 << n) == ay
    assert Fraction(s01, 1 << n) == ay**2
    print("enumerated", 1 << n, "monic degree-20 inputs; means", ay,
          "mixed moment", ay**2, "covariance 0")


if __name__ == "__main__":
    uniformity_check()
    exact_moment_check()
