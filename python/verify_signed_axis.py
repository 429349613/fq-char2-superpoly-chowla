"""Exact signed Fubini identity for two marked binary polynomial slopes."""

from fractions import Fraction
from itertools import combinations
from verify_affine_slope_masks import mu
from verify_part42_large_sieve import axis, mul, primes, qr


def check(long_degree, short_degree, marker_degree, high):
    values = range(1 << long_degree, 2 << long_degree)
    slopes = range(1 << short_degree, 2 << short_degree)
    h = (1 << (long_degree + short_degree + 1)) + 7 if high else 7
    marker_primes = primes(marker_degree)
    cases = 0
    positive_mass = 0
    for pi in primes(1):
        width = (long_degree + 1 - (pi.bit_length() - 1)) // 2
        shifts = [mul(pi, mul(u, u)) for u in range(1 << width)]
        signs = {b: [mu(mul(b, a) ^ h) for a in values] for b in slopes}
        marks = {}
        for b in slopes:
            marks[b] = [
                sum(qr(mul(b, axis(pi, a)) ^ axis(pi, mul(b, h)), p)[1] == 0
                    for p in marker_primes)
                for a in values
            ]
        for b, c in combinations(slopes, 2):
            sign = [x*y for x, y in zip(signs[b], signs[c])]
            witness = [x*y for x, y in zip(marks[b], marks[c])]
            local_sums = [sum(sign[i ^ shift] for shift in shifts) for i in range(len(values))]
            for i in range(len(values)):
                assert all(witness[i ^ shift] == witness[i] for shift in shifts)
            full_sum = sum(w*s for w, s in zip(witness, sign))
            assert full_sum * len(shifts) == sum(w*f for w, f in zip(witness, local_sums))
            # The bad weight is charged with the same measure used for the signed sum.
            bad = [(i % 7 == 0) or abs(s) > len(shifts) // 2 for i, s in enumerate(local_sums)]
            eps = max((Fraction(abs(s), len(shifts)) for w, s, flag in
                       zip(witness, local_sums, bad) if w and not flag), default=Fraction(0))
            assert abs(full_sum) <= eps * sum(witness) + sum(w for w, flag in zip(witness, bad) if flag)
            cases += 1
            positive_mass += int(any(witness))
    return cases, positive_mass


if __name__ == "__main__":
    total = 0
    nonempty = 0
    for row in ((6, 2, 3, False), (7, 2, 3, True), (8, 3, 4, False), (9, 3, 4, True)):
        n, active = check(*row)
        print(row, n, active)
        total += n
        nonempty += active
    assert nonempty > 0
    print("Verified", total, "axis/slope pairs;", nonempty, "have positive witness mass.")
