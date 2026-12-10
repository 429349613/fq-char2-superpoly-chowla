"""Check the third-band degree budgets and ordered triprime count bounds."""

from collections import Counter
from itertools import product


def check_schedule(n, b):
    gap = n - 3 * b
    a = n - b
    r = gap // 20
    r += (a + r + 1) % 2
    d = (a + r) // 2
    m = a - d
    t = b + (3 * gap) // 20
    margin = gap // 400
    freeze = 2 + 2 * margin + 4 * (gap // 100)
    assert a + r == 2 * d + 1 and m + d == a
    assert b + margin <= t and d <= 2 * t and d + b < 3 * t
    assert r + 2 * margin < b and t + r <= d + 1
    assert r + 2 * t + 3 * margin <= d + b
    assert t + margin + freeze <= m and d + b - t + margin + freeze <= m
    assert m - t < t and 2 * margin < gap // 100


def prime_counts(q, top):
    # Gauss's degree identity counts monic irreducibles recursively.
    counts = [0]
    for d in range(1, top + 1):
        proper = sum(k * counts[k] for k in range(1, d) if d % k == 0)
        count, remainder = divmod(q**d - proper, d)
        assert remainder == 0
        counts.append(count)
    return counts


def check_triples(q, top):
    counts = prime_counts(q, top)
    by_degree = Counter()
    for a, b, c in product(range(1, top + 1), repeat=3):
        if a + b + c <= top:
            by_degree[a + b + c, min(a, b, c)] += counts[a] * counts[b] * counts[c]
    cases = 0
    for n in range(3, top + 1):
        total = 0
        for z in range(n // 3, 0, -1):
            total += by_degree[n, z]
            g = n - 3 * z
            assert z**3 * total <= (g + 1)**2 * q**n
            if n <= 4 * z:
                assert n**2 * total <= 128 * (g + 1)**2 * counts[n]
            cases += 1
    return cases


def binary_square(f):
    return sum(((f >> i) & 1) << (2 * i) for i in range(f.bit_length()))


def is_multiple(f, divisor):
    while f and f.bit_length() >= divisor.bit_length():
        f ^= divisor << (f.bit_length() - divisor.bit_length())
    return f == 0


def check_square_incidences():
    cases = 0
    for n in range(2, 11):
        for h in (0, 1, 2, (1 << n) - 1):
            for j in range(n // 2 + 1):
                squares = [binary_square(d) for d in range(1 << j, 2 << j)]
                count = sum(is_multiple(f ^ h, square)
                            for f in range(1 << n, 2 << n) for square in squares)
                assert count == 1 << (n - j)
                cases += 1
    return cases


if __name__ == "__main__":
    schedules = 0
    # Vary both parity choices and all remainders of the largest divisor.
    for gap in range(400, 2400):
        for b in ((gap + 1) // 2, gap, gap + 1, 10 * gap + 7):
            check_schedule(3 * b + gap, b)
            schedules += 1
    triples = sum(check_triples(q, 48) for q in (2, 4, 8))
    squares = check_square_incidences()
    print(f"Passed {schedules} integer schedules, {triples} triprime counts, "
          f"and {squares} shifted square-divisor counts.")
