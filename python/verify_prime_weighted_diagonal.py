"""Prime-normalized Liouville matrices: exact enumeration of all column signs."""

from itertools import product
from math import comb

from verify_walsh_square_divisors import factors, lam, mult


def primes(degree):
    return [p for p in range(1 << degree, 2 << degree) if factors(p) == (p,)]


def check(a_degree, b_degree, shift):
    rows, cols = primes(a_degree), primes(b_degree)
    n = len(cols)
    matrix = [[lam(mult(p, q) ^ shift) for q in cols] for p in rows]
    assert all(abs(value) == 1 for row in matrix for value in row)
    total = best = 0
    for beta in product((-1, 1), repeat=n):
        scores = [sum(b * f for b, f in zip(beta, row)) for row in matrix]
        alpha = [1 if score >= 0 else -1 for score in scores]
        weighted = sum(a * score for a, score in zip(alpha, scores))
        assert weighted == sum(abs(score) for score in scores)
        total += weighted
        best = max(best, weighted)
    numerator = sum(comb(n, k) * abs(n - 2 * k) for k in range(n + 1))
    assert total == len(rows) * numerator
    assert 64 * best**2 >= len(rows)**2 * n
    assert 64 * (1 << b_degree) * best**2 >= b_degree * (len(rows) * n)**2
    unweighted = sum(map(sum, matrix))
    print(f"A={a_degree}, B={b_degree}, h={shift}: signed numerator {best}, "
          f"unweighted numerator {unweighted}, prime pairs {len(rows)*n}")


if __name__ == "__main__":
    for A, B in [(6, 3), (7, 4), (8, 5)]:
        for h in (1, (1 << (A + B + 1)) + 3):
            check(A, B, h)
