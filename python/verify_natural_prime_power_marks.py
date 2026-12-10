"""Verify the exact prime-power marking blocks on natural layers over F2[T]."""
from fractions import Fraction
from functools import lru_cache
from math import comb




def multiply(x, y):
    total = 0
    while y:
        if y & 1:
            total ^= x
        y >>= 1
        x <<= 1
    return total


def factor_table(n):
    limit = 2 << n
    least = [0] * limit
    cofactor = [0] * limit
    primes = [[] for _ in range(n + 1)]
    for p in range(2, limit):
        if least[p]:
            continue
        d = p.bit_length() - 1
        primes[d].append(p)
        least[p] = p
        cofactor[p] = 1
        if 2*d > n:
            continue
        for other in range(2, 2 << (n - d)):
            f = multiply(other, p)
            if not least[f]:
                least[f] = p
                cofactor[f] = other
    omega = bytearray(limit)
    mu = [0]*limit
    mu[1] = 1
    for f in range(2,limit):
        q = cofactor[f]
        omega[f] = omega[q]+1
        mu[f] = 0 if least[q] == least[f] else -mu[q]
    return least, cofactor, primes, omega, mu


def multiset_denominator(primes, n, r):
    # Euler-product coefficient: each of the I(d) prime species can repeat.
    @lru_cache(None)
    def count(d, nleft, rleft):
        if rleft == 0:
            return int(nleft == 0)
        if d > nleft:
            return 0
        return sum(comb(len(primes[d])+m-1,m) * count(d+1,nleft-d*m,rleft-m)
                   for m in range(min(nleft//d, rleft)+1))
    return count(1,n,r)


def check():
    least, cofactor, primes, omega, mu = factor_table(17)
    total_cases = repeated_hits = polynomials = 0
    for n in (6, 8, 10, 12, 14, 16):
        for r in (2, 3, 4, 5):
            low, high = 1, n // r
            marks = bytearray(2 << n)
            for f in range(2, 2 << n):
                d = least[f].bit_length() - 1
                marks[f] = marks[cofactor[f]] + (low <= d <= high)
            weights = {}
            for j in range(1, r + 1):
                for d in range(low, high + 1):
                    for p in primes[d]:
                        power = 1
                        for _ in range(j):
                            power = multiply(power, p)
                        for a in range(1 << (n-j*d), 2 << (n-j*d)):
                            if omega[a] + j != r:
                                continue
                            f = multiply(power, a)
                            weights[f] = weights.get(f, 0) + Fraction(1, marks[a]+j)
                            repeated_hits += j > 1
            layer = [f for f in range(1 << n, 2 << n) if omega[f] == r]
            assert len(layer) == multiset_denominator(primes, n, r)
            assert weights == {f: 1 for f in layer if marks[f]}
            shifts = (1, (1 << n)-1, (1 << n)+1, (1 << (n+1))+1)
            for h in shifts:
                for signs in (mu, None):
                    def value(f):
                        if signs is not None:
                            return signs[f ^ h]
                        return (-1) ** omega[f ^ h] if f != h else 0
                    total = sum(value(f) for f in layer)
                    blocks = sum(w*value(f) for f, w in weights.items())
                    missing = sum(value(f) for f in layer if not marks[f])
                    assert total == missing + blocks
                    total_cases += 1
            polynomials += len(layer)
    assert repeated_hits
    print(f"PASS: {total_cases} layer/function/shift cases, {polynomials} layer elements, "
          f"{repeated_hits} marks with j>1")


if __name__ == "__main__":
    check()
