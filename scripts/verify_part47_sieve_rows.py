"""Exact binary examples of small and prime-marked signed Type I sums."""

from functools import cache
from itertools import combinations
from math import comb

@cache
def divrem(f, p):
    quotient = 0
    while f and f.bit_length() >= p.bit_length():
        shift = f.bit_length() - p.bit_length()
        f ^= p << shift
        quotient |= 1 << shift
    return quotient, f


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def monics(d):
    return range(1 << d, 2 << d)


def irreducibles(d):
    return [f for f in monics(d) if all(
        divrem(f, p)[1] for e in range(1, d // 2 + 1) for p in monics(e)
    )]


def mobius_liouville(dmax):
    # Multiply each prime contribution into its multiples. A second power
    # kills the Möbius value; each prime power flips the Liouville sign.
    limit = 1 << (dmax + 1)
    mu, lam = [1] * limit, [1] * limit
    mu[0] = lam[0] = 0
    for d in range(1, dmax + 1):
        for p in irreducibles(d):
            pk = p
            while pk < limit:
                for g in range(1, 1 << (dmax + 2 - pk.bit_length())):
                    f = multiply(pk, g)
                    lam[f] *= -1
                    mu[f] = -mu[f] if pk == p else 0
                pk = multiply(pk, p)
    return mu, lam


def check(n, h, k, z0, z, y, tables):
    primes = [p for d in range(1, z0) for p in irreducibles(d)]
    markers = [p for d in range(z, y + 1) for p in irreducibles(d)]
    moduli = {}
    for j in range(k):
        for subset in combinations(primes, j):
            m = 1
            for p in subset:
                m = multiply(m, p)
            assert m not in moduli
            moduli[m] = (-1) ** j

    @cache
    def rough_weight(f):
        v = sum(divrem(f, p)[1] == 0 for p in primes)
        return sum((-1) ** j * comb(v, j) for j in range(min(k, v + 1)))

    repeated = sum(divrem(m, p)[1] == 0 for m in moduli for p in markers)
    for values in tables:
        @cache
        def progression(m):
            return sum(values[g] for g in monics(n) if not divrem(g ^ h, m)[1])

        direct = sum(rough_weight(f) * values[f ^ h] for f in monics(n))
        marked = 0
        for f in monics(n):
            for p in markers:
                quotient, rem = divrem(f, p)
                if not rem:
                    marked += rough_weight(quotient) * values[f ^ h]

        assert direct == sum(sign * progression(m) for m, sign in moduli.items())
        assert marked == sum(sign * progression(multiply(p, m))
                             for p in markers for m, sign in moduli.items())
    return repeated


if __name__ == "__main__":
    tables = mobius_liouville(10)
    cases = repeated = 0
    for n in (7, 9, 10):
        for h in (1, 2, 6):
            for k, z0, z, y in [(2, 3, 1, 3), (3, 3, 2, 4), (3, 4, 3, 4)]:
                repeated += check(n, h, k, z0, z, y, tables)
                cases += 1
    assert repeated > 0
    print(f"{cases} exact small/marked cases for both weights passed; "
          f"{repeated} shared prime/divisor factors checked")
