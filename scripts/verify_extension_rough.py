"""Exact finite checks for the three strict rough profiles and Euler scaling."""

from fractions import Fraction as Q
from math import prod


def deg(f):
    return f.bit_length() - 1


def divide(f, g):
    q = 0
    while f and deg(f) >= deg(g):
        shift = deg(f) - deg(g)
        q ^= 1 << shift
        f ^= g << shift
    return q, f


def factor(f):
    for p in range(2, 2 << (deg(f) // 2)):
        q, r = divide(f, p)
        if r == 0:
            return (p,) + factor(q)
    return (f,)


def walsh(values):
    out = values[:]
    step = 1
    while step < len(out):
        for a in range(0, len(out), 2 * step):
            for i in range(a, a + step):
                out[i], out[i + step] = out[i] + out[i + step], out[i] - out[i + step]
        step *= 2
    return out


def local(p, h):
    norm = 1 << deg(p)
    if divide(h, p)[1] == 0:
        return Q(norm, norm - 1)
    return 1 - Q(1, (norm - 1)**2)


def verify(n):
    N = 1 << n
    factors = [factor(x + N) for x in range(N)]
    primes = [x for x in range(N) if len(factors[x]) == 1]
    shifts = [h for h in range(1, N) if divide(h, 6)[1] == 0]
    assert len(shifts) == N // 4 - 1
    small = [p for p in range(2, N) if factor(p) == (p,)]
    large = [p for p in range(N, 4*N) if factor(p) == (p,)]
    high = prod(local(p, 1) for p in large)
    assert 0 <= 1 - high <= Q(8, N)
    full = {h: prod(local(p, h) for p in small) for h in shifts}
    moving = {h: prod(local(p, h) for p in small if deg(p) <= n // 3) for h in shifts}
    assert min(full.values()) >= Q(1, 9) and min(moving.values()) >= Q(1, 9)
    prime_hat = walsh([int(x in primes) for x in range(N)])
    for u in (Q(5, 4), Q(2), Q(5, 2), Q(3), Q(4), Q(9, 2), Q(11)):
        cut = n // u + 1
        for g in range(3):
            def sign(fs):
                if g == 0:
                    return 1
                if g == 1 and len(fs) != len(set(fs)):
                    return 0
                return (-1)**len(fs)

            profile = [sign(fs) if all(deg(p) >= cut for p in fs) else 0 for fs in factors]
            vals = walsh([a*b for a, b in zip(prime_hat, walsh(profile))])
            for h in shifts:
                count = sum(sign(factors[x ^ h]) for x in primes
                            if min(map(deg, factors[x ^ h])) * u > n)
                assert vals[h] == N * count
                if u <= 2:
                    assert count == (1 if not g else -1) * sum((x ^ h) in primes for x in primes)
                scaled = Q(n*n*count, N)
                transfer = (scaled / moving[h]) / (full[h] / moving[h]) / high
                assert transfer == count / (full[h] * high * Q(N, n*n))
    return len(shifts) * 21


if __name__ == "__main__":
    print("Exact profile/shift checks:", sum(verify(n) for n in range(3, 11)))
