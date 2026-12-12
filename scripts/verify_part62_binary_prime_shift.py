"""Exact finite tests for binary prime shifts and the divisor contrast.

The small cuts exercise the arithmetic identities. No finite test establishes
a limiting distribution or the estimate for all sufficiently large degrees.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
import json


def degree(f):
    return f.bit_length() - 1


def monics(k):
    return range(1 << k, 2 << k)


def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c


def divide(f, g):
    q = 0
    assert g
    while degree(f) >= degree(g):
        j = degree(f) - degree(g)
        q |= 1 << j
        f ^= g << j
    return q, f


def rem(f, g):
    return divide(f, g)[1]


def quotient(f, g):
    q, r = divide(f, g)
    assert not r
    return q


def gcd(a, b):
    while b:
        a, b = b, rem(a, b)
    return a


def inverse(a, m):
    b, x, y = m, 1, 0
    while b:
        q, r = divide(a, b)
        a, b = b, r
        x, y = y, x ^ mul(q, y)
    assert a == 1
    return rem(x, m)


@cache
def factors(f):
    assert f > 0
    if f == 1:
        return ()
    for k in range(1, degree(f) // 2 + 1):
        for p in monics(k):
            q, r = divide(f, p)
            if not r:
                return (p,) + factors(q)
    return (f,)


def prime(f):
    return len(factors(f)) == 1


def signs(f):
    ps = factors(f)
    liouville = (-1) ** len(ps)
    return (liouville if len(set(ps)) == len(ps) else 0, liouville)


def char(a, m):
    return -1 if m != 1 and degree(rem(a, m)) == degree(m) - 1 else 1


H = 0b110


@cache
def hits(N, D, P):
    return sum(1 << i for i, A in enumerate(monics(N)) if not rem(mul(D, A) ^ H, P))


def joint(N, D, E, P, Q, stats):
    """Compute a joint count by one residue class, including its monic bit."""
    stats["modulus_pairs"] += 1
    g = gcd(P, Q)
    if not rem(P, D) or not rem(Q, E) or rem(mul(H, D ^ E), g):
        stats["incompatible"] += 1
        return 0
    X, Y = quotient(P, g), quotient(Q, g)
    L = mul(X, Q)
    if degree(L) == N:
        stats["equal_length"] += 1
    if gcd(g, X) != 1 or gcd(g, Y) != 1:
        stats["repeated_overlap"] += 1
    s = rem(mul(H, inverse(E, Q)), Q)
    t = quotient(H ^ mul(s, D), g)
    M = mul(Y, D)
    r = rem(mul(t, inverse(M, X)), X)
    R = s ^ mul(Q, r)
    assert not rem(mul(R, D) ^ H, P)
    assert not rem(mul(R, E) ^ H, Q)
    gap = max(0, degree(L) - N)
    v = 1
    for W in range(1, 1 << gap):
        top = -1 if degree(W) + 1 == gap else 1
        assert top == char(W << N, L)
        phase = char(mul(W, R), L)
        if degree(W) + 1 < degree(X):
            assert phase == char(mul(mul(W, t), inverse(X, M)), M)
            stats["reciprocal_phases"] += 1
        v += top * phase
    count, r = divmod(v << N, 1 << degree(L))
    assert not r
    return count


def contrast_checks():
    stats = Counter()
    D, E = 0b1011, 0b1101
    assert prime(D) and prime(E)
    # The exact roughness condition at the two monic linear primes.
    sieve = ((1, 1), (2, -1), (3, -1), (H, 1))
    for n in (9, 10, 11, 12):
        N, m, low = n - degree(D), n // 2, 3
        weights = Counter()
        for j, sign in ((m, 1), (low, -1)):
            for (U, a), (V, b) in product(sieve, repeat=2):
                for B in monics(j - degree(U)):
                    weights[mul(mul(U, V), B)] += sign * a * b

        def raw(G, j):
            if gcd(G, H) != 1:
                return 0
            return sum(not rem(G, B) for B in monics(j))

        actual = 0
        for A in monics(N):
            value = 1
            for F in (mul(A, D) ^ H, mul(A, E) ^ H):
                row = raw(F, m) - raw(F, low)
                assert row == sum(c for P, c in weights.items() if not rem(F, P))
                value *= row
            actual += value
        reconstructed = 0
        for P, a in weights.items():
            for Q, b in weights.items():
                count = joint(N, D, E, P, Q, stats)
                assert count == (hits(N, D, P) & hits(N, E, Q)).bit_count()
                reconstructed += a * b * count
        assert actual == reconstructed
        stats["contrasts"] += 1
    assert all(stats[key] > 0 for key in ("equal_length", "reciprocal_phases", "repeated_overlap"))
    return dict(stats)


def sign_checks():
    stats = Counter()
    rows = []
    for n in range(3, 15):
        total = [0, 0]
        composite = [0, 0]
        pairs = 0
        for P in monics(n):
            stats["monics"] += 1
            G = P ^ H
            marked = {p for p in factors(G) if 2 <= degree(p) < 5}
            if marked:
                count = len(marked)
                stats["multiple"] += int(count > 1)
                for i, value in enumerate(signs(G)):
                    shares = Fraction()
                    for p in marked:
                        A = quotient(G, p)
                        shares += Fraction(value, count)
                        if rem(A, p):
                            assert value == -signs(A)[i]
                            assert count == 1 + len(marked.intersection(factors(A)))
                        else:
                            stats["repeated_sign_terms"] += 1
                    assert shares == value
            if not prime(P):
                continue
            pair = int(prime(G))
            pairs += pair
            for i, value in enumerate(signs(G)):
                total[i] += value
                if not pair:
                    composite[i] += value
        assert total == [x - pairs for x in composite]
        rows.append([n, pairs, *total, *composite])
    assert rows[-2][1] == 152
    return dict(counters=dict(stats), columns=["n", "ordered_pairs", "mu", "lambda",
                                              "composite_mu", "composite_lambda"], rows=rows)


def degree_checks():
    count = 0
    for u in (600000, 700001, 1048576):
        for n in ((1 << (u - 1)) + 1, (1 << u) - 1, 1 << u):
            assert (n - 1).bit_length() == u
            cut, depth, screen = u**2, 2 * u**2 + 1, n // u**3
            low, third, edge = n // 10, (n - cut) // 3, n // 2 - 4 * u**4
            assert 100000 * (depth * screen + cut + 4 * u**4 + 10) <= n
            assert cut < screen < low < third < edge
            assert 4 * third > n >= 3 * third + cut
            assert edge + depth * cut + 12 * u + 2 <= n // 2
            assert 3 * ((n - edge) // 2) + cut <= n
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    print(json.dumps(dict(arithmetic=contrast_checks(), signs=sign_checks(),
                          degree_endpoints=degree_checks()), indent=2))
