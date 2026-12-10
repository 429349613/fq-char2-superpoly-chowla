"""Compare marked Liouville sums with square-divisor sums on actual binary axis fibres."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from verify_walsh_square_divisors import divmod2, factors, lam, mu, mult


def gcd(a, b):
    while b:
        a, b = b, divmod2(a, b)[1]
    return a


def quotient(f, d):
    value, rem = divmod2(f, d)
    assert rem == 0
    return value


def split(f, parity):
    return sum(((f >> i) & 1) << ((i - parity) // 2)
               for i in range(parity, f.bit_length(), 2))


def marker_count(f, t):
    return sum(p.bit_length() == t + 1 for p in set(factors(f)))


@cache
def maximal_square(f):
    root = 1
    for p, multiplicity in Counter(factors(f)).items():
        for _ in range(multiplicity // 2):
            root = mult(root, p)
    return root


def square(d):
    return mult(d, d)


def sieve_sum(A, B, pi, t, h, j):
    slopes = range(1 << B, 2 << B)
    layer = range(1 << A, 2 << A)
    m = A - (A + pi.bit_length() - 1) // 2
    axes = [mult(pi, square(x)) for x in range(1 << m)]
    reps = sorted({min(a ^ z for z in axes) for a in layer})
    assert len(reps) * len(axes) == len(layer)
    divisors = range(1, 2 << j)
    checks = Counter()
    for b, c in combinations(slopes, 2):
        if gcd(pi, mult(b, c)) != 1:
            continue
        determinant = mult(c, split(mult(pi, mult(b, h)), 1)) ^ mult(
            b, split(mult(pi, mult(c, h)), 1))
        if not determinant:
            continue
        slopes2 = (b, c)
        gs = [gcd(s, h) for s in slopes2]
        es = [quotient(s, g) for s, g in zip(slopes2, gs)]
        zs = [quotient(h, g) for g in gs]
        normalization = lam(gs[0]) * lam(gs[1])

        def row_weight(s, a):
            value = mult(s, a) ^ h
            return marker_count(split(mult(pi, mult(s, value)), 1), t)

        total = truncated = direct = direct_truncated = 0
        for a in layer:
            weight = row_weight(b, a) * row_weight(c, a)
            rows = [mult(s, a) ^ h for s in slopes2]
            direct += weight * lam(rows[0]) * lam(rows[1])
            if max(maximal_square(quotient(y, g)).bit_length()
                   for y, g in zip(rows, gs)) <= j + 1:
                direct_truncated += weight * lam(rows[0]) * lam(rows[1])

        for base in reps:
            weights = [row_weight(b, base), row_weight(c, base)]
            weight = weights[0] * weights[1]
            for delta in axes:
                assert [row_weight(s, base ^ delta) for s in slopes2] == weights
            if not weight:
                continue
            checks["marked fibres"] += 1
            checks["marked nonprimitive fibres"] += int(max(gs) > 1)
            for x, delta in enumerate(axes):
                f = [mult(e, base ^ delta) ^ z for e, z in zip(es, zs)]
                full_sign = normalization * lam(f[0]) * lam(f[1])
                total += weight * full_sign
                heads = [[(d, quotient(y, square(d))) for d in divisors
                          if divmod2(y, square(d))[1] == 0] for y in f]
                for (d0, q0), (d1, q1) in product(*heads):
                    truncated += normalization * weight * mu(q0) * mu(q1)
                    modulus = mult(d0, d1)
                    u, x0 = divmod2(x, modulus)
                    for e, z, d, q in zip(es, zs, (d0, d1), (q0, q1)):
                        root = maximal_square(e)
                        core = quotient(e, square(root))
                        W = mult(pi, core)
                        y0 = mult(e, base ^ mult(pi, square(x0))) ^ z
                        assert divmod2(y0, square(d))[1] == 0
                        U = split(mult(W, y0), 0)
                        D = split(mult(W, y0), 1)
                        coef = mult(pi, mult(core, root))
                        reduced_u = quotient(U, d) ^ mult(
                            mult(coef, quotient(modulus, d)), u)
                        reduced_d = quotient(D, d)
                        assert mult(W, q) == square(reduced_u) ^ mult(2, square(reduced_d))
                        if gcd(W, q) == 1:
                            assert mu(q) == mu(W) * mu(mult(W, q))
                    checks["compatible slices"] += 1
                    checks["nontrivial square slices"] += int(max(d0, d1) > 1)
                    checks["nonzero quotient signs"] += int(mu(q0) * mu(q1) != 0)
        assert total == direct
        assert truncated == direct_truncated
        checks["slope pairs"] += 1
        checks["nonzero signed pairs"] += int(direct != 0)
        checks["pairs changed by truncation"] += int(direct != direct_truncated)
    return checks


if __name__ == "__main__":
    aggregate = Counter()
    for A, B, pi, t, h, j in ((7, 2, 7, 3, 12, 1), (8, 2, 7, 3, 2053, 1),
                                (8, 3, 3, 4, 12, 2), (9, 3, 3, 4, 8197, 1)):
        assert ((A + pi.bit_length() - 1) & 1) == int(h.bit_length() - 1 < A + B)
        stats = sieve_sum(A, B, pi, t, h, j)
        print(A, B, h, dict(stats))
        aggregate.update(stats)
    assert all(aggregate[name] > 0 for name in
               ("nonzero signed pairs", "marked nonprimitive fibres", "nontrivial square slices",
                "nonzero quotient signs", "pairs changed by truncation"))
    print("Verified both height parities:", dict(aggregate))
