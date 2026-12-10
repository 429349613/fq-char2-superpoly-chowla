"""Check signed square-divisor heads on genuine binary axis fibres with exact integers."""

from functools import cache
from itertools import combinations
from math import prod

from verify_walsh_square_divisors import divmod2, factors, lam, mu, mult


def gcd(x, y):
    while y:
        x, y = y, divmod2(x, y)[1]
    return x


def split_odd(f):
    return sum(((f >> (2 * j + 1)) & 1) << j for j in range(f.bit_length() // 2))


@cache
def head(f, cutoff):
    total = 0
    for d in range(1, 1 << (cutoff + 1)):
        quotient, remainder = divmod2(f, mult(d, d))
        if remainder == 0:
            total += mu(quotient)
    assert abs(total) <= 1
    return total


def check(A, B, h, pi, t):
    r = pi.bit_length() - 1
    d = (A + r) // 2
    m = A - d
    markers = tuple(p for p in range(1 << t, 2 << t) if factors(p) == (p,))
    values = range(1 << A, 2 << A)
    slopes = range(1 << B, 2 << B)
    checks = nontrivial_gcd = marked = 0
    for b, c in combinations(slopes, 2):
        g = (gcd(b, h), gcd(c, h))
        e = (divmod2(b, g[0])[0], divmod2(c, g[1])[0])
        z = (divmod2(h, g[0])[0], divmod2(h, g[1])[0])
        nontrivial_gcd += max(g) > 1
        signed, weighted_head, weight = {}, {}, {}
        for a in values:
            f = (mult(b, a) ^ h, mult(c, a) ^ h)
            raw = (split_odd(mult(pi, mult(b, f[0]))), split_odd(mult(pi, mult(c, f[1]))))
            assert all(row.bit_length() - 1 == d + B for row in raw)
            weight[a] = prod(sum(divmod2(row, p)[1] == 0 for p in markers) for row in raw)
            marked += weight[a] > 0
            reduced = tuple(mult(e[i], a) ^ z[i] for i in (0, 1))
            assert tuple(mult(g[i], reduced[i]) for i in (0, 1)) == f
            signed[a] = weight[a] * lam(f[0]) * lam(f[1])
            assert signed[a] == weight[a] * lam(g[0]) * lam(g[1]) * lam(reduced[0]) * lam(reduced[1])
            weighted_head[a] = weight[a] * lam(g[0]) * lam(g[1]) * head(reduced[0], 1) * head(reduced[1], 1)
        actual_error = abs(sum(signed.values()) - sum(weighted_head.values()))
        assert actual_error <= sum(abs(signed[a] - weighted_head[a]) for a in values)
        for u in range(1 << m):
            shift = mult(pi, mult(u, u))
            assert all(weight[a] == weight[a ^ shift] for a in values)
            assert sum(weighted_head[a ^ shift] for a in values) == sum(weighted_head.values())
            checks += len(values)
    assert marked and nontrivial_gcd
    print(f"A={A} B={B} deg(h)={h.bit_length()-1} r={r} checked translations={checks}, "
          f"positive marked rows={marked}, pairs with shared factors={nontrivial_gcd}")


if __name__ == "__main__":
    check(6, 2, 6, 3, 2)
    check(7, 2, (1 << 10) + 2, 3, 2)
    check(8, 2, 6, 11, 3)
