"""Exact Gram and sign checks for complex prime-pair sampling over F2[T]."""

from itertools import combinations
from random import Random
from functools import cache
from verify_marked_prime_moments import Ring
from verify_walsh_square_divisors import factors, lam, mult, mu


def prime_polynomials(d):
    return [p for p in range(1 << d, 2 << d) if len(factors(p)) == 1]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def product(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def run():
    rng = Random(42070)
    signs = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    checks = positive = 0
    for A, B in ((4, 2), (5, 3), (6, 3), (7, 4)):
        monic = list(range(1 << A, 2 << A))
        ps, qs = prime_polynomials(A), prime_polynomials(B)
        prime_ids = [p - (1 << A) for p in ps]
        for f in (mu, lam):
            for h in (1, 3, (1 << (A+B+1)) ^ 7):
                kernel = [[f(mult(a, q)^h) for q in qs] for a in monic]
                max_gram = max((abs(sum(row[i]*row[j] for row in kernel))
                                for i, j in combinations(range(len(qs)), 2)), default=0)
                gram_numerator = len(monic)*len(qs) + len(qs)*(len(qs)-1)*max_gram
                for _ in range(16):
                    alpha = [rng.choice(signs) for p in ps]
                    beta = [rng.choice(signs) for q in qs]
                    rows = [(sum(g*z[0] for z, g in zip(beta, row)),
                             sum(g*z[1] for z, g in zip(beta, row))) for row in kernel]
                    total = (0, 0)
                    for a, row_id in zip(alpha, prime_ids):
                        total = add(total, product(a, rows[row_id]))
                    assert sum(x*x for x in total) <= len(ps)*gram_numerator
                    for part in (0, 1):
                        oriented = [[(1 if value[part] >= 0 else -1)*z[part]*g
                                     for z, g in zip(beta, row)]
                                    for row, value in zip(kernel, rows)]
                        assert all(sum(row) == abs(value[part]) for row, value in zip(oriented, rows))
                        for i, j in combinations(range(len(qs)), 2):
                            assert (sum(r[i]*r[j] for r in oriented) ==
                                    beta[i][part]*beta[j][part]*sum(r[i]*r[j] for r in kernel))
                    positive += int(total != (0, 0))
                    checks += 1
    print(f"{checks} complex prime-pair sums checked, {positive} nonzero, both arithmetic functions and height branches")


def check_f4_scale():
    k = Ring(2)
    units = (1, 2, 3)

    def unit_power(s, e):
        result = 1
        for _ in range(e % 3):
            result = k.scalar(result, s)
        return result

    def scale(s, d, p):
        return sum(k.scalar((p >> (2*i)) & 3, unit_power(s, i-d)) << (2*i)
                   for i in range(k.deg(p)+1))

    @cache
    def primes(d):
        return tuple(k.irreducibles(d))

    @cache
    def signs(p):
        if not p:
            return (0, 0)
        top = p >> (2*k.deg(p))
        p = k.mul(p, unit_power(top, -1))
        if p < 4:
            return (1, 1)
        for d in range(1, k.deg(p)//2+1):
            for t in primes(d):
                q, rem = 0, p
                while rem and k.deg(rem) >= d:
                    z = (rem >> (2*k.deg(rem))) << (2*(k.deg(rem)-d))
                    q ^= z
                    rem ^= k.mul(t, z)
                if not rem:
                    m, l = signs(q)
                    return (-m if k.rem(q,t) else 0, -l)
        return (-1, -1)

    rng = Random(444207)
    trials = equalities = 0
    vals = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    for A, B in ((2, 1), (3, 2), (4, 2)):
        long, short = primes(A), primes(B)
        for s in units:
            assert {scale(s, A, p) for p in long} == set(long)
            assert {scale(s, B, q) for q in short} == set(short)
            alpha = {p: rng.choice(vals) for p in long}
            beta = {q: rng.choice(vals) for q in short}
            for lead in units:
                h = lead << (2*(A+B+1)) | rng.randrange(4**(A+B+1))
                sh = scale(s, A+B, h)
                combined = [(0, 0), (0, 0)]
                indexed = [(0, 0), (0, 0)]
                for p in long:
                    for q in short:
                        F = k.mul(p, q)^h
                        assert scale(s, A+B, F) == k.mul(scale(s, A, p),scale(s, B, q))^sh
                        mu, liouville = signs(F)
                        assert (mu, liouville) == signs(scale(s, A+B, F))
                        weight = product(alpha[p], beta[q])
                        pu, pv = scale(unit_power(s,-1), A, p), scale(unit_power(s,-1), B, q)
                        pulled = product(alpha[pu], beta[pv])
                        other = signs(k.mul(p,q)^sh)
                        for j, value in enumerate((mu, liouville)):
                            combined[j] = add(combined[j],product(weight,(value,0)))
                            indexed[j] = add(indexed[j],product(pulled,(other[j],0)))
                        equalities += 1
                assert indexed == combined
                trials += 1
    print(f"F4 scaling preserved {equalities} signed products and {2*trials} complex prime-pair sums")


if __name__ == "__main__":
    run()
    check_f4_scale()
