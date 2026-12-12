"""Marked-divisor arithmetic tests, with GF(4)=GF(2)[a]/(a^2+a+1)."""
from collections import Counter
from fractions import Fraction as F
from math import factorial
import json


def degree(f):
    return (f.bit_length() - 1) // 2


def monic(d):
    return range(4**d, 2 * 4**d)


def term(d, b=1):
    return b << (2*d)


MASK = (4**4300 - 1)//3
H = term(2) ^ term(1)
INV = (0, 1, 3, 2)


def scale(f, x):
    if x < 2:
        return f if x else 0
    u, v = f & MASK, (f >> 1) & MASK
    a = v ^ ((u ^ v) << 1)
    return a if x == 2 else f ^ a


def mul(f, g):
    p = 0
    if f < g:
        f, g = g, f
    while g:
        bit = ((g & -g).bit_length() - 1) & ~1
        x = (g >> bit) & 3
        p ^= scale(f, x) << bit
        g ^= x << bit
    return p


def divide(f, g):
    assert g
    q = 0
    d = degree(g)
    inv = INV[g >> (2*d)]
    while (s := degree(f) - d) >= 0:
        x = scale(f >> (2*(d+s)), inv)
        f ^= term(s, scale(g, x))
        q ^= term(s, x)
    return q, f


def exact(f, g):
    q, r = divide(f, g)
    assert not r
    return q


def coprime(f, g):
    while g:
        f, g = g, divide(f, g)[1]
    return degree(f) == 0


def base(B, D):
    """Solve BC0 = H mod D with degree(C0)<degree(D)."""
    f, g, u, v = B, D, 1, 0
    while g:
        q, r = divide(f, g)
        f, g, u, v = g, r, v, u ^ mul(q, v)
    assert 1 <= f <= 3
    return divide(mul(H, scale(u, INV[f])), D)[1]


def evaluate1(f):
    b = 0
    while f:
        b ^= f & 3
        f >>= 2
    return b


def unit(f):
    return bool(f & 3 and evaluate1(f))


def squarefree(f):
    # Odd-index coefficients shift down one degree in characteristic two.
    derivative = (f >> 2) & ((16**2150-1)//5)
    return coprime(f, derivative)


def classes(B, D):
    C0 = base(B, D)
    out = {}
    for u in range(16):
        r = C0 ^ mul(D, u)
        pair = r & 3, evaluate1(r)
        assert pair not in out
        out[pair] = r
    assert len(out) == 16
    return {pair:r for pair, r in out.items() if all(pair)}


def progression(r, M, j):
    m = degree(M)
    if j < m:
        if r in monic(j):
            yield r
    else:
        for t in monic(j-m):
            yield r ^ mul(t, M)


def truth_tables(N):
    divisors = {f:[] for d in range(N+1) for f in monic(d)}
    for i in range(N+1):
        for D in monic(i):
            for k in range(N+1-i):
                for Q in monic(k):
                    divisors[mul(D,Q)].append(D)
    primes = {f for f, ds in divisors.items() if len(ds) == 2}
    lam, mu = {}, {}
    for f, ds in divisors.items():
        ps = [P for P in ds if P in primes]
        lam[f] = degree(ps[0]) if len(ps) == 1 else 0
        mu[f] = 0 if len(ds) != (1 << len(ps)) else (-1)**len(ps)
        assert squarefree(f) == bool(mu[f])
        assert unit(f) == coprime(f, H)
        assert lam[f] == -sum(degree(D)*mu[D] for D in ds)
    return divisors, lam, mu, primes


def audit(n, divisors, lam, mu, primes):
    J = 7*n//10
    expected = {}
    counts = Counter()
    for F0 in monic(n):
        G = F0 ^ H
        counts['weighted_all'] += lam[F0]*lam[G]
        counts['actual_twins'] += int(F0 in primes and G in primes)
        if not unit(F0):
            counts['excluded'] += lam[F0]*lam[G]
            continue
        for C in divisors[G]:
            j = degree(C)
            if j <= J:
                counts['short'] -= j*mu[C]*lam[F0]
                continue
            for D in divisors[F0]:
                d = degree(D)
                w = j*d*mu[C]*mu[D]
                if w:
                    expected[F0,C,D] = w
    counts['nonzero_triples'] = len(expected)

    def consume(side, B, C, D, Q):
        F0 = mul(D, Q)
        assert F0 == (mul(B, C) ^ H)
        assert unit(Q) and unit(D) and unit(C) and unit(B)
        assert degree(C) == j and degree(D) == d
        w = j*d*mu[C]*mu[D]
        if not w:
            return
        assert expected.pop((F0,C,D)) == w
        counts[side + '_triples'] += 1
        counts[side + '_weighted'] += w
        counts[side + '_nonsquarefree_Q'] += int(not mu[Q])
        counts[side + '_nonsquarefree_B'] += int(not mu[B])
        counts[side + '_common_D_Q'] += int(not coprime(D,Q))
        counts[side + '_common_B_C'] += int(not coprime(B,C))
        counts[side + '_half'] += int(2*d == n)
        counts[side + '_above_half'] += int(2*d > n)

    for j in range(J+1, n+1):
        for d in range(1,n+1):
            for B in monic(n-j):
                if not unit(B):
                    continue
                if 15*d <= 14*j:
                    for D in monic(d):
                        if not (mu[D] and unit(D) and coprime(B,D)):
                            continue
                        M = mul(D,H)
                        assert squarefree(M) and degree(M) == d+2
                        residues = classes(B,D)
                        assert len(residues) == 9
                        counts['CRT_modulus_instances'] += 1
                        for uv, r in residues.items():
                            assert coprime(r,M)
                            counts['CRT_unit_classes'] += 1
                            size = 0
                            for C in progression(r,M,j):
                                assert (C & 3, evaluate1(C)) == uv
                                Q = exact(mul(B,C) ^ H, D)
                                consume('AP', B, C, D, Q)
                                size += 1
                            if j >= d+2:
                                assert size == 4**(j-d-2)
                                counts['CRT_full_classes'] += 1
                else:
                    for Q in monic(n-d):
                        if not (unit(Q) and coprime(B,Q)):
                            continue
                        C0 = base(B,Q)
                        Z0 = exact(H ^ mul(B,C0),Q)
                        for v in monic(j+d-n):
                            C = C0 ^ mul(Q,v)
                            if unit(C):
                                consume('GEO', B, C, Z0 ^ mul(B,v), Q)
    assert not expected
    assert counts['weighted_all'] == (counts['excluded'] + counts['short']
        + counts['AP_weighted'] + counts['GEO_weighted'])
    assert 0 <= counts['weighted_all'] - counts['actual_twins']*n*n <= 2*n*n*sum(4**u for u in range(1,n//2+1))
    return counts


def margins():
    # e<sum_{r=0}^8 1/r! + (1/9!)/(1-1/10)
    e_up = sum(F(1,factorial(i)) for i in range(9)) + F(10,9*factorial(9))
    assert 2**7*(e_up*F(17,3))**3 < 78**3
    assert e_up*F(387,13) < 81
    assert 42**131*22**2030 < 87**131*21**2030
    assert max(78,81)**100 < 8192**49 and 87**300 < 8192**149
    slacks = [F(3,1000), F(91,200000), F(131,450000), F(1,3000)]
    return str(min(slacks)-F(1,4000))


def boundary_2000():
    # CRT edge at equality. For every nonzero pair, choose a single monic lift.
    n, j, d = 2000, 1410, 1316
    B, D = term(n-j) ^ term(1) ^ 2, term(d) ^ term(1) ^ 2
    assert j > n*7//10 and 15*d == 14*j
    assert unit(B) and unit(D) and coprime(B,D) and squarefree(D)
    M = mul(D,H)
    assert degree(M) == d+2 and 200*(d+2) <= 187*j and squarefree(M)
    AP = {}
    for uv,r in sorted(classes(B,D).items()):
        C = r ^ mul(M,term(j-d-2))
        Q = exact(mul(B,C)^H,D)
        assert (C & 3, evaluate1(C)) == uv
        assert degree(C) == j and degree(Q) == n-d and unit(C) and unit(Q)
        AP[str(uv)] = dict(nonzero=squarefree(C),repeated_Q=not squarefree(Q))
    assert len(AP) == 9 and AP['(2, 1)'] == dict(nonzero=True,repeated_Q=True)
    # Adjacent side with the smallest positive difference and rho exactly n/1000.
    j, d = 1411, 1317
    assert 15*d == 14*j+1
    B = term(n-j) ^ term(1) ^ 2
    factor = term(1)^2
    Q0 = term(n-d-2) ^ term(1) ^ 2
    Q = mul(mul(factor,factor),Q0)
    assert unit(B) and unit(Q) and coprime(B,Q)
    assert squarefree(B) and squarefree(Q0) and coprime(factor,Q0)
    rho = 2*degree(factor)
    assert 1000*rho == n and not squarefree(Q)
    C0 = base(B,Q)
    Z0 = exact(mul(B,C0)^H,Q)
    GEO = {}
    for a in range(4):
        v = term(j+d-n)^a
        C, D = C0 ^ mul(Q,v), Z0 ^ mul(B,v)
        assert degree(C) == j and degree(D) == d
        assert mul(B,C)^mul(Q,D) == H and unit(C) == unit(D)
        GEO[a] = dict(unit=unit(C),squarefree_both=squarefree(C) and squarefree(D))
    assert GEO[1]['unit'] and GEO[1]['squarefree_both']
    assert not GEO[0]['unit'] and GEO[0]['squarefree_both']
    return {'AP_j1410_d1316':AP, 'GEO_j1411_d1317_rho2':GEO}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("These checks require Python assertions.")
    assert 81**100 < 8192**49
    assert 87**280 < 8192**139
    assert 42**131 * 22**2030 < 87**131 * 21**2030
    assert F(131, 1500*280) > F(3,10000) > F(1,4000)
    for n in range(2000, 30000):
        for j in (7*n//10+1, n):
            d = 14*j//15
            assert (d+2)*200 <= 187*j and 3*n <= 100*(j-d-2)
            L = j+d+1-n
            p = (L+3)//4 - n//1000
            assert 1500*p >= 131*n and 2030*p >= 131*(n+L)
    data = truth_tables(7)
    rows = {n:audit(n,*data) for n in range(3,8)}
    summary = sum(rows.values(), Counter())
    for key in ('AP_nonsquarefree_Q','GEO_nonsquarefree_Q','AP_nonsquarefree_B',
                'GEO_nonsquarefree_B','AP_half','AP_above_half','CRT_full_classes'):
        assert summary[key] > 0
    print(json.dumps(dict(degrees=rows,total=summary,min_slack=margins(),
                          n2000=boundary_2000()),indent=2,sort_keys=True))
