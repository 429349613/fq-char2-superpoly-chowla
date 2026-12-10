"""Exhaust the genuine two-row signed witnesses in both natural height windows over F4."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations

from verify_marked_prime_moments import Ring


def check():
    k = Ring(2)

    @cache
    def quotient(f, p):
        q = 0
        while f and k.deg(f) >= k.deg(p):
            n = k.deg(f)
            top = f >> (2 * n)
            shift = 2 * (n - k.deg(p))
            f ^= k.mul(top, p) << shift
            q ^= top << shift
        return q, f

    @cache
    def primes(degree):
        return tuple(k.irreducibles(degree))

    @cache
    def factors(f):
        if f < 4:
            return ()
        for d in range(1, k.deg(f) // 2 + 1):
            for p in primes(d):
                q, r = quotient(f, p)
                if r == 0:
                    return (p, *factors(q))
        return (f,)

    @cache
    def mean_data(f):
        fs = factors(f)
        sign = (-1) ** len(fs)
        cnt = Counter(fs)
        repeated_degree = sum(k.deg(p) * i for p, i in cnt.items() if i > 1)
        return (sign if f and not repeated_degree else 0, sign if f else 0, repeated_degree)

    @cache
    def marker_set(f, t):
        return frozenset(p for p in primes(t) if quotient(f, p)[1] == 0)

    totals = Counter()
    for A in (4, 5):
        B, r, t, u = 1, 1, 2, 1
        h = 6 if A == 4 else k.mul(6, 4**6 + 2)
        assert ((A+r) % 2 == 1 and k.deg(h)<A+B) or ((A+r) % 2 == 0 and k.deg(h)==A+B+1)
        layer = list(k.monics(A))
        d, m = (A+r)//2, A-(A+r)//2
        for b, c in combinations(k.monics(B), 2):
            rows = (b,c)
            gs = [s if quotient(h,s)[1] == 0 else 1 for s in rows]
            core = [quotient(s,g)[0] for s,g in zip(rows,gs)]
            offset = [quotient(h,g)[0] for g in gs]
            for pi in primes(r):
                if pi in rows:
                    continue

                def axis(z):
                    return k.odd(k.mul(pi,z))

                det = k.mul(c,axis(k.mul(b,h))) ^ k.mul(b,axis(k.mul(c,h)))
                if not det:
                    continue
                steps = [k.mul(pi,k.mul(x,x)) for x in range(4**m)]
                weights, bad, signs, tails = {}, {}, {}, [0, 0]
                for a in layer:
                    y = [k.mul(s,a)^h for s in rows]
                    raw = [axis(k.mul(s,v)) for s,v in zip(rows,y)]
                    assert raw == [k.mul(s,axis(a))^axis(k.mul(s,h)) for s in rows]
                    assert all(z in k.monics(d+B) for z in raw)
                    primitive = [axis(k.mul(s,k.mul(s,a)^z)) for s,z in zip(core,offset)]
                    assert raw == [k.mul(g,z) for g,z in zip(gs,primitive)]
                    sg = [mean_data(z) for z in y]
                    signs[a] = (sg[0][0]*sg[1][0],sg[0][1]*sg[1][1])
                    counts = [marker_set(raw[0],t),marker_set(raw[1],u)]
                    weights[a] = len(counts[0])*len(counts[1])
                    assert weights[a] <= (d+B)**2
                    square_bad = [mean_data(z)[2] > 1 for z in primitive]
                    for i in (0,1):
                        tails[i] += square_bad[i]
                    bad[a] = bool(counts[0] & marker_set(raw[1],t) or any(square_bad) or
                                  any(quotient(z,pi)[1] == 0 for z in primitive))
                e = Fraction(max(tails),len(layer))
                prob = Fraction(sum(bad.values()),len(layer))
                bound = Fraction(k.deg(det)//t,4**t) + 2*(e+Fraction(1,4**r))
                assert prob <= bound
                bad_mass = sum(weights[a] for a in layer if bad[a])
                assert bad_mass <= (d+B)**2*len(layer)*bound
                groups = {}
                for a in layer:
                    key = min(a^z for z in steps)
                    groups.setdefault(key, []).append(a)
                collapsed = [0, 0]
                max_good = [0, 0]
                for orbit in groups.values():
                    assert len(orbit) == len(steps)
                    W = weights[orbit[0]]
                    assert all(weights[a] == W for a in orbit)
                    for j in (0,1):
                        signed = sum(signs[a][j] for a in orbit)
                        collapsed[j] += W*signed
                        if W and any(not bad[a] for a in orbit):
                            max_good[j] = max(max_good[j],abs(signed))
                for j in (0,1):
                    direct = sum(weights[a]*signs[a][j] for a in layer)
                    assert direct == collapsed[j]
                    assert abs(direct)*len(steps) <= max_good[j]*sum(weights.values()) + len(steps)*bad_mass
                    totals["nonzero signed sums"] += int(direct != 0)
                totals["axes at retained pairs"] += 1
                totals["nonprimitive slope cases"] += int(gs != [1,1])
                totals["base points"] += len(layer)
                totals["marked good points"] += sum(not bad[a] and weights[a]>0 for a in layer)
                totals["marked bad points"] += sum(bad[a] and weights[a]>0 for a in layer)
    assert all(totals[k] > 0 for k in ("marked good points", "marked bad points", "nonprimitive slope cases",
                                        "nonzero signed sums"))
    print("F4 exact two-row witness, squarefull and signed-axis checks:", dict(totals))


if __name__ == "__main__":
    check()
