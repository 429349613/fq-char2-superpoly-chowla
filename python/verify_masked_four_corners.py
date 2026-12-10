"""Enumerate the exact output-layer identity for four translated polynomials."""

from functools import cache
from itertools import product
from math import prod
from random import Random

from verify_marked_prime_moments import Ring


def check(width, depth):
    ring = Ring(width)
    q = ring.q
    rng = Random(width + 41*depth)
    words = range(q**depth)
    primes = [p for k in range(1, (depth-1)//2 + 1) for p in ring.irreducibles(k)]

    @cache
    def values(f):
        if f in (0, 1):
            return f, f
        for p in primes:
            if 2*ring.deg(p) > ring.deg(f):
                break
            quo, rem = 0, f
            while rem and ring.deg(rem) >= ring.deg(p):
                k = ring.deg(rem)
                lead = (rem >> (width*k)) << (width*(k-ring.deg(p)))
                rem ^= ring.mul(lead, p)
                quo ^= lead
            if not rem:
                m, l = values(quo)
                return -m if ring.rem(quo,p) else 0, -l
        return -1, -1

    count = 0
    compatible_cases = 0
    samples = [tuple(rng.randrange(len(words)) for _ in range(4)) for _ in range(16)]
    samples += [tuple((a ^ t) for a in (0,1,q,q^1)) for t in list(words)[::max(1,len(words)//8)]]
    samples += [(0,0,0,0),(1,1,1,1),(q,q^1,q,q^1)]
    for shifts, ell, scalar in product(samples, range(depth), range(1,q)):
        offsets = [v^shifts[0] for v in shifts]
        expected = all(ring.deg(v)<ell for v in offsets)
        occupied = [u for u in words
                    if all(ring.deg(u^z)==ell and (u^z)>>(width*ell)==scalar for z in shifts)]
        assert len(occupied) == (q**ell if expected else 0)
        if expected:
            compatible_cases += 1
            ys = {ring.mul(scalar,g)^shifts[0] for g in ring.monics(ell)}
            assert ys == set(occupied)
            inv = next(t for t in range(q) if ring.scalar(t,scalar)==1)
            for i in (0,1):
                direct = sum(prod(values(u^z)[i] for z in shifts) for u in occupied)
                monic = sum(prod(values(g^ring.mul(inv,v))[i] for v in offsets)
                            for g in ring.monics(ell))
                assert monic == direct
        count += 1
    return count, compatible_cases


if __name__ == "__main__":
    for w in (1,2):
        print("q, tested four-corner layers, occupied layers:", 1<<w, *check(w, 4))
