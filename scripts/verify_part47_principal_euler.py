"""Check principal character series on actual monic layers in F2[X] and F4[X]."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_marked_prime_moments import Ring


def check(width, max_degree):
    ring = Ring(width)
    q = ring.q
    primes = sorted(p for d in range(1, max_degree//2+1) for p in ring.irreducibles(d))

    @cache
    def factors(f):
        for p in primes:
            if 2*ring.deg(p) > ring.deg(f):
                break
            if not ring.rem(f, p):
                rem, quotient = f, 0
                while rem and ring.deg(rem)>=ring.deg(p):
                    lead=rem >> (width*ring.deg(rem))
                    digit=lead << (width*(ring.deg(rem)-ring.deg(p)))
                    quotient ^= digit
                    rem ^= ring.mul(digit,p)
                assert rem == 0 and ring.mul(quotient,p) == f
                return (p,) + factors(quotient)
        return (f,) if ring.deg(f)>0 else ()

    first, second = ring.irreducibles(1)[:2]
    degree_two = ring.irreducibles(2)[0]
    moduli = (1, first, ring.mul(first,first), ring.mul(first,second),
              ring.mul(ring.mul(first,first),degree_two))
    for m in moduli:
        support=set(factors(m))
        poly=[1]+[0]*max_degree
        for p in support:
            d=ring.deg(p)
            for j in range(max_degree,d-1,-1):
                poly[j] -= poly[j-d]
        counts, mobius, liouville = [],[],[]
        for n in range(max_degree+1):
            # Test coprimality against m directly, independently of its factor support.
            def eligible(f):
                x, y=f,m
                while y:
                    lc=y >> (width*ring.deg(y))
                    inv=next(i for i in range(1,q) if ring.scalar(i,lc)==1)
                    y=ring.mul(y,inv)
                    x,y=y,ring.rem(x,y)
                return ring.deg(x)==0

            layer=[f for f in ring.monics(n) if eligible(f)]
            counts.append(len(layer))
            nonlinear=[Counter(factors(f)) for f in layer]
            mobius.append(sum((-1)**sum(v.values()) for v in nonlinear if all(e==1 for e in v.values())))
            liouville.append(sum((-1)**sum(v.values()) for v in nonlinear))
            assert counts[n]-(q*counts[n-1] if n else 0)==poly[n]
            assert sum(poly[i]*mobius[n-i] for i in range(n+1)) == (1 if n==0 else -q if n==1 else 0)
            assert sum(counts[i]*liouville[n-i] for i in range(n+1)) == (counts[n//2] if n%2==0 else 0)
    return len(moduli)*(max_degree+1)


if __name__=="__main__":
    count=check(1,10)+check(2,5)
    print(f"{count} complete principal-character layers: L, inverse L and Liouville identities verified.")
