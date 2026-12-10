"""Exact tests of restricted prime fractions and trace characters over F4 and F8."""
from collections import Counter
from functools import cache
from random import Random

def check(bits, modulus):
    q = 1 << bits
    def cmul(a,b):
        u = 0
        while b:
            if b & 1:
                u ^= a
            a <<= 1
            if a & q:
                a ^= modulus
            b >>= 1
        return u
    def trace(a):
        u, x = 0,a
        for _ in range(bits):
            u ^= x
            x = cmul(x,x)
        assert u in (0,1)
        return u
    def scale(f,c):
        out = 0
        i = 0
        while f:
            out |= cmul(f % q,c) << (i*bits)
            f >>= bits
            i += 1
        return out
    @cache
    def mul(a,b):
        s = 0
        while b:
            s ^= scale(a,b%q)
            b >>= bits
            a <<= bits
        return s
    def degree(a):
        return (a.bit_length()-1)//bits
    @cache
    def quotient(a,p):
        t = degree(p)
        out = 0
        while degree(a) >= t:
            k = degree(a)-t
            c = a >> (bits*degree(a))
            out ^= c << (bits*k)
            a ^= scale(p,c) << (bits*k)
        return out,a
    def word(d,p,u):
        return quotient(u << (bits*d),p)[0]
    def sign(p,u,x):
        return 1 - 2*trace(word(1,p,mul(u,x)) % q)
    rng = Random(q)
    counts = []
    for t in (2,3):
        moduli = [p for p in range(q**t,2*q**t)
                  if all(quotient(p,q+x)[1] for x in range(q))]
        pairs = [(p,u) for p in moduli for u in range(1,q**t)]
        assert len(moduli)==(q**t-q)//t
        for d in range(1,2*t+1):
            bins = Counter(word(d,p,u) for p,u in pairs)
            assert max(bins.values()) <= q**max(0,2*t-d)
            if d==2*t:
                assert max(bins.values())==1
            for _ in range(64):
                p,u = rng.choice(pairs)
                x = rng.randrange(q**d)
                top=(mul(word(d,p,u),x) >> (bits*(d-1)))%q
                assert sign(p,u,x)==1-2*trace(top)
            counts.append((t,d,len(pairs),len(bins),max(bins.values())))
        for p in moduli[:3]:
            for z in range(min(30,q**t)):
                assert sum(sign(p,u,z) for u in range(q**t)) == (q**t if z==0 else 0)
            for _ in range(12):
                u,x,y=(rng.randrange(q**t) for _ in range(3))
                assert sign(p,u,x^y) == sign(p,u,x)*sign(p,u,y)
                assert sign(p,u,mul(p,x))==1
        if t==2:
            sample=rng.sample(pairs,12)
            coeff=[rng.choice((-2,-1,0,1,2)) for _ in sample]
            for d in (1,2,3):
                lhs=sum(sum(a*sign(p,u,x) for (p,u),a in zip(sample,coeff))**2 for x in range(q**d))
                rhs=q**d*q**max(0,2*t-d)*sum(a*a for a in coeff)
                assert lhs<=rhs
    print("K size",q,"(t,d,fractions,prefixes,max multiplicity)",counts)

if __name__=="__main__":
    check(2,0b111)
    check(3,0b1011)
