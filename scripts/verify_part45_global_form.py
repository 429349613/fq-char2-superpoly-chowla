"""Exact checks on the original monic layers, including class and square-head normalization."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_marked_prime_moments import Ring


def check(width, A, B, shifts):
    ring = Ring(width)
    q, mul, monics = ring.q, cache(ring.mul), ring.monics
    long, short = list(monics(A)), list(monics(B))

    def monic(f):
        lc = f >> (width * ring.deg(f))
        return mul(f, next(i for i in range(1,q) if ring.scalar(i,lc)==1))

    def divmod_monic(x, p):
        quotient = 0
        while x and ring.deg(x) >= ring.deg(p):
            j = ring.deg(x)-ring.deg(p)
            digit = (x >> (width * ring.deg(x))) << (width*j)
            quotient ^= digit
            x ^= mul(digit, p)
        return quotient, x

    def quotient(x, p):
        result, remainder = divmod_monic(x, p)
        assert not remainder
        return result

    @cache
    def gcd(x, y):
        while y:
            y = monic(y)
            x, y = y, divmod_monic(x,y)[1]
        return monic(x)

    primes = sorted(p for d in range(1, (A+B+1)//2+1) for p in ring.irreducibles(d))

    @cache
    def factor(f):
        f = monic(f)
        factors = []
        for p in primes:
            if 2*ring.deg(p)>ring.deg(f):
                break
            while not divmod_monic(f,p)[1]:
                factors.append(p)
                f=quotient(f,p)
        if ring.deg(f)>0:
            factors.append(f)
        return tuple(factors)

    @cache
    def mu(f):
        if not f:
            return 0
        factors = factor(f)
        return (-1)**len(factors) if len(set(factors))==len(factors) else 0

    @cache
    def lam(f):
        return (-1)**len(factor(f)) if f else 0

    @cache
    def split(e):
        root = core = 1
        for p, multiplicity in Counter(factor(e)).items():
            for _ in range(multiplicity//2):
                root = mul(root,p)
            if multiplicity%2:
                core = mul(core,p)
        assert e==mul(mul(root,root),core)
        return root,core

    @cache
    def square_head(f, cutoff):
        return sum(mu(quotient(f,mul(d,d))) for k in range(cutoff+1)
                   for d in monics(k) if not divmod_monic(f,mul(d,d))[1])

    tally = Counter()
    # Integer fourth roots of unity keep unnormalized sums exact on these finite layers.
    alpha = {a:(1,1j,-1,-1j)[(a ^ (a>>2))%4] for a in long}
    beta = {b:(-1j,-1,1j,1)[(b ^ (b>>1))%4] for b in short}
    pairs = [ring.irreducibles(d) for d in (A,B)]
    for h in shifts:
        def label(b):
            g = gcd(b,h)
            e = quotient(b,g)
            root, _ = split(e)
            return g, root, divmod_monic(e,g)[1]

        labels = {b:label(b) for b in short}
        for f in (mu,lam):
            direct = sum(alpha[a]*beta[b]*f(mul(a,b)^h) for a,b in product(long,short))
            for G,J in ((0,0),(0,1),(1,0),(B,B)):
                observed = {b for b,(g,s,v) in labels.items() if ring.deg(g)<=G and ring.deg(s)<=J}
                kept = sum(alpha[a]*beta[b]*f(mul(a,b)^h) for a,b in product(long,observed))
                real = imag = Fraction(0)
                for g,s,v in {labels[b] for b in observed}:
                    D=B-ring.deg(g)-2*ring.deg(s)
                    s2,H = mul(s,s),quotient(h,g)
                    inner=0j
                    for Q in monics(D):
                        e=mul(s2,Q)
                        b=mul(g,e)
                        if labels[b]!=(g,s,v):
                            continue
                        assert gcd(s,H)==gcd(Q,H)==1 and abs(mu(Q))==1
                        for a in long:
                            weight=f(g)
                            if f is mu and gcd(g,mul(a,v)^H)!=1:
                                weight=0
                            inner += alpha[a]*beta[b]*weight*f(mul(a,e)^H)
                    # Core average denominator q^(A+D). Label mass is q^(D-B).
                    mass=Fraction(q**D,q**B)
                    real += mass*Fraction(int(inner.real),q**(A+D))
                    imag += mass*Fraction(int(inner.imag),q**(A+D))
                assert (real*q**(A+B),imag*q**(A+B))==(int(kept.real),int(kept.imag))
                discarded=direct-kept
                assert int(discarded.real)**2 + int(discarded.imag)**2 <= ((q**B-len(observed))*q**A)**2
                if G==B and J==B: assert direct==kept
                tally["class bounds"]+=1
            prime_sum = sum(f(mul(P,Q)^h) for P,Q in product(*pairs))
            source_sum = sum(f(mul(a,b)^h) for a,b in product(long,short)
                             if len(factor(a))==len(factor(b))==1)
            assert Fraction(source_sum,q**(A+B))*Fraction(q**(A+B),len(pairs[0])*len(pairs[1])) == Fraction(prime_sum,len(pairs[0])*len(pairs[1]))
            tally["prime averages"]+=1

        selected=short[:min(4,len(short))]
        marker_primes=ring.irreducibles(1)
        for pi in marker_primes:
            for b,c in product(selected,repeat=2):
                values=[]
                for a in long:
                    ws=[]
                    outs=[]
                    for slope in (b,c):
                        s,Q=split(slope)
                        output=mul(a,slope)^h
                        assert output
                        conduct=mul(mul(s,Q),ring.odd(mul(pi,a))) ^ ring.odd(mul(pi,mul(Q,h)))
                        assert conduct==ring.odd(mul(mul(pi,Q),output))
                        ws.append(sum(not divmod_monic(conduct,l)[1] for l in marker_primes))
                        outs.append(output)
                    w=ws[0]*ws[1]
                    F,T=outs
                    exact=lam(F)*lam(T)
                    full=square_head(F,ring.deg(F)//2)*square_head(T,ring.deg(T)//2)
                    assert exact==full
                    values.append((w,exact,square_head(F,0)*square_head(T,0),full))
                assert sum(w*z for w,z,_,_ in values)==sum(w*z for w,_,_,z in values)
                tally["nonzero weighted tail examples"]+=sum(w!=0 and x!=y for w,x,y,_ in values)
                tally["marker pairs"]+=1
    assert tally["nonzero weighted tail examples"]>0
    return tally


if __name__=="__main__":
    totals=Counter()
    for width in (1,2):
        q=2**width
        # The repeated-factor shift distinguishes the Liouville class weight
        # from the Möbius weight. The last F4 target is genuinely nonmonic.
        shifts={1,q,q*q,q**6+q+1,(q-1)*q**6+q*q}
        totals.update(check(width,3,2,sorted(shifts)))
    print(dict(totals))
