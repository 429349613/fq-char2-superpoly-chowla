"""Independent exact replay of the long-axis triangular Bessel map in F2[T].
Finite examples exercise the map (not asymptotic decay). No external packages.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

def deg(p): return p.bit_length()-1
def mon(d): return range(1<<d,2<<d)
def div(a,b):
    assert b
    q=0
    while a>=1<<deg(b):
        j=deg(a)-deg(b)
        q^=1<<j
        a^=b<<j
    return q,a
def rem(a,b): return div(a,b)[1]
def exact(a,b):
    q,r=div(a,b)
    assert not r
    return q
def gcd(a,b):
    while b: a,b=b,rem(a,b)
    return a
def mul(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1
        a<<=1
    return z
def prod(xs):
    v=1
    for x in xs:v=mul(v,x)
    return v
def axis(a):
    q=0
    for i in range((deg(a)+1)//2):
        q|=((a>>(2*i+1))&1)<<i
    return q
@lru_cache(None)
def primes(k):
    return [a for a in mon(k) if all(rem(a,b) for j in range(1,k//2+1) for b in mon(j))]
def inv(a,b):
    assert gcd(a,b)==1
    return next(t for t in range(1<<deg(b)) if rem(mul(a,t),b)==1)

def run(q,s,ell,r,a,check_e=False):
    h=6
    D=prod([q,s,s]);d=deg(D)
    k=(a+r-1)//2;m=a-k
    L=d-deg(s)+k
    assert a+r==2*k+1 and r<a and gcd(D,h)==1 and gcd(q,axis(q))==1
    assert r+ell<deg(q)
    C=Counter()
    print(f'case q={q},s={s},d={d},ell={ell},r={r},a={a},k={k},m={m}')
    Ms={M:exact(mul(rem(mul(h,inv(D,M)),M),D)^h,M) for M in mon(ell) if gcd(M,mul(h,D))==1}
    ps=[p for p in primes(r) if rem(D,p)]
    buckets=defaultdict(set)
    U={p:[axis(mul(X,p)) for X in mon(a)] for p in ps}
    for p in ps:
        assert len({axis(mul(p,v)) for v in mon(r)})==1<<r
        assert set(Counter(U[p]).values())=={1<<m}
        assert set(U[p])==set(mon(k))
        C['axes']+=1
    for p,t in product(ps,repeat=2):
        if p==t:continue
        delta=axis(mul(p,t))
        j=deg(delta)
        sig=r-1-j
        C['pairs']+=1
        if sig:C['infty']+=1
        if gcd(q,delta)>1:C['q_delta']+=1
        assert len(set(zip(U[p],U[t])))==1<<a
        bd=lambda u: (rem(u,delta),u>>(k-sig))
        mapping=defaultdict(set)
        for x,y in zip(U[p],U[t]):mapping[bd(x)].add(bd(y))
        assert len(mapping)==1<<(r-1) and all(len(im)==1 for im in mapping.values())
        reps={bd(x):x for x in mon(k)}
        for M,h2 in Ms.items():
            if not rem(M,p):
                C['excluded_pi_div_M']+=1
                continue
            vp=axis(prod([q,h2,p]))
            for code,U0 in reps.items():
                sq=mul(s,q)
                C0=mul(sq,U0)^vp
                assert deg(C0)==L
                g=gcd(C0,mul(sq,delta))
                assert g==gcd(C0,mul(s,delta))
                R=exact(mul(sq,delta),g)
                C0r=exact(C0,g)
                ray=lambda X:(rem(X,R),X>>(deg(X)-sig))
                y=ray(C0r)
                assert not rem(prod([C0,C0,M])^prod([axis(q),axis(q),p,h]),q)
                which=(delta,g)
                assert y not in buckets[which],(q,s,M,p,t,delta,g,U0,y)
                buckets[which].add(y)
                if g>1:C['nonunit_g']+=1
                C['joint_rays']+=1
                if check_e or C['joint_rays']<=10:
                    for z in range(1<<m):
                        X=C0^prod([sq,delta,z])
                        assert gcd(X,mul(sq,delta))==g
                        assert ray(exact(X,g))==y
                        C['coset_points']+=1
    # Direct check of simultaneous energy <= full ray energy, with witnesses
    # of three degrees. Degree choices here test the finite identities only.
    if check_e:
        for (delta,g),image in buckets.items():
            R=exact(prod([s,q,delta]),g)
            sig=r-1-deg(delta)
            l=L-deg(g)
            assert l==deg(R)+sig+m
            rho=(2,3,6)
            full={};left=[]
            if sum(rho)>l: continue
            goodps=[[p for p in primes(t) if rem(prod([s,q,delta]),p)] for t in rho]
            if not all(goodps):continue
            for t in rho:
                if any(rem(delta,p)==0 for p in primes(t)):C['discarded_shared_degrees']+=1
            # Direct U-coset witness counts via all monics in a ray.
            w=l-sum(rho)
            if w>=deg(q):continue
            for a0 in mon(l):
                if gcd(a0,R)>1:continue
                key=(rem(a0,R),a0>>(l-sig))
                if key not in full:full[key]=[0,0]
                full[key][0]+=1
                full[key][1]+=prod_int([sum(rem(a0,p)==0 for p in ls) for ls in goodps])
            assert set(c[0] for c in full.values())=={1<<m}
            assert image<=full.keys()
            direct=Counter()
            for tpl in product(*goodps):
                for W in mon(w):
                    if gcd(W,R)>1:continue
                    a0=prod([*tpl,W])
                    direct[(rem(a0,R),a0>>(l-sig))]+=1
            assert all(direct[key]==row[1] for key,row in full.items())
            zsum=sum(direct.values())
            energy=lambda L0:sum((direct[key]*len(full)-zsum)**2 for key in L0)
            ratio=F(energy(image),energy(full) or 1)
            assert ratio<=1
            if energy(image)>0:C['positive_energy']+=1
            C['full_ray_classes']+=len(full)
            C['nonzero_witnesses']+=zsum
        assert C['positive_energy']>0
    assert C['joint_rays']>0
    print(C)
    return C

def prod_int(xs):
    z=1
    for x in xs:z*=x
    return z
def corners():
    for d,l in [(F(3,7),F(2,7)),(F(7,15),F(1,3)),(F(5,11),F(4,11))]:
        G=3*d-l-1
        r=G+F(1,100)
        a=1-d-l
        m=(a-r)/2
        exp=d-l-m-r
        old=(1-5*d+4*l)/4
        print(f'd={d},l={l},G={G},r={r},m={m},q-gap={d-l-r},old={old},Bessel={exp}')
        assert exp==-F(1,200) and r>0 and r<d-l and m>0 and m<a
if __name__=='__main__':
    corners()
    C=Counter()
    C+=run(primes(7)[0],1,2,4,7,True)
    C+=run(prod([7,primes(7)[0]]),7,3,5,8)
    C+=run(primes(12)[0],1,4,6,9)
    C+=run(primes(10)[0],1,4,4,7)
    assert min(C[k] for k in ('nonunit_g','q_delta','infty','excluded_pi_div_M'))>0
    print('PASS',C)
