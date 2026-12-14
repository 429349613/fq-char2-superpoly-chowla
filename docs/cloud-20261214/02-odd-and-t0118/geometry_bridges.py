"""Finite checks for the geometric estimates. No global scaling is inferred.
1) joint fixed-D,M two-axis witnesses including nonsquarefree D,M;
2) direct post-lift signs and mask placements on the h-gated all-F ΓΓ table;
3) orthogonality of normalized K3 using the ambient field INCLUDING zero.
"""
from pathlib import Path
from collections import Counter
from itertools import combinations,product
from functools import lru_cache
# Reuse the reviewed polynomial primitives, not the tests or any parameter data.
src=Path(__file__).with_name('geometry_check.py').read_text()
exec(src.split('stats=Counter()')[0])
h=6
def irr(x):return x in factors(x)
def prim(d):return [p for p in mon(d) if irr(p)]
def ssq(x):
    s=q=1
    for P,v in factors(x).items():
        for _ in range(v//2):s=mul(s,P)
        if v%2:q=mul(q,P)
    assert mul(s,s,q)==x
    return s,q
def axischeck():
    r=3
    pi,tau=prim(r)
    Delta=split(mul(pi,tau),1)
    rho=(4,5)
    m=sum(rho); k=m+r-1
    for D,M in [(1,1),(mul(7,7,7),sq(19)),(19,sq(7)),(1,mul(7,7,7))]:
        A=next(x for x in range(1<<deg(M)) if rem(mul(D,x)^h,M)==0)
        B=div(mul(D,A)^h,M)[0]
        R=mul(D,M)
        ps=[[p for p in prim(t) if rem(R,p)] for t in rho]
        for pi1 in (pi,tau):
            assert gcd(R,pi1)==1
            slopes=[]; offsets=[]
            for row,shift in [(D,B),(M,A)]:
                s,q=ssq(row)
                slopes.append(mul(s,q)); offsets.append(split(mul(pi1,q,shift),1))
            # determinant identity (πh/(DM))′, including D=1 or M=1
            det=mul(slopes[1],offsets[0])^mul(slopes[0],offsets[1])
            assert det and mul(sq(det),sq(R))==mul(sq(mul(*slopes)),sq(split(mul(pi1,h,R),1)))
            labs=Counter()
            for U in mon(k):
                zs=[sum(not rem(mul(s,U)^v,p) for p in primes) for s,v,primes in zip(slopes,offsets,ps)]
                quotient,a=div(U^(1<<k),Delta)
                labs[(a,quotient>>m)] += zs[0]*zs[1]
            target=len(ps[0])*len(ps[1])*(1<<(m-sum(rho)))
            assert len(labs)==1<<(r-1) and set(labs.values())=={target},(D,M,pi1,labs,target)
            print('joint',D,M,pi1,len(labs),target)
@lru_cache(None)
def sqdivs(x):
    ps=[p for p in factors(x) if 2<=deg(p)<=4]
    return [mul(1,*u) for j in range(3) for u in combinations(ps,j)]
def B(x):return sum(mu(q) for q in sqdivs(x))
@lru_cache(None)
def ds(x):
    return [mul(1,*sum(([p]*e for p,e in zip(factors(x),v)),[])) for v in product(*(range(e+1) for e in factors(x).values()))]
def bare():
    cnt=Counter()
    for n in range(9,16):
        for X in mon(n):
            if gcd(X,h)!=1:continue
            Y=X^h
            if any(2<=deg(p)<=4 and v>1 for F in (X,Y) for p,v in factors(F).items()):
                cnt['square tail']+=1;continue
            for D in ds(X):
                if deg(D)>n//2:continue
                for M in ds(Y):
                    if deg(M)!=deg(D):continue
                    A=div(X,D)[0];m=div(Y,M)[0]
                    assert gcd(h,mul(D,A,M,m))==1
                    t=0;cnt['gated rows']+=1
                    def check(key,U,V,H,P,sign):
                        # post-lift: M1=H, M2=P divides F, μ(F) intact
                        nonlocal t
                        F,rem1=div(mul(U,V)^h,H)
                        assert not rem1 and not rem(F,P) and deg(U)>deg(H)
                        assert gcd(mul(U,V,H),h)==1
                        cnt[key]+=1;t+=sign*mu(V)*mu(F)
                    for q in sqdivs(D)[1:]:check('T1',M,m,div(D,q)[0],q,-1)
                    for q in sqdivs(M)[1:]:check('T2',D,A,div(M,q)[0],q,-B(D))
                    b=B(D)*B(M)
                    for q in sqdivs(A)[1:]:check('T3',mul(D,q),div(A,q)[0],M,1,-b)
                    for u,v in product(sqdivs(A),sqdivs(m)[1:]):
                        if deg(u)>deg(v):
                            check('T4-A',mul(D,u),div(A,u)[0],mul(M,v),1,-b)
                        elif deg(u)<deg(v):
                            check('T4-0' if u==1 else 'T4-B',mul(M,v),div(m,v)[0],mul(D,u),1,-b)
                        else:
                            p=max(factors(v))
                            check('T4-C',mul(D,u),div(A,u)[0],mul(M,div(v,p)[0]),p,b)
                    t+=b*B(A)*B(m)*mu(A)*mu(m)
                    assert t==mu(A)*mu(m)
    print('bare',dict(cnt))
    assert len(cnt)==9
def k3():
    for r in range(2,6):
        p=prim(r)[0];q=1<<r
        e=lambda x:(-1)**trace(rem(x,p),p)
        kl=[sum(e(x^y^mul(z,fp(mul(x,y),q-2,p))) for x in range(1,q) for y in range(1,q)) for z in range(q)]
        for a in range(1,q):
            c=sum(u*kl[rem(mul(a,i),p)] for i,u in enumerate(kl))
            assert c==(q**3*(a==1)-q*q-q),(q,a,c)
        print('K3 all-x',q,kl[0],q-1)
if __name__=='__main__':
    axischeck();bare();k3()
