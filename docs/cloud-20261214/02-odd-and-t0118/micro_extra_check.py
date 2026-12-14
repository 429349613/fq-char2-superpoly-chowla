"""Exact tests of §§6–8, in small finite examples. No analytic assertion."""
from pathlib import Path
import runpy
for name, obj in runpy.run_path(str(Path(__file__).with_name("micro_check.py"))).items():
    if not name.startswith("_"):
        globals()[name] = obj
h = 6

def astar(D,M):
    if M == 1:return 0
    return rem(mul(h,inv(D,M)),M)

def semi():
    C=Counter()
    for q in [7,11,13,19,25,31,37,prod([7,11])]:
        for s in [1,q]:
            for ell in range(2,7):
                D=prod([q,s,s])
                a=9;r=4;k=(a+r-1)//2
                ps=[p for p in primes(r) if rem(D,p)]
                buckets=defaultdict(Counter)
                for p,t in product(ps,repeat=2):
                    if p==t:continue
                    delta=axis(mul(p,t))
                    sig=r-1-deg(delta)
                    reps={(rem(u,delta),u>>(k-sig)):u for u in mon(k)}
                    assert len(reps)==(1<<(r-1))
                    for M in mon(ell):
                        if gcd(M,prod([D,h,p]))!=1:continue
                        hh=exact(mul(D,astar(D,M))^h,M)
                        vp=axis(prod([p,q,hh]))
                        labels=set()
                        for u in reps.values():
                            P=prod([s,q,u])^vp
                            g=gcd(P,prod([s,q,delta]))
                            R=exact(prod([s,q,delta]),g)
                            y=exact(P,g)
                            ray=(rem(y,R),y>>(deg(y)-sig))
                            assert not rem(prod([P,P,M])^prod([axis(q),axis(q),p,h]),q)
                            assert (g,ray) not in labels
                            labels.add((g,ray))
                            buckets[delta,g][ray]+=1
                            C["rays"]+=1
                for bag in buckets.values():
                    assert max(bag.values())<=1<<max(0,r+ell-deg(q))
                    C["buckets"]+=1
                    C["collision_classes"]+=sum(z>1 for z in bag.values())
                    C["nontrivial_G"]+=int(len(bag)>1)
    assert C["collision_classes"]
    print("semi-diagonal",C)

@lru_cache(None)
def factors(v):
    for k in range(1,deg(v)//2+1):
        for p in primes(k):
            w,x=div(v,p)
            if x==0:return (p,)+factors(w)
    return () if v==1 else (v,)
@lru_cache(None)
def mu(v):
    fs=factors(v)
    return (-1)**len(fs) if len(fs)==len(set(fs)) else 0
@lru_cache(None)
def divisors(v):
    if v==1:return (1,)
    fs=factors(v)
    return tuple(sorted({prod(f for f,j in zip(fs,bits) if j) for bits in product([0,1],repeat=len(fs))}))
@lru_cache(None)
def masks(v):
    return tuple(e for e in divisors(v) if e!=1 and mu(e) and len(factors(e))<=2 and all(2<=deg(p)<=4 for p in factors(e)))
@lru_cache(None)
def U(v):
    return 1+sum(mu(e) for e in masks(v))
def four():
    C=Counter()
    for n in [9,10,11,12,13,14]:
        for X in mon(n):
            Y=X^h
            if gcd(X,h)!=1:continue
            if any(factors(V).count(p)>=2 and 2<=deg(p)<=4 for V in (X,Y) for p in factors(V)):
                C["excluded_square"]+=1
                continue
            direct=Counter(); regroup=Counter()
            for D in divisors(X):
                A=exact(X,D)
                for M in divisors(Y):
                    B=exact(Y,M)
                    i=deg(D);j=deg(M)
                    if max(i,j)>n//2:continue
                    s=mu(A)*mu(B)
                    ts=(1-U(D),U(D)*(1-U(M)),U(D)*U(M)*(1-U(A)),U(D)*U(M)*U(A)*(1-U(B)))
                    assert sum(ts)+U(D)*U(M)*U(A)*U(B)==1
                    for idx,t in enumerate(ts):
                        direct[idx,i,j]+=s*t
                        C["T"+str(idx+1)]+=bool(s*t)
                    C["input"]+=1
            for D in divisors(X):
                A=exact(X,D)
                for M in divisors(Y):
                    B=exact(Y,M)
                    i=deg(D);j=deg(M)
                    s=mu(A)*mu(B)
                    for E in masks(A):
                        if max(i+deg(E),j)<=n//2:regroup[0,i+deg(E),j]-=s
                    for E in masks(B):
                        if max(i,j+deg(E))<=n//2:regroup[1,i,j+deg(E)]-=s*U(D)
                    for E in masks(D):
                        if max(i-deg(E),j)<=n//2:regroup[2,i-deg(E),j]-=s*U(exact(D,E))*U(M)
                    for E in masks(M):
                        if max(i,j-deg(E))<=n//2:regroup[3,i,j-deg(E)]-=s*U(exact(M,E))*U(D)*U(A)
            assert direct==regroup
    assert all(C[f"T{i}"]>0 for i in (1,2,3,4))
    print("four-way",C)
def joint():
    r=4;m=5;a=2*m+r-1;k=a-m
    C=Counter()
    for q0,s0,q1,s1 in [(1,1,1,1),(37,11,41,7),(37,37,41,1),(1,11,41,7)]:
        M=prod([s0,s0,q0]);D=prod([s1,s1,q1])
        h0=astar(D,M); h1=exact(mul(D,h0)^h,M)
        for p,t in product(primes(r),repeat=2):
            if p==t:continue
            delta=axis(mul(p,t))
            pp0=[P for P in primes(2) if rem(mul(delta,M),P)]
            pp1=[P for P in primes(3) if rem(mul(delta,D),P)]
            if not pp0 or not pp1:continue
            v0=axis(prod([p,q0,h0]));v1=axis(prod([p,q1,h1]))
            L0=mul(s0,q0);L1=mul(s1,q1)
            assert (mul(L1,v0)^mul(L0,v1))!=0
            if delta==1:C["constant_delta"]+=1
            z={u:sum(rem(mul(L0,u)^v0,P)==0 for P in pp0)*sum(rem(mul(L1,u)^v1,P)==0 for P in pp1) for u in mon(k)}
            totals=Counter()
            for y in mon(a):
                u=axis(mul(p,y));v=axis(mul(t,y))
                totals[v]+=z[u]
                C["parameters"]+=1
            assert len(totals)==1<<k and set(totals.values())=={len(pp0)*len(pp1)}
            C["conditional_classes"]+=len(totals)
    print("simultaneous exact conditional CRT",C)
if __name__=="__main__":
    semi()
    four()
    joint()
    print("PASS (finite identities, not analytic bounds)")
