"""Independent polynomial-sign test of long axes. No external package.
Predeclared: mu(Y^2+TC^2) divided by simple local signs is constant on
each T^2 sqfull(C)^2 class for every deg Y<=deg C. A zero ratio is permitted
only if both sides are identically zero in that class. Separately, the actual
axis F must match the sign after removing the squarefree multiplier pi*q.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from hashlib import sha256
from pathlib import Path
def deg(x):return x.bit_length()-1
def mon(n):return range(1<<n,2<<n)
def mul(a,*rest):
    for b in rest:
        x=0
        while b:
            if b&1:x^=a
            a<<=1;b>>=1
        a=x
    return a
def div(x,m):
    t=0
    while x and deg(x)>=deg(m):
        r=deg(x)-deg(m)
        x^=m<<r;t|=1<<r
    return t,x
def rem(x,m):return div(x,m)[1]
def gcd(x,y):
    while y:x,y=y,rem(x,y)
    return x
def sq(x):return mul(x,x)
def split(x,j):
    return sum((((x>>j)>>(2*i))&1)<<i for i in range((deg(x)+2)//2))
def fp(x,e,p):
    t=1
    while e:
        if e&1:t=rem(mul(t,x),p)
        x=rem(sq(x),p);e>>=1
    return t
@lru_cache(None)
def mu(x):
    if gcd(x,split(x,1))!=1:return 0
    # parity of fixed subspace dimension of Frobenius
    basis={}
    for j in range(deg(x)):
        col=rem(1<<(2*j),x)^(1<<j)
        while col:
            b=deg(col)
            if b not in basis:
                basis[b]=col;break
            col^=basis[b]
    return (-1)**(deg(x)-len(basis))
@lru_cache(None)
def factors(x):
    ps=[]
    for i in range(1,deg(x)//2+1):
        for p in mon(i):
            while not rem(x,p):
                ps.append(p);x=div(x,p)[0]
    if x>1:ps.append(x)
    return Counter(ps)
@lru_cache(None)
def trace(x,p):
    a=0
    for j in range(deg(p)):
        a^=x;x=rem(sq(x),p)
    assert a in (0,1)
    return a
@lru_cache(None)
def loc(p,d,e,y):
    if not e:return 0
    q=1<<deg(p)
    root=fp(fp(2,q//2,p),q//2,p) # sigmaRootK = fourth root, upstream Part27a3A:69
    power=mul(root,d)^y
    z=rem(mul(power,power,power,fp(mul(d,d,fp(e,q//2,p)),q-2,p)),p)
    return (-1)**trace(z,p)
stats=Counter()
record={}
def row(C,E,value):
    assert deg(E)<=deg(C)
    sign=1
    R=4
    for p,v in factors(C).items():
        if v>1:
            for _ in range(v):R=mul(R,p,p)
        else:
            sign*=loc(p,rem(split(C,1),p),rem(E,p),rem(split(E,1),p))
    stats["row"]+=1
    if not sign:
        stats["pole"]+=1;assert not value;return
    k=(C,rem(E,R))
    if k in record:
        stats["collision"]+=1
        stats["squarefull_collision"]+=R!=4
    v=sign*value
    assert v==record.setdefault(k,v),(C,E,sign,value,k,record[k])
for d in range(2,8):
    for C in mon(d):
        for E in range(1<<(d+1)):
            row(C,E,mu(sq(E)^(sq(C)<<1)))
print("exhaustive",dict(stats))
stats.clear();record.clear()
for ell,r,a,d in [(2,4,7,7),(2,5,8,8),(3,4,9,8)]:
    h=6;k=(a+r-1)//2;m=a-k
    assert r+ell<d and r>=m
    # squarefree slopes plus p^3 collision (same p inside q and s)
    for s in (1,11):
        Q=next(u for u in mon(d) if gcd(u,h)==1 and gcd(u,7)==1 and mu(u) and (s==1 or rem(u,s)==0))
        D=mul(Q,s,s)
        M=next(u for u in mon(ell) if gcd(u,mul(h,D))==1)
        x0=next(x for x in range(1<<ell) if not rem(mul(x,D)^h,M))
        h2=div(mul(x0,D)^h,M)[0]
        for p in mon(r):
            if len(factors(p))!=1 or p not in factors(p) or gcd(p,D)>1:continue
            for X in mon(a):
                F=mul(D,X)^h2
                if not rem(F,p):continue
                Y=mul(p,Q,F)
                C=split(Y,1);E=split(Y,0)
                assert deg(C)==d+deg(s)+k
                assert C==mul(s,Q,split(mul(p,X),1))^split(mul(p,Q,h2),1)
                assert mu(Y)==mu(p)*mu(Q)*mu(F)
                row(C,E,mu(Y))
print("long-axis",dict(stats))
for f in sorted(Path(__file__).parent.joinpath("geometry-src").glob("*.txt")):
    print(sha256(f.read_bytes()).hexdigest(),f.name)
