"""Finite replay of the generalized low-seam simultaneous axis algebra."""
from functools import lru_cache
from random import Random
R=Random(20261214)
def deg(a): return a.bit_length()-1
def mul(a,b):
    y=0
    while b:
        if b&1:y^=a
        b>>=1;a<<=1
    return y
def divmod2(a,b):
    q=0
    while a and deg(a)>=deg(b):
        k=deg(a)-deg(b);q^=1<<k;a^=b<<k
    return q,a
def div(a,b):
    q,r=divmod2(a,b);assert not r;return q
def mod(a,b):return divmod2(a,b)[1]
def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a
def deriv(a):return sum(((a>>i)&1)<<(i-1) for i in range(1,a.bit_length(),2))
def root(a):
    assert all(not ((a>>i)&1) for i in range(1,a.bit_length(),2))
    return sum(((a>>i)&1)<<(i//2) for i in range(0,a.bit_length(),2))
def droot(a):return root(deriv(a))
@lru_cache(None)
def fact(a):
    for j in range(1,deg(a)//2+1):
        for b in range(1<<j,1<<(j+1)):
            if mod(a,b)==0:return (b,*fact(div(a,b)))
    return (a,) if a>1 else ()
def split(a):
    q=s=1;fs=fact(a)
    for p in set(fs):
        k=fs.count(p)
        if k%2:q=mul(q,p)
        for _ in range(k//2):s=mul(s,p)
    return s,q
def monic(k):return R.randrange(1<<k,2<<k)
def inv(a,b):
    if b==1:return 0
    for i in range(1<<deg(b)):
        if mod(mul(i,a),b)==1:return i
    assert False
h=6; hits=checks=nonsq=shared=0
for _ in range(12000):
    D,M=monic(R.randrange(7)),monic(R.randrange(7))
    if gcd(mul(D,M),h)!=1 or gcd(D,M)!=1:continue
    r=R.randrange(2,6);ps=[p for p in range(1<<r,2<<r) if len(fact(p))==1 and gcd(p,mul(mul(D,M),h))==1]
    if not ps:continue
    pi=R.choice(ps)
    N=13
    A0=mod(mul(h,inv(D,M)),M)
    B0=div(h^mul(D,A0),M)
    sD,qD=split(D);sM,qM=split(M)
    vA=droot(mul(mul(pi,qM),A0));vB=droot(mul(mul(pi,qD),B0))
    coll=mul(mul(sD,qD),vA)^mul(mul(sM,qM),vB)
    assert mul(coll,coll)==deriv(mul(h,mul(pi,mul(qD,qM))))!=0
    nonsq+=(sD!=1 or sM!=1)
    for _ in range(4):
        X=monic(N);A=A0^mul(M,X);B=B0^mul(D,X);U=droot(mul(pi,X))
        assert mul(D,A)^mul(M,B)==h
        assert gcd(qM,A)==gcd(qD,B)==1
        assert droot(mul(mul(pi,qM),A))==vA^mul(mul(sM,qM),U)
        assert droot(mul(mul(pi,qD),B))==vB^mul(mul(sD,qD),U)
        checks+=1
    hits+=1
print('configurations',hits,'non-squarefree short rows',nonsq,'axis checks',checks)
