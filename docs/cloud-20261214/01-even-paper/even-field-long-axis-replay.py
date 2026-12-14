"""Finite stress tests, not an asymptotic proof. No dependencies, deterministic."""
from itertools import product
from collections import Counter
from random import Random

def binary_rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def field_poly(f):
    return next(p for p in range((1<<f)+1,2<<f,2)
                if all(binary_rem(p,d) for d in range(2,2<<(f//2))))

def run(f):
    q=1<<f
    irr=field_poly(f)
    rng=Random(761403 + q)
    count=Counter()
    def mul(a,b):
        z=0
        while b:
            if b&1: z^=a
            b>>=1
            a<<=1
            if a&q: a^=irr
        return z
    def power(a,e):
        v=1
        while e:
            if e&1:v=mul(v,a)
            e>>=1
            a=mul(a,a)
        return v
    def inv(a):
        assert a
        return power(a,q-2)
    def rt(a):return power(a,q//2)
    def trace(a):
        z=0
        for _ in range(f):
            z^=a
            a=mul(a,a)
        assert z in (0,1)
        return z
    assert all(mul(rt(x),rt(x))==x for x in range(q))
    assert sum(trace(x) for x in range(q))==q//2
    assert trace(1)==f%2
    count['field']=q
    def rand():return rng.randrange(q)
    def trim(a):
        while a and a[-1]==0:a.pop()
        return a
    def add(a,b):
        z=list(a)+[0]*max(0,len(b)-len(a))
        for j,u in enumerate(b): z[j]^=u
        return trim(z)
    def pm(*args):
        out=[1]
        for b in args:
            z=[0]*(len(out)+len(b)-1)
            for j,u in enumerate(out):
                for k,v in enumerate(b):
                    z[j+k]^=mul(u,v)
            out=trim(z)
        return out
    def square(a):
        z=[0]*(2*len(a))
        for i,x in enumerate(a): z[2*i]=mul(x,x)
        return trim(z)
    def axis(a):return trim([rt(v) for v in a[1::2]])
    def deg(a):return len(a)-1
    def rem(a,b):
        assert b and b[-1]==1
        a=a.copy()
        while len(a)>=len(b):
            off=len(a)-len(b)
            lc=a[-1]
            for j,u in enumerate(b): a[off+j]^=mul(u,lc)
            trim(a)
        return a
    def ev(a,x):
        z=0
        for y in a[::-1]:z=mul(z,x)^y
        return z
    def mon(d):return [rand() for _ in range(d)]+[1]
    def irred2():
        while True:
            a,b=rand(),rand()
            if b and trace(mul(a,inv(mul(b,b)))):
                return [a,b,1]
    # Part 41 simple-prime test, direct factor types of monic cubics.
    # For C=T+c and V=u+vT, V²+TC² is squarefree iff V(c)!=0.
    # Its degree-1 factor count is deg gcd(T^q-T,V²+TC²).
    def gcd(a,b):
        while b:
            b=pm([inv(b[-1])],b)
            a,b=b,rem(a,b)
        return a
    sgns=set()
    for _ in range(80):
        c=rng.randrange(1,q); u,v=rand(),rand()
        eta=rt(u^mul(v,c))
        if not eta:continue
        C=[c,1]; V=trim([u,v])
        B=add(square(V),pm([0,1],square(C)))
        z=[0,1]
        for _ in range(f): z=rem(square(z),B)
        roots=deg(gcd(B,add(z,[0,1])))
        assert roots in (0,1,3)
        mu=1 if roots==1 else -1
        numerator=power(rt(rt(c))^rt(v),3)
        character=(-1)**trace(mul(numerator,inv(eta)))
        sgns.add(mu*character)
        count['cubic_mu']+=1
    assert sgns=={(-1)**(f+1)}
    # Field extensions: choose genuine degree r=2 primes; retain nonmonic Δ.
    # A length a=5 -> k=3,m=2, two witnesses of degree 1 each.
    # Stress h arbitrary degree n-1 (including nonscalar leading coefficient).
    for _ in range(48):
        p=irred2();t=irred2()
        while p==t:t=irred2()
        delta=axis(pm(p,t))
        assert delta and deg(delta)<=1
        if delta[-1]!=1:count['nonmonic_delta']+=1
        if deg(delta)<1:count['delta_defect']+=1
        X=mon(5)
        y=trim([rand(),rand()])
        Up=axis(pm(p,X)); Ut=axis(pm(t,X))
        Xp=add(X,pm(t,square(y)))
        assert axis(pm(t,Xp))==Ut
        assert axis(pm(p,Xp))==add(Up,pm(delta,y))
        c=rng.randrange(2,q)
        assert axis(pm([c],p,X))==pm([rt(c)],Up)
        assert axis(pm([c],p,X))!=pm([c],Up)
        count['semilinear']+=1
        Q=irred2();R=irred2()
        while Q in (p,t):Q=irred2()
        while R in (p,t,Q):R=irred2()
        M=pm(Q,Q,Q);D=R
        # Instead of using inverses in residue rings generate A0, B0 first.
        # deg h=Mdeg+Ddeg+5−1=12; M carries a repeated square and gcd(s,Q)=Q.
        while True:
            a0=trim([rand() for _ in range(6)])
            b0=trim([rand() for _ in range(6)]+[rng.randrange(2,q)])
            h=add(pm(D,a0),pm(M,b0))
            if all(rem(h,W) for W in (p,t,Q,R)):break
        A=add(pm(M,X),a0)
        B=add(pm(D,X),b0)
        assert add(pm(D,A),pm(M,B))==h
        assert deg(h)==12 and h[-1]!=1
        v0=axis(pm(p,Q,a0));v1=axis(pm(p,R,b0))
        slope0=pm(Q,Q);slope1=R
        C0=add(pm(slope0,Up),v0)
        C1=add(pm(slope1,Up),v1)
        assert C0==axis(pm(p,Q,A)) and C1==axis(pm(p,R,B))
        assert deg(C0)==7 and deg(C1)==5 and C0[-1]==C1[-1]==1
        det=add(pm(slope1,v0),pm(slope0,v1))
        assert det and det==axis(pm(p,Q,R,h))
        assert rem(pm(M,square(C1)),R)==rem(pm(square(axis(R)),p,h),R)
        count['max_height']+=1
        # When applying the two-axis CRT witness test, choose two distinct
        # linear primes T+a,T+b with Δ nonzero and prescribe C_i(a_i)=0.
        pts=[]
        while len(pts)<2:
            a=rand()
            if a not in pts and ev(delta,a)!=0:pts.append(a)
        a,b=pts
        va=mul(ev(C0,a),inv(mul(ev(slope0,a),ev(delta,a))))
        vb=mul(ev(C1,b),inv(mul(ev(slope1,b),ev(delta,b))))
        y1=mul(va^vb,inv(a^b));y0=va^mul(y1,a)
        z=trim([y0,y1])
        assert not ev(add(C0,pm(slope0,delta,z)),a)
        assert not ev(add(C1,pm(slope1,delta,z)),b)
        if q<=16:
            hits=0
            for yy in product(range(q),repeat=2):
                hits+=int(ev(yy,a)==va and ev(yy,b)==vb)
            assert hits==1
        count['crt']+=1
        # Test the short squarefree mask F=DX+h₂ fixing one x class at T+a,T+b.
        for pt in (a,b):
            xx=rt(mul(ev(B,pt),inv(mul(ev(p,pt),ev(D,pt)))))
            assert not ev(add(B,pm(D,p,[mul(xx,xx)])),pt)
            count['tags']+=1
    assert count['nonmonic_delta']>0
    print('GF',q,'mod',hex(irr),'odd sign',next(iter(sgns)),dict(count),flush=True)
    return count
if __name__=='__main__':
    tot=Counter()
    for f in range(2,12):tot+=run(f)
    print('PASS (finite algebra only)',dict(tot))
