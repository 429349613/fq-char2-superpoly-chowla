#!/usr/bin/env python3
"""Independent finite checks only. Coefficients are listed low to high."""
from itertools import product
from math import comb

X, one = (0,1), (1,)

def red(f):
    a = [v % q for v in f]
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a,b,k=1):
    return red((a[i] if i<len(a) else 0) + k*(b[i] if i<len(b) else 0)
               for i in range(max(len(a), len(b))))

def mul(a,b):
    if not a or not b: return ()
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return red(c)

def rem(a,b):
    a=list(a); u=pow(b[-1], -1, q)
    p=[(i,v) for i,v in enumerate(b[:-1]) if v]
    for j in range(len(a)-1,len(b)-2,-1):
        t=a[j]*u%q
        if t:
            for i,v in p:
                a[j-len(b)+1+i]-=v*t
    return red(a[:len(b)-1])

def gcd(a,b):
    while b: a,b=b,rem(a,b)
    return a

def power_x(n,H):
    a,b=one,X
    while n:
        if n&1: a=rem(mul(a,b),H)
        b=rem(mul(b,b),H)
        n//=2
    return a

def fac(n):
    i=2
    while i*i<=n:
        if n%i==0:
            yield i
            while n%i==0: n//=i
        i+=1
    if n>1: yield n

def irred(H):
    n=len(H)-1
    if n<1: return False
    if n==1: return True
    if not H[0]: return False
    check={n//p for p in fac(n)}
    f=X
    for i in range(1,n+1):
        a=[0]*(q*(len(f)-1)+1)
        a[::q]=f
        f=rem(a,H)
        if i in check and len(gcd(add(f,X,-1),H))!=1:
            return False
    return f==X

def primitive(H):
    n=q**(len(H)-1)-1
    return irred(H) and all(power_x(n//p,H)!=one for p in fac(n))

def det(A,c):
    # nu=2 and b=1
    B=mul(A, tuple((-1)**i*v for i,v in enumerate(A)))
    assert not any(B[1::2])
    D=add(B[::2], (2,-2*c*c), -1)
    return red((-1)**(len(A)-1)*v for v in D)

def sparse(A):
    a=[0]*((q**(len(A)-1)-1)//(q-1)+1)
    for i,v in enumerate(A):
        a[(q**i-1)//(q-1)]=v
    return tuple(a)

def shift_pair(A,c):
    z=sparse(A); s=mul(z,z)
    return tuple(add(s, mul((1,k*c),(1,k*c)), -2) for k in (1,-1))

def compose_h(Q):
    a=[0]*(2*len(Q)-1)
    for i,x in enumerate(Q):
        if x:
            for j in range(i+1):
                a[i+j]+=x*comb(i,j)
    return red(a)

def search(c,r,cap):
    a0=1 if q==3 else 2
    count=0
    for mid in product(range(q), repeat=r-1):
        A=(a0,)+mid+(1,)
        if q==5 and c==2 and sum(A)%5: continue
        H=det(A,c)
        if primitive(H):
            count+=1
            if count==1:
                Q,R=shift_pair(A,c)
                assert add(R,Q,-1)==red([0,8*c])
                assert Q[0]==R[0]==2
                if len(Q)-1<=cap:
                    assert irred(Q) and irred(R)
                    Z,W=compose_h(Q),compose_h(R)
                    if q==5 and c==2:
                        assert add(W,Z,-1)==(0,1,1)
                        assert irred(Z) and irred(W)
                    if q==3:
                        assert not (irred(Z) and irred(W))
                print('seed',q,c,r,'A',A,'H',H,'N',len(Q)-1,
                      'direct' if len(Q)-1<=cap else 'det-only')
    print('count',q,c,r,count)

def constants():
    # x^q - x - 1. Scaling roots by F_q^* preserves non-l-power status.
    H=red([-1,-1]+[0]*(q-2)+[1])
    assert irred(H)
    L=(q**q-1)//(q-1)
    good=[p for p in fac(L) if power_x((q**q-1)//p,H)!=one]
    assert good
    for p in good:
        for a in range(1,q):
            K=red([-a,-1]+[0]*(q-2)+[1])
            assert irred(K)
            assert power_x((q**q-1)//p,K)!=one
            if p==good[0]:
                assert irred(red([-a]+[0]*(p-1)+[-1]+[0]*(p*(q-1)-1)+[1]))
    print('constant tower',q,good)

def eval_poly(a,x):
    return sum(coef*pow(x,i,q) for i,coef in enumerate(a))%q

def scale(a,s):
    return red(x*s for x in a)

def compose_quadratic(Q,h):
    z=()
    for x in reversed(Q):
        z=add(mul(z,h),(x,))
    return z

def check_quadratic_classes():
    # F5, r=3. Verify all monic pairs algebraically; up to translation
    # h(T)=a T^2+d, only the centered cases need fresh Rabin tests.
    assert q==5
    n=62
    tested=good=bad=0
    for a in range(1,q):
        for b,d in product(range(q),repeat=2):
            delta=(b*b-4*a*d)%q
            if delta==0: continue
            s=next(v for v in range(1,q) if a*pow(v,n-1,q)%q==1)
            y0=(-s*delta*pow(4*a*a,-1,q))%q
            if a*delta%q not in (1,4):
                assert 2*y0%q in (1,4)
                bad+=1
                continue
            A=(2,0,2,1) if y0==1 else (3,0,3,1)
            assert eval_poly(A,y0)==0 and primitive(det(A,2))
            Q,R=shift_pair(A,2)
            W=scale((d,b,a),s*pow(a,-1,q))
            P1,P2=(scale(compose_quadratic(F,W),pow(s,-n,q)) for F in (Q,R))
            assert P1[-1]==P2[-1]==1 and add(P2,P1,-1)==(d,b,a)
            if not b:
                assert irred(P1) and irred(P2)
                tested+=1
            good+=1
    print('F5 nondegenerate quadratics good-class pairs, centered Rabin, excluded class',good,tested,bad)

def check_reflection():
    assert q==3
    for m in range(1,6):
        cnt=0
        for lo in product(range(q),repeat=m):
            B=lo+(1,)
            P=[0]*(2*m+2)
            P[1::2]=B
            h=(-1,0,1)
            P=add(P,h,1) # -1/2 = +1
            Q=add(P,h)
            R=add((0,)+mul(B,B), (1,-2,1), -1)
            assert irred(P)==irred(Q)==irred(R)
            assert mul(P,Q)==tuple(R[i//2] if i%2==0 else 0 for i in range(2*len(R)-1))
            cnt+=int(irred(R))
        print('F3 odd-reflection direct m',m,'count',cnt)

def factor_count_sqfree(H):
    der=red(i*H[i] for i in range(1,len(H)))
    assert len(gcd(H,der))==1
    n=len(H)-1
    f=X
    cnt=[0]*(n+1)
    for i in range(1,n+1):
        z=[0]*(3*(len(f)-1)+1)
        z[::3]=f
        f=rem(z,H)
        roots=len(gcd(add(f,X,-1),H))-1
        roots-=sum(d*cnt[d] for d in range(1,i) if i%d==0)
        assert roots>=0 and roots%i==0
        cnt[i]=roots//i
    assert sum(i*v for i,v in enumerate(cnt))==n
    return sum(cnt)

def cubic_gate():
    assert q==3
    for k in range(1,7):
        n=6*k+1
        g=prime=excluded=hits=0
        for lo in product(range(q),repeat=k):
            C=lo+(1,)
            if not eval_poly(C,1): continue
            u=eval_poly(C,-1)
            R=[0]*(n+1)
            R[1::3]=mul(C,C)
            R=add(R,(1,-2,1),-1)
            factors=factor_count_sqfree(R)
            if (u!=0) != bool(k%2):
                assert factors%2==0
                excluded+=1
                continue
            assert factors%2==1
            g+=1
            prime+=int(factors==1)
            hits+=int(not rem(R,(1,0,1)))
        if k>=2: assert g==(2 if k%2==0 else 4)*3**(k-2)
        if k>=4: assert 9*hits==2*g
        print('F3 cubic-gated n',n,'good-parity',g,'irred',prime,'opposite-parity',excluded)

for q in [3,5]:
    constants()
    for r in range(2,7):
        search(1 if q==3 else 2,r,100)
    if q==5:
        check_quadratic_classes()
        for c in (1,3,4):
            search(c,3,100)
    else:
        check_reflection()
        cubic_gate()
print('finite checks passed (not a proof of any asymptotic).')
