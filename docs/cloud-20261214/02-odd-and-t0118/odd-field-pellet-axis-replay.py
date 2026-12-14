"""Odd-axis tests. No files, network, random seeds, imports beyond stdlib.
Represent a polynomial as coefficients in ascending order; the zero is ().
The independent mu uses the Frobenius-fixed space, not the discriminant.
"""
from itertools import product
from functools import lru_cache
from collections import Counter

Z, O, X = (), (1,), (0,1)
p = 0

def pol(v):
    z = [i % p for i in v]
    while z and not z[-1]: z.pop()
    return tuple(z)

def deg(a): return len(a)-1
def c(i): return pol([i])
def get(a,i): return a[i] if i<len(a) else 0
def add(a,b,sgn=1): return pol(get(a,i)+sgn*get(b,i) for i in range(max(len(a),len(b))))
def sub(a,b): return add(a,b,-1)
def mul(a,b):
    if not a or not b: return Z
    z = [0]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        if t:
            for j,u in enumerate(b): z[i+j] += t*u
    return pol(z)
def xp(s): return (0,)*s+(1,)
def der(a): return pol(i*a[i] for i in range(1,len(a)))
def frob(a):
    if not a: return Z
    z=[0]*(p*deg(a)+1)
    for i,t in enumerate(a): z[p*i]=t
    return tuple(z)

def qr(a,b):
    assert b
    z=list(a); n=deg(b)
    q=[0]*max(0,len(a)-n)
    inv=pow(b[-1],-1,p)
    for i in range(len(q)-1,-1,-1):
        t=z[i+n]*inv % p; q[i]=t
        if t:
            for j,u in enumerate(b): z[i+j]-=t*u
    return tuple(q),pol(z[:n])
def mod(a,b): return qr(a,b)[1]
def div(a,b):
    q,r=qr(a,b)
    assert not r
    return q
def gcd(a,b):
    while b: a,b=b,mod(a,b)
    return mul(c(pow(a[-1],-1,p)),a) if a else Z
def powmod(a,e,b):
    v=O
    while e:
        if e&1: v=mod(mul(v,a),b)
        a=mod(mul(a,a),b);e//=2
    return v
def resultant(a,b):
    assert a and b
    val=1
    while deg(b)>0:
        r=mod(a,b)
        if not r: return 0
        val = val*(-1)**(deg(a)*deg(b))*pow(b[-1],deg(a)-deg(r),p)%p
        a,b=b,r
    return val*pow(b[-1],deg(a),p)%p
def points(n): return (pol(u) for u in product(range(p),repeat=n))
def monics(n): return (u+(1,) for u in product(range(p),repeat=n))
def ev(a,i):
    s=0
    for v in a[::-1]: s=(s*i+v)%p
    return s
def leg(t):
    w=pow(t,(p-1)//2,p)
    return -1 if w==p-1 else w
def legP(a,P):
    r=powmod(mod(a,P),(p**deg(P)-1)//2,P)
    if not r: return 0
    assert r in [O,c(-1)]
    return 1 if r==O else -1

@lru_cache(maxsize=None)
def primes(le):
    out=[]
    for d in range(1,le+1):
        for f in monics(d):
            if all(mod(f,g) for g in out if 2*deg(g)<=d): out.append(f)
    return out

def factors(a):
    assert a
    a=mul(a,c(pow(a[-1],-1,p)))
    fac={}
    for P in primes(deg(a)//2):
        if 2*deg(P)>deg(a): break
        while not mod(a,P):
            a=div(a,P)
            fac[P]=fac.get(P,0)+1
    if a!=O: fac[a]=fac.get(a,0)+1
    return fac

@lru_cache(maxsize=None)
def mu(f):
    assert f and f[-1]==1
    if gcd(f,der(f))!=O: return 0
    n=deg(f)
    # Fixed space of Frobenius has dimension number of irreducible factors.
    # Rows are transposed images of 1,T,...,T^(n-1) under Fr - 1.
    B={}
    for i in range(n):
        v=list(sub(mod(xp(p*i),f),xp(i)))
        while v:
            if not v[-1]: v.pop();continue
            j=len(v)-1; t=v[-1]
            if j not in B:
                inv=pow(t,-1,p)
                B[j]=[(x*inv)%p for x in v];break
            v=[(x-t*y)%p for x,y in zip(v,B[j])]
    return (-1)**(n-len(B))

def row(F,B):
    assert gcd(F,B)==O
    C=sub(mul(B,der(F)),mul(der(B),F))
    if not C: return 0,{},C
    n=deg(F)
    sign=(-1)**n*leg((-1)**(n*(n-1)//2+n*deg(C))*
                     pow(C[-1],n,p)*pow(resultant(F,B),-1,p))
    local={}
    for P,e in factors(C).items():
        if not mod(B,P):
            sign*=legP(F,P)**e
            continue
        bp=powmod(B,p**deg(P)-2,P)
        t=powmod(mod(mul(F,bp),P),p**(deg(P)-1),P)
        assert not mod(sub(mul(B,frob(t)),F),P)
        sign*=legP(B,P)**e
        local[P]=(e,t)
    return sign,local,C

def phase(R,z):
    v=R[0]
    for P,(e,t) in R[1].items(): v*=legP(add(z,t),P)**e
    return v

def pair_stats(R,S,det,out):
    for P in R[1].keys()|S[1].keys():
        if P not in R[1] or P not in S[1]:
            out['unshared']+=1
            continue
        a,s=R[1][P]; b,t=S[1][P]
        assert (s==t)==(not mod(det,mul(P,P)))
        out['shared_same' if s==t else 'shared_different']+=1
        if a%2 and b%2 and deg(P)<=2:
            value=sum(legP(add(x,s),P)*legP(add(x,t),P) for x in points(deg(P)))
            assert value==(p**deg(P)-1 if s==t else -1)
            out['complete_local_checks']+=1

def direct():
    n=7 if p==3 else 6
    m=(n+p-1)//p
    h=add(xp(2),X)
    shifts=[O,h,xp(2)]
    out=Counter()
    for coeff in product(range(p),repeat=n-m):
        it=iter(coeff)
        F=tuple(0 if i%p==0 else next(it) for i in range(n))+(1,)
        rr=[row(F,O)]+[row(add(F,g),O) for g in shifts]
        for g,S in zip(shifts,rr[1:]):
            pair_stats(rr[0],S,g,out)
        out['fibres']+=1
        for z in points(m):
            f=add(F,frob(z))
            vals=[]
            for g,R in zip([Z]+shifts,rr):
                f2=add(f,g)
                assert der(f2)==R[2]
                v=phase(R,z)
                assert v==mu(f2),(p,f2,z,v,mu(f2))
                vals.append(v);out['mu_checks']+=1
            for j,v in enumerate(vals[1:]):
                out['sum_%d'%j]+=vals[0]*v
                out['pair_checks']+=1
    assert out['pair_checks']==3*p**n
    print('direct',p,n,sorted(out.items()))

def long_pair():
    # Two distinct squarefree slopes and an actual linear-height axis.
    h=add(xp(2),X); alpha=(-pow(2,-1,p))%p
    pi=next(P for P in primes(2) if deg(P)==2)
    r=deg(pi); s=r+2; k=s
    j=pi
    # CRT construction using a monic degree s lift
    G0=powmod(mul(c(-1),powmod(h,p**r-2,pi)),p**(r-1),pi)
    w=add(G0,mul(pi,xp(s-r)))
    G=add(w,mul(c(-ev(w,alpha)*pow(ev(pi,alpha),-1,p)),pi))
    Gs=[G,add(G,mul(pi,sub(X,c(alpha))))]
    Bs=[add(O,mul(h,frob(H))) for H in Gs]
    Ds=[div(B,pi) for B in Bs]
    assert gcd(*Ds)==O
    for D,B in zip(Ds,Bs):
        assert gcd(D,mul(pi,h))==gcd(B,der(B))==O and B==mul(D,pi)
    reps=[add(h,mul(B,xp(p*k))) for B in Bs]
    rr=[row(F,B) for F,B in zip(reps,Bs)]
    assert all(R[2]==der(h) for R in rr)
    out=Counter()
    pair_stats(*rr,mul(h,sub(Ds[1],Ds[0])),out)
    for z in points(k):
        Y=add(xp(k),z); A=mul(pi,frob(Y))
        vv=[]
        for D,R,B in zip(Ds,rr,Bs):
            F=add(mul(D,A),h)
            assert sub(mul(B,der(F)),mul(der(B),F))==der(h)
            v=mu(F)
            assert v==phase(R,z)
            vv.append(v)
        assert vv[0]*vv[1]==int((ev(Y,alpha)+ev(h,alpha))%p!=0)
        out['sum']+=vv[0]*vv[1]
        out['gate_sum']+=vv[0]*vv[1]*(gcd(A,h)==O)
    assert out['sum']==p**k-p**(k-1)
    assert out['gate_sum']==(p-1)**3*p**(k-3)
    print('locked_pair',p,'pi,G1,G2',j,Gs,'n,d,a',deg(reps[0]),deg(Ds[0]),r+k*p,
          'total',p**k,sorted(out.items()))

def bad_direct():
    h=add(xp(2),X)
    m=3;n=p*m
    up=0; signed=0; gate=0
    for z in points(m):
        base=add(xp(n),frob(z))
        f=add(base,X)
        v=mu(f)*mu(add(f,O));assert v==1;up+=v
        f=add(base,h)
        v=mu(f)*mu(add(f,h));signed+=v
        gate+=v*(gcd(f,h)==O)
    assert signed==-leg(2)**n*p**(m-1)
    assert gate==-leg(2)**n*(p-1)**2
    print('bad_direct',p,n,p**m,up,signed,gate)

def square_probe():
    # X ↦ X+τ z^p at π=T, τ=T+1, W(π,τ) = -1.
    # In particular the coefficient of T mod T² is frozen for every z.
    pi=X;tau=add(X,O); m=3
    assert sub(mul(pi,der(tau)),mul(der(pi),tau))==c(-1)
    C=Counter()
    for z in points(m):
        x=add(xp(p*m),mul(tau,frob(z)))
        W=sub(mul(pi,der(x)),mul(der(pi),x))
        C[mod(W,xp(2))]+=1
    assert len(C)==p and set(C.values())=={p**(m-1)}
    print('square_probe',p,'residues',len(C),'of',p*p,'mass',C[Z],'of',p**m)


def rank(vectors):
    B={}
    for w in vectors:
        v=list(w)
        while v:
            if not v[-1]: v.pop();continue
            j=len(v)-1; t=v[-1]
            if j not in B:
                inv=pow(t,-1,p)
                B[j]=[(x*inv)%p for x in v];break
            v=[(x-t*y)%p for x,y in zip(v,B[j])]
    return len(B)

def W(pi,x):
    return sub(mul(pi,der(x)),mul(der(pi),x))

def rank_probe():
    count=0; ker=0; repeated=0
    Pis=[O,X,add(X,O),next(P for P in primes(2) if deg(P)==2)]
    for pi in Pis:
        for A in range(16):
            m=max(0,(A-deg(pi)+p-1)//p)
            assert rank([W(pi,xp(i)) for i in range(A)])==A-m
            ker+=1
        for d in range(1,5):
            for G in monics(d):
                fac=factors(G)
                full=sum(deg(P)*(e-(e//p if mod(pi,P) else (e+p-2)//p)) for P,e in fac.items())
                assert full*2>=d
                vecs=[mod(W(pi,xp(i)),G) for i in range(2*d+p)]
                for A in range(len(vecs)+1):
                    v=rank(vecs[:A])
                    assert v>=min(A//p,full)
                    if A>=d+sum(deg(P) for P in fac): assert v==full
                    repeated+=int(any(e>1 for e in fac.values()))
                    count+=1
    print('rank_probe',p,count,'with_repetitions',repeated,'kernel',ker)

def slope_probe():
    # Distinct squarefree slopes, h = 1, M = 1, pi=T, A=p.
    A=p
    pi=X;Ds=[add(X,O),sub(X,O)]
    BB=[mul(pi,D) for D in Ds]
    DD=[mul(D,D) for D in Ds]
    const=[sub(Z,der(B)) for B in BB]
    H=sub(mul(DD[1],const[0]),mul(DD[0],const[1]))
    assert H
    gammas=[[mul(M,W(pi,xp(j))) for j in range(3)] for M in DD]
    histogram=Counter(); repeated=0; low=0
    for x in monics(A):
        y=W(pi,x)
        C=[add(mul(M,y),k) for M,k in zip(DD,const)]
        low+=int(deg(C[0])<2*deg(Ds[0]))
        assert sub(mul(DD[1],C[0]),mul(DD[0],C[1]))==H
        G=gcd(*C)
        assert not mod(H,G)
        histogram[deg(G)]+=1
        for f,ga,B in zip(C,gammas,BB):
            if gcd(f,der(f))==O: continue
            for P,e in factors(f).items():
                if e<2 or not mod(B,P): continue
                repeated+=1
                pairs=[(u,v) for u in ga for v in ga if mod(u,P) and mod(W(u,v),P)]
                assert pairs
                for u,_ in pairs:
                    assert not mod(W(u,f),P)
                    assert W(u,add(f,mul(u,frob(add(X,O)))))==W(u,f)
    assert low<=p**max(0,(A-deg(pi)+p-1)//p)
    print('slope_probe',p,'total',p**A,'gcd_hist',sorted(histogram.items()),
          'active_square_hits',repeated,'low',low)


def locked_live():
    # F5 member r=2 of the nonzero external-support construction.
    assert p==5
    pi=sub(xp(2),c(2)); Gs=[xp(2),add(xp(2),X)]
    assert pi in primes(2)
    Ds=[add(c(2),mul(mul(pi,pi),frob(G))) for G in Gs]
    assert gcd(*Ds)==O
    for D in Ds:
        assert gcd(D,der(D))==gcd(D,pi)==O
        B=mul(pi,D); F=add(D,O); H=add(D,c(4))
        assert W(B,F)==sub(Z,mul(der(pi),mul(H,H)))
    cnt=Counter()
    for Y in monics(4):
        A=add(O,mul(pi,frob(Y)))
        fs=[add(mul(D,A),O) for D in Ds]
        assert deg(fs[0])==36
        v=mu(fs[0])*mu(fs[1]); alive=mu(A)**2
        assert v>=0
        assert alive==int(ev(Y,0)!=3)
        assert v==int(ev(Y,0)!=2 and all(gcd(f,add(D,c(4)))==O for f,D in zip(fs,Ds)))
        cnt['both']+=v;cnt['live_both']+=v*alive;cnt['live']+=alive
    print('locked_live',p,36,14,22,'total',p**4,sorted(cnt.items()))

if __name__=='__main__':
    for p in (3,5):
        primes.cache_clear();mu.cache_clear()
        rank_probe();slope_probe();direct();bad_direct();square_probe();long_pair()
    locked_live()
    print('PASS')
