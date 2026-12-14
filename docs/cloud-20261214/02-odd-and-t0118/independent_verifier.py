"""Independent local F2[T] checks. Read-only; Python standard library.
Frozen common-B prediction: 2^j K_j / sum_i c_i^2 <=4,
all eligible (n,j), pilot n=14..16, held out n=17..20.
If violated: reject this prediction; no threshold tuning.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import sqrt
from random import Random
from itertools import product
from functools import lru_cache

def clip(P, abc):
    a,b,c = abc
    nd = []
    def app(pt):
        if not nd or nd[-1] != pt: nd.append(pt)
    for p,q in zip(P,P[1:]+P[:1]):
        u,v = (a*x + b*y + c for x,y in (p,q))
        if u>=0: app(p)
        if u*v<0: app(tuple(x+(y-x)*u/(u-v) for x,y in zip(p,q)))
    if len(nd)>1 and nd[0]==nd[-1]: nd.pop()
    return nd
def cut(P,*facets):
    for l in facets:P=clip(P,l)
    return P
def area(P):
    return 4*abs(sum(x*t-y*z for (x,y),(z,t) in zip(P,P[1:]+P[:1])))
def fmt(P):return ' '.join(f'({x},{y})' for x,y in P)
def geom():
    H=F(1,2)
    Q=[(F(0),F(0)), (H,F(0)), (H,H), (F(0),H)]
    T=cut(Q,(3,-1,-1),(1,2,-1),(-5,-2,3))
    micro=cut(T,(-5,4,1))
    BK=cut(T,(5,-4,-1))
    P0=cut(BK,(12,5,-7))
    P1=cut(P0,(3,2,-2))
    P2=cut(P0,(-3,-2,2),(24,26,-19))
    B1=cut(BK,(-12,-5,7))
    B2=cut(P0,(-3,-2,2),(-24,-26,19))
    for l,P in [('tiny',T),('micro',micro),('paid 1',P1),('paid 2',P2),
                ('outer fail 12x+5y>7',B1),('outer fail both final tests',B2)]:
        print(l,area(P),fmt(P))
    assert area(T)==F(2,77)
    assert area(micro)==F(8,1155)
    assert area(P1)+area(P2)==F(227,35040)
    gap=area(B1)+area(B2)+area(micro)
    assert area(T)==gap+area(P1)+area(P2)
    assert gap==F(52601,2698080)
    print('outer residual',area(B1)+area(B2),'total',gap,'cover',1-gap)
    print('excess S67',max(((1-5*x+4*y)/4,(x,y)) for x,y in micro))
    P=micro+clip(micro,(0,3,-1))+clip(micro,(0,-3,1))
    best,p=max((min((1-5*x+4*y)/4,(3-5*x-2*y)/4),(x,y)) for x,y in P)
    assert (best,p)==(F(1,36),(F(4,9),F(1,3)))
    print('excess S67 + alternate',str(best),fmt([p]))
    for x,y in product((F(450,1000),F(458,1000)),(F(330,1000),F(345,1000))):
        assert 3*x-y>1 and x+2*y>1 and 5*x+2*y<3 and 5*x-4*y<1
    print('4/4 S58 corners strictly inside micro')
    # B condition e_B = min(1/2-y+u - (1-y-u)/2, 1/2-y+u - (1-u)/3).
    # u = (2-3x-y)/3. Its break line is 1-u=3y.
    pts=BK+clip(BK,(-3,8,-1))+clip(BK,(3,-8,1))
    print('max u1',max((2-3*x-y)/3 for x,y in BK))
    print('max Case B excess',max((min((2-3*x-2*y)/2,(19-24*x-26*y)/18),(x,y)) for x,y in pts))
    # Sharper maximal-subset argument + D3 (analytic inputs NOT verified).
    seam=cut(BK,(-4,-4,3))
    B=cut(BK,(4,4,-3),(-3,-2,2),(-24,-26,19),(-3,8,-1))
    gap2=area(micro)+area(seam)+area(B)
    assert area(seam)==F(1,126) and area(B)==F(89,55935)
    assert gap2==F(859,52206)
    print('conditional seam',area(seam),fmt(seam))
    print('conditional B',area(B),fmt(B))
    print('improved conditional gap',gap2, 'cover',1-gap2,'gain',gap-gap2)
    # Independent exhaustive finite subset test; parts may include repeats.
    def parts(Q,floor=1):
        if Q==0:yield ();return
        for a in range(floor,Q+1):
            for b in parts(Q-a,a):yield (a,)+b
    ct=0
    for q in range(3,23):
        for t in parts(q):
            sums={0}
            for v in t:sums|={u+v for u in sums}
            for L in range(t[-1],q):
                upper=min(u for u in sums if u>L)
                if 2*upper<=q+L:continue
                assert len(t)>=2 and t[-2]>=q-L
                ct+=1
    print('maximal subset checks',ct)
    # For a seam A-side speculative movable t: normalized worst diagonal
    # x+9y-3 and off diagonal (7y-2)/2, assuming r=a=Q-y and t=2y-Q.
    seam_gain=cut(seam,(-1,-9,3),(0,-7,2),(3,-8,1))
    print('movable-t test only, potential seam and D3',area(seam_gain),fmt(seam_gain))
    # arithmetic CRT exponent accounting for g=(d_M,N), e | (d_M,O), f | g.
    ct=0
    for g in range(13):
        for f in range(g+1):
            for e in range(9):
                fixed=4*g-2*f+2*e
                outer=-4*g+f-e
                diag=-3*g+f-e
                # Conservative off shift: variable O restricted by e; completion modulus
                # deg N0 +2y -e, pair count 2(y-e), no savings assumed on e factors.
                off=-F(3,2)*g-2*e
                assert fixed+outer+diag==-3*g
                assert fixed+outer+off==-F(3,2)*g-f-e
                ct+=1
    print('isolated e,g,f exponent cells:',ct)

def deg(a):return a.bit_length()-1
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
    return r
def div(a,b):
    q=0
    while a and a.bit_length()>=b.bit_length():
        j=a.bit_length()-b.bit_length()
        q ^= 1<<j
        a ^= b<<j
    return q,a
def mod(a,b):return div(a,b)[1]
def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a
def inv(a,b):
    if b==1:return 0
    u,v=1,0
    while b!=0:
        q,r=div(a,b)
        a,b=b,r
        u,v=v,u^mul(q,v)
    assert a==1
    return u
def addch(a,b):return 1 if mod(a,b)<(1<<(deg(b)-1)) else -1
def mon(n):return range(1<<n,2<<n)
def eps(k,h):return 1 if h==0 or k<(1<<(h-1)) else -1
def sf(a):
    d=(a&0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)>>1
    return gcd(a,d)==1

def off_example():
    rng=Random(67)
    def pick(i,base):
        while True:
            a=(1<<i)|rng.getrandbits(i)
            if sf(a) and gcd(a,base)==1:return a
    h,g=6,7
    d=mul(g,h)
    C=pick(32,mul(g,h))
    O=pick(38,mul(C,d))
    J=O^mul(C,d)
    N0=pick(30,mul(mul(J,O),mul(d,C)))
    N=mul(N0,g)
    z=pick(32,mul(mul(O,N),mul(C,h)))
    q=mul(O,N)
    L=mul(mul(C,N),z)
    r1=mod(mul(h,inv(J,mul(C,N))),mul(C,N))
    r2=mod(mul(h,inv(O,mul(C,z))),mul(C,z))
    m0=r1^mul(mul(C,N),mod(mul(div(r1^r2,C)[0],inv(N,z)),z))
    assert mod(mul(J,m0)^h,mul(C,N))==mod(mul(O,m0)^h,mul(C,z))==0
    assert sf(q) and gcd(J,O)==1 and gcd(N,z)==1 and gcd(O,N)==1
    assert gcd(d,q)==g and gcd(J,mul(C,N))==1 and gcd(O,mul(C,z))==1
    assert gcd(mul(J,O),h)==1 and gcd(mul(mul(C,N),z),h)==1
    q0=mul(O,N0);Y=C^mod(mul(O,inv(d,q0)),q0)
    rhs=mul(h,inv(mul(g,mul(Y,z)),q0))
    for v in range(1,1<<14):
        assert addch(mul(v,m0),L)==addch(mul(v,rhs),q0)
    print('S67 nonunit example n=120 R=s=32 y=38; C,N,z,O,d,g=',C,N,z,O,d,g,'dual frequencies:',(1<<14)-1)

def completion():
    h,g=6,7
    O=11;N=g; q=mul(O,N)
    def T(a,b,c):
        return sum(addch(mul(a,inv(mul(x,y),O))^mul(b,x)^mul(c,y),O)
                   for x in range(1,8) for y in range(1,8))
    hits=0;nonzero=0
    # N0=1 allows a tiny direct full Fourier computation; the previous
    # full-geometry test used deg N0=30, all v != 0.
    for d in (g,mul(g,2),mul(g,3)):
        for R in (1,2,3):
            for v in range(1,8):
                lhs=0
                for C,z in product(mon(R),mon(2)):
                    J=O^mul(C,d)
                    if gcd(mul(J,z),q)==1:
                        lhs+=addch(mul(mul(v,mul(h,d)),inv(mul(J,z),q)),q)
                # z=f z', f|g. N0=1 has no shift.
                rhs=F()
                for f,sign in [(1,1),(g,-1)]:
                    t=2-deg(f)
                    a=mul(mul(v,h),inv(mul(g,f),O))
                    Z=0
                    for x,y in product(range(1<<(3-R)),range(1<<(3-t))):
                        Z+=eps(x,3-R)*eps(y,3-t)*T(a,x,y)
                    rhs+=sign*F(1<<(R+t),64)*Z
                assert lhs==rhs,(d,R,v,lhs,rhs)
                hits+=1;nonzero+=lhs!=0
    print('CRT+Moebius small complete tests:',hits,'nonzero',nonzero)

def actual(n):
    # Möbius table via smallest polynomial divisor recurrence.  No IsPrime oracle.
    from array import array
    N=1<<n
    mu=array('b',[0]+[-1]*(2*N-1));mu[1]=1
    # Prime polynomial sieve over monics by factoring F=pA. Running only to n/2
    # misses the large cofactor, so build multiplicatively via least prime.
    spf=array('I',[0])*(2*N)
    for d in range(1,n//2+1):
        for p in mon(d):
            if spf[p]:continue
            for a,u in cmap(p,n-d+1):
                if a>1 and not spf[u]:spf[u]=p
    for u in range(2,2*N):
        if spf[u]:
            a=div(u,spf[u])[0]
            mu[u]=0 if not mod(a,spf[u]) else -mu[a]
    # Checked exact zeta identity per degree on all monic F₂[T].
    for d in range(1,n+1):
        assert sum(mu[1<<d:2<<d])==(-2 if d==1 else 0)
    rows={}
    for i in range((n+1)//2):
        for j in range(i):
            if (3*i-j>=n and i+2*j>=n and 5*i+2*j<=3*n and
                not(5*i-4*j>n and 12*i+5*j>7*n and (3*i+2*j>2*n or 24*i+26*j>19*n))):
                rows.setdefault(j,[]).append(i)
    assert rows
    # c_i here represented as 2*c_i to avoid rounding.
    kernels={}
    for i in sorted(set(sum(rows.values(),[]))):
        k=array('i',[0])*N
        for D in mon(i):
            for A,prod in cmap(D,n-i,1<<(n-i)):
                k[prod^N]+=mu[A]
        assert sum(k)==0
        kernels[i]=k
    for j,indices in rows.items():
        kernel=array('i',[0])*N
        for i in indices:
            weight=n-2*i
            for x in range(N): kernel[x]+=weight*kernels[i][x]
        Z=array('i',[0])*(N>>j)
        for M in mon(j):
            for B,prod in cmap(M,n-j,N>>j):
                Z[B^(N>>j)]+=kernel[prod^N^6]
        vs=sum(z*z for b,z in enumerate(Z,N>>j) if mu[b])
        signed=sum(mu[b]*z for b,z in enumerate(Z,N>>j))
        K=F(vs,4*(N<<j))
        s2=sum((n-2*i)**2 for i in indices)
        ratio=F(vs,N*s2)
        print(n,j,indices,'K=',K,'n^4*K=',round(n**4*float(K),5),
              'ratio=',ratio,round(float(ratio),6),'signed=',F(signed*(n-2*j),4*N),
              'pass' if ratio<=4 else 'REJECT')
def cmap(D,bits,lead=0):
    """All products D*(lead+low) with 0<=low<2^bits, Gray-code order."""
    value=mul(D,lead)
    yield lead,value
    for m in range(1,1<<bits):
        value ^= D<<((m&-m).bit_length()-1)
        yield lead^(m^(m>>1)),value

def check_sources(reports):
    for k in [52,55,58,62,67]:
        for patt in [f'S{k}*.md',f's{k}*.py']:
            for fp in sorted(reports.glob(patt)):
                print(sha256(fp.read_bytes()).hexdigest(),fp.name)
    import re
    for k in [52,55,58,62,67]:
        path=next(reports.glob(f'S{k}*.md'))
        links=re.findall(r'\]\(([^)#]+)\)',path.read_text(encoding='utf-8'))
        links=[l.rsplit('/',1)[-1] if l.startswith('file:') else l for l in links]
        print('linked files S'+str(k),len(links),'unresolved', [l for l in links if not (path.parent/l).exists()])

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description='Finite polynomial and geometry checks.')
    parser.add_argument('--reports', type=Path, help='Directory of supplementary S52, S55, S58, S62 and S67 files for the historical source check.')
    args=parser.parse_args()
    if args.reports is not None:
        check_sources(args.reports)
    geom()
    off_example()
    completion()
    for n in range(14,21):
        if n==17:print('HELD OUT switch')
        actual(n)
