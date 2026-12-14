"""No extrapolation to proof; adversarial finite ray Bessel / mask replay.
All arithmetic carried out in F_2[T], integer counts and denominators cleared.
Run in this directory with python3 -I -B independent_reaudit.py
"""
from collections import Counter,defaultdict
from itertools import product
from functools import cache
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
def mon(n):return range(1<<n,2<<n)
def sf(a):return gcd(a,ax(a))==1
def ex(a,b):
    q,r=div(a,b); assert r==0; return q
@cache
def pr(n):
    return tuple(p for p in mon(n) if all(mod(p,f) for j in range(1,n//2+1) for f in mon(j)))
@cache
def ax(y):
    if y<2:return 0
    return ((y>>1)&1)|(ax(y>>2)<<1)
h=6

def ray(q,s,l,r,a,rhos):
    # Do not assume distinct s,q or unit Delta. Don't use rho>r.
    D=mul(mul(q,s),s); sq=mul(s,q);d=deg(D);k=(a+r-1)//2;m=a-k;L=d-deg(s)+k
    assert sf(q) and gcd(D,h)==1 and (a+r)%2==1 and d>2 and k>=r-1 and r<a
    ps=[p for p in pr(r) if mod(D,p)]
    Ms=[M for M in mon(l) if gcd(mul(D,h),M)==1]
    Hs={M:ex(mul(D,mod(mul(inv(D,M),h),M))^h,M) for M in Ms}
    c=Counter();t=sum(rhos);mulmax=1<<max(0,r+l-deg(q))
    ratio=defaultdict(list)
    for p,M in product(ps,Ms):
        if not mod(M,p):c['pi|M']+=1;continue
        ratio[mod(mul(p,inv(M,q)),q)].append((p,M))
    for pairs in ratio.values():
        p0,M0=pairs[0]
        Bs=[ex(mul(p,M0)^mul(p0,M),q) for p,M in pairs]
        assert len(set(Bs))==len(Bs) and max(Bs)<mulmax
    maxray=0
    deltas=defaultdict(list)
    for p,tau in product(ps,repeat=2):
        if p!=tau:deltas[ax(mul(p,tau))].append((p,tau))
    for delta,pairs in deltas.items():
        j=deg(delta);sig=r-1-j; Cq=mul(sq,delta)
        assert delta>0 and len(set(p for p,_ in pairs))==len(pairs)
        c['Delta']+=1
        c['Delta:q nonunit']+=int(gcd(delta,q)>1)
        c['infty']+=int(sig>0)
        groups=defaultdict(Counter)
        # Independent label construction by first unseen orbit (not by top bits).
        labels=[];Uset=set(mon(k))
        while Uset:
            U0=min(Uset);V={U0^mul(delta,z) for z in range(1<<m)}
            assert len(V)==1<<m and V<=Uset
            labels.append(U0); Uset-=V
        assert len(labels)==1<<(r-1)
        good=[[p for p in pr(i) if mod(Cq,p)] for i in rhos]
        c['removed P|Delta']+=sum(1 for i in rhos for p in pr(i) if not mod(delta,p) and mod(sq,p))
        lenses=defaultdict(dict)
        for p,tau in pairs:
            for M in Ms:
                if not mod(M,p):continue
                v=ax(mul(mul(q,p),Hs[M]))
                for U0 in labels:
                    C0=mul(sq,U0)^v;g=gcd(C0,Cq);R=ex(Cq,g)
                    assert gcd(C0,q)==1 and mod(R,q)==0
                    assert deg(C0)==L and not mod(mul(mul(C0,C0),M)^mul(mul(mul(ax(q),ax(q)),p),h),q)
                    C=ex(C0,g);w=deg(C)-t
                    if w<0:c['empty']+=1;continue
                    gam=(mod(C,R),C>>(deg(C)-sig))
                    groups[g][gam]+=1;c['records']+=1
                    if g>1:c['g>1']+=1
                    if gam not in lenses[g]:
                        zc=0
                        for z in range(1<<m):
                            T=C0^mul(Cq,z)
                            zc+=sum(all(not mod(T,P) for P in tup) for tup in product(*good))
                        lenses[g][gam]=zc
        for g,multi in groups.items():
            c['buckets']+=1
            maxray=max(maxray,max(multi.values()));assert max(multi.values())<=mulmax
            c['actual-collisions']+=sum(v-1 for v in multi.values())
            R=ex(Cq,g); LL=L-deg(g); w=LL-t;H=(1<<sig)*sum(gcd(x,R)==1 for x in range(1<<deg(R)))
            assert LL==m+deg(R)+sig
            # Full-ray witness vector by independent monic product enumeration
            Z=Counter()
            for tup in product(*good):
                prod=1
                for P in tup:prod=mul(prod,P)
                for W in mon(w):
                    if gcd(W,R)!=1:continue
                    Y=mul(prod,W);assert deg(Y)==LL
                    Z[(mod(Y,R),Y>>(LL-sig))]+=1
            c['witnesses']+=sum(Z.values())
            assert all(Z[gam]==x for gam,x in lenses[g].items())
            total=sum(Z.values()); left=sum(v*(H*Z[gam]-total)**2 for gam,v in multi.items())
            right=sum((H*x-total)**2 for x in Z.values())+(H-len(Z))*total**2
            assert left<=mulmax*right
            if w>=deg(R)+sig:
                assert right==0;c['exact-full-period']+=1
            else:
                c['positive-energy']+=int(left>0)
    print('ray',q,s,l,r,a,rhos,'ratioMax',max(map(len,ratio.values())),'rayMax',maxray,'ceiling',mulmax,dict(c))
    return c

@cache
def mob(Q):
    if Q==1:return 1
    for j in range(1,deg(Q)//2+1):
        for p in pr(j):
            T,R=div(Q,p)
            if R:continue
            return -mob(T) if mod(T,p) else 0
    return -1

def tele(n,i,j):
    # Rescaled nontrivial Brun mask, index bound 2 even. Verify reindexing
    # independently at each actual D|F, M|G, keeping repeated-prime errors.
    I=pr(3)+pr(4)+pr(5)
    @cache
    def ys(V):
        pars=[p for p in I if not mod(V,p)]
        return tuple(pars+[mul(p,q) for p in pars for q in pars if p<q])
    @cache
    def U(V):
        z=1+sum(map(mob,ys(V))); assert z>=0;return z
    @cache
    def rep(V):return any(not mod(V,mul(p,p)) for p in I)
    c=Counter()
    for D in mon(i):
        if gcd(D,h)!=1:continue
        for M in mon(j):
            if gcd(M,mul(D,h))!=1:continue
            a=mod(mul(h,inv(D,M)),M);b=ex(mul(D,a)^h,M)
            for X in mon(n-i-j):
                A=a^mul(M,X);B=b^mul(D,X);F=mul(D,A);G=mul(M,B)
                assert F^G==h
                if gcd(F,h)>1:continue
                c['unit']+=1
                good=not(rep(F) or rep(G))
                c['clean' if good else 'exc']+=1
                u,v,w,z=map(U,(D,M,A,B));mu=mob(A)*mob(B)
                direct=[mu*(1-u),mu*u*(1-v),mu*u*v*(1-w),mu*u*v*w*(1-z)]
                assert sum(direct)+mu*u*v*w*z==mu
                tr=[-mob(B)*sum(mob(mul(E,A)) for E in ys(D)),
                    -u*mob(A)*sum(mob(mul(E,B)) for E in ys(M)),
                    -u*v*mob(B)*sum(mob(ex(A,E)) for E in ys(A)),
                    -u*v*w*mob(A)*sum(mob(ex(B,E)) for E in ys(B))]
                if good:
                    assert direct==tr
                    for k,s in enumerate(direct):
                        if s:c['T'+str(k+1)]+=1
                    if mu*u*v*w*z:c['T5']+=1
                    if not sf(D) or not sf(M):c['outside-DM-sf']+=1
                elif direct!=tr:
                    c['unstripped-disagreement']+=1
    print('telescope',n,i,j,dict(c));return c

if __name__=='__main__':
    Z=Counter()
    for args in [(7,7,4,5,10,(3,4)),(11,1,3,5,12,(2,3)),(mul(7,11),1,5,5,12,(3,4)),(11,1,2,4,17,(2,3))]:
        Z.update(ray(*args))
    for key in ['actual-collisions','Delta:q nonunit','g>1','positive-energy','exact-full-period','infty','removed P|Delta','pi|M']:
        assert Z[key]>0,key
    for n,i,j in [(14,4,3),(15,5,4),(17,5,5),(18,6,5),(17,6,6),(18,6,7)]:Z.update(tele(n,i,j))
    for key in ['T1','T2','T3','T4','T5','outside-DM-sf','unstripped-disagreement']:assert Z[key]>0,key
    print('PASS',dict(sorted(Z.items())))
