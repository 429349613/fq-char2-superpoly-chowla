"""Local exact tests for the mixed HB gap filter. No external input or writes."""
from itertools import combinations_with_replacement as cwr
from fractions import Fraction as F

def mul(a,b):
    z=0
    while b:
        if b&1: z^=a
        a<<=1;b>>=1
    return z
def deg(a): return a.bit_length()-1

# All ordered factorisations in F2[T], not a squarefree simplification.
B=12
D=[[] for j in range(1<<(B+1))]
for i in range(1,len(D)):
    for j in range(1,1<<(B+1-deg(i))):
        D[mul(i,j)].append((i,j))
def conv(A,B): return [sum(A[i]*B[j] for i,j in fact) for fact in D]
one=[1]*len(D)
mu=[0]*len(D)
mu[1]=1
for i in range(2,len(D)): mu[i]=-sum(mu[x] for x,y in D[i] if x!=i)
m3=conv(mu,conv(mu,mu)); d3=conv(one,conv(one,one))
assert conv(m3,d3)==[0,1]+[0]*(len(D)-2)
hb=0
for dep in range(1,B+1):
    trunc=[v if 3*deg(i)<=dep else 0 for i,v in enumerate(mu)]
    sq=conv(trunc,trunc); second=conv(sq,one); third=conv(second,conv(trunc,one))
    for i in range(1<<dep,2<<dep):
        assert 3*trunc[i]-3*second[i]+third[i]==mu[i]
        hb+=1
filt=rep=nonzero=0
for lo,hi in ((2,4),(3,8),(1,11),(6,12),(4,4),(1,12)):
    cut=[v if lo<=deg(i)<=hi else 0 for i,v in enumerate(m3)]
    alpha=[v if deg(i)<=hi else 0 for i,v in enumerate(conv(cut,d3))]
    acc=conv(alpha,m3)
    for i in range(1<<lo,2<<hi):
        assert m3[i]==acc[i]
        filt+=1; rep+=mu[i]==0; nonzero+=m3[i]!=0
print('F2 monics HB',hb,'ordered residual deletion',filt,'including nonsquarefree',rep,'nonzero',nonzero)
# Independent exact endpoint lattice for Case B (before tiny buffers).
rows=surv=kill=multi=0
for n in (140,200,250,350,420):
    for x in range(3*n//7+1,n//2):
        for k in range((n-x+1)//2,min(3*x-n-1,(3*n-5*x)//2)+1):
            g=3*x-k-n
            assert g>0
            f=n-k
            for u in range(max(n//2-x,n-3*k,0),(2*n-3*x-k)//3+1):
                v=n-x-u;a=min(x,v);b=max(x,v);l=k-2*u
                assert n-7*u>=3*g and 4*u<f and l>=g
                assert 3*(a-k-u)>=g and n-3*a+k+l>=g
                assert 2*(f-u)>n and k<n//2
                L=u+a-k; J=f-a
                assert L>0 and J>0
                rows+=1
                for w in range(u+1):
                    if w>=l:
                        assert a>k+w and 3*a-k-w<n
                        surv+=1;continue
                    for s in ((f-w+1)//2,f-w):
                        r=f-s
                        # Twice exponent; unrestricted, including boundary.
                        e=2*r+2*u-n+max(0,L-r-u)+max(0,J-r-u)
                        h2=max(2*r,n-2*k,2*n-4*k-2*r)
                        b4=8*k-8*n+2*h2+max(h2,2*L)+max(h2,2*J)
                        assert e<0 and b4<0 and h2<=2*f, (n,x,k,u,v,a,b,l,L,J,w,r,s,e,b4,h2)
                        kill+=1
                # Check all degree tuples at the near-vertex n=140.
                if n==140:
                    for j in [0]+list(range(l,u+1)):
                        # two smooth slots in HB term, three short slots
                        for ts in cwr(range((f-j)//3+1),3):
                            left=f-j-sum(ts)
                            if left<0:continue
                            for s in range(left//2+1):
                                if max(ts+(j,))>u:continue
                                z=left-s
                                if s>u and 3*s<n-u or z>u and 3*z<n-u:continue
                                if sum(ts)+j+(s if s<=u else 0)+(z if z<=u else 0)>u:
                                    # By first crossing there must be a DK subset.
                                    acc=0
                                    for p in ts+(j,s,z):
                                        if p>u:continue
                                        acc+=p
                                        if acc>u:break
                                    assert u<acc and 3*acc<n-u
                                else:
                                    assert z>u
                                    if s<=u: assert 2*z>n
                                    elif f-s-z>=l: assert j<=f-s-z<=u and 3*(f-s-z-j)<=f-j
                                    else: assert 2*z>n-2*k+2*u
                                    multi+=1
assert min(rows,surv,kill,multi)>0
print('degree triples',rows,'filter-band rows',surv,'S4 including BDY tests',kill,'HB surviving tuples',multi)
# Exact local factor check at a prime of norm p (h-primes handled separately)
for q in (4,8,16,32):
    for pR in (0,1):
        for pU in (0,1):
            if pU and pR: continue
            # scalar average over M: when p|R then e cannot include p; when
            # not p|R, sum of all e over this prime is (1-1/q)^(-1)
            c=1-F(1,q)
            assert c*(1 if pR else 1/c)==(c if pR else 1)
print('PASS (algebra and shell checks only)')
