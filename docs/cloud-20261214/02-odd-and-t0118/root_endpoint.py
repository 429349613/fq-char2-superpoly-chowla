"""Independent exact central/divisor-reversal check, with repeated factors."""
from functools import lru_cache
from itertools import combinations
def deg(a):return a.bit_length()-1
def mod(a,b):
    while a and deg(a)>=deg(b): a^=b<<(deg(a)-deg(b))
    return a
def div(a,b):
    q=0
    while a and deg(a)>=deg(b):
        k=deg(a)-deg(b);a^=b<<k;q^=1<<k
    assert a==0
    return q
@lru_cache(None)
def fact(a):
    for j in range(1,deg(a)//2+1):
        for b in range(1<<j,1<<(j+1)):
            if not mod(a,b): return (b,*fact(div(a,b)))
    return (a,) if a>1 else ()
def terms(a):
    f=fact(a); fs=sorted(set(f)); n=deg(a)
    mu=(-1)**len(f) if len(f)==len(fs) else 0
    w=sum((-1)**r*(n-2*d) for r in range(len(fs)+1)
          for sub in combinations(fs,r) if 2*(d:=sum(map(deg,sub)))<n)
    return mu, w, len(f)==1
first=None
calls=0; twins=0; fails=0
for n in range(2,13):
    for a in range(1<<n,1<<(n+1)):
        b=a^6; m,w,p=terms(a); k,v,q=terms(b)
        true=4*n*n*(p and q)
        filtered=(m*m-m)*(k*k-k)*w*v
        assert filtered==true,(n,a,b,filtered,true)
        if m*k:
            assert (1-m)*(1-k)*w*v==true
        elif (1-m)*(1-k)*w*v != true:
            fails+=1
            if first is None:first=(n,a,b,fact(a),fact(b), (1-m)*(1-k)*w*v)
        calls+=1;twins+=p and q
print('exact checks:',calls,'twins:',twins,'unfiltered failures:',fails,'first:',first)
def twice_lambda_complement(a):
    fs=sorted(set(fact(a)));n=deg(a)
    ds=[0]*(n+1)
    for k in range(len(fs)+1):
        for sub in combinations(fs,k):ds[sum(map(deg,sub))]+=(-1)**k
    assert sum(ds)==0
    return sum((n-2*d)*(ds[d]-ds[n-d]) for d in range((n+1)//2))
for n in range(1,13):
    for a in range(1<<n,1<<(n+1)):
        f=fact(a)
        assert twice_lambda_complement(a)==(2*deg(f[0]) if len(set(f))==1 else 0),(a,f)
print('ungated complement exact through degree 12, including prime powers')
