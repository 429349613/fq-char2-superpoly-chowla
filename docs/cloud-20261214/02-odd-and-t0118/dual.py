"""Deterministic, exhaustive toy audit of the lock, for direct use via python3 -I -B.
The widths are rescaled to tiny n for non-vacuous combinatorial checks. There
is no extrapolation to the analytic LA estimate in this script.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb,prod

def deg(x): return x.bit_length()-1

def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        y>>=1
        x<<=1
    return z

def fact(n):
    """Sieve by polynomial products, no integer multiplication in F_2[T]."""
    lim=1<<(n+1)
    sp=[0]*lim
    for p in range(2,1<<(n//2+1)):
        if sp[p]: continue
        for a in range(1<<deg(p),lim>>deg(p)):
            x=mul(a,p)
            if not sp[x]: sp[x]=(p,a)
    def fs(x):
        while sp[x]:
            p,x=sp[x]; yield p
        yield x
    return fs

@cache
def mob(d): # distinct irreducible degrees (repeated degrees allowed)
    m=[1]
    for j in d:
        t=m[:] + [0]*j
        for i,x in enumerate(m): t[i+j]-=x
        m=t
    return tuple(m)

def conv(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): z[i+j]+=x*y
    return tuple(z)

def subsets(seq):
    for j in range(len(seq)+1):
        yield from combinations(seq,j)

def verify(n,a,b,lam,B,prof):
    # prof = ((prime degree,multiplicity), ...), each index a different prime.
    # compare 2nH from complementary sums and the full-degree affine detector
    assert n==sum(d*v for d,v in prof) and B<lam and lam-1<=b-a and 2*b<n
    rad=tuple(j for j,v in prof)
    m=mob(rad)
    p=m+(0,)*(n+1-len(m))
    full=sum((n-2*i)*p[i] for i in range(b,n-b+1))
    assert full==sum((n-2*i)*(p[i]-p[n-i]) for i in range(b,(n+1)//2))
    assert sum((n-2*i)*(p[i]-p[n-i]) for i in range((n+1)//2))==(2*rad[0] if len(rad)==1 else 0)
    big=tuple(d for d,v in prof if d>=lam for _ in range(v))
    tiny=[j for j in rad if j<lam]
    T=n-sum(big)
    candidates=sorted({s for s in subsets(big) if sum(s)<=b and sum(s)+T>=a})
    z=Counter(rows=1)
    if not candidates:
        assert big
        z['open'+str(min(len(tiny),2))]=1
        if len(tiny)>=2: assert full==0
        if len(tiny)==1:
            assert abs(full)<=2**len(big)*min(2*tiny[0],2*(n-2*b))
            if any(d<lam and v>=2 for d,v in prof): z['open1_repeat']=1
        if not tiny: assert abs(full)<=2**len(big)*(n-2*b)
        if full:
            assert T<n-2*b
            inners=[s for s in subsets(big) if b<sum(s) and sum(s)+T<n-b]
            assert inners and all(0<len(s)<len(big) for s in inners)
            z['open_nonzero']=1
            if tiny: z['open_nonzero_tiny']=1
        return z
    sub=sum(j*v for j,v in prof if j<B)
    if sub>lam or any(j>=B and v>1 for j,v in prof):
        z['dropped_locked']=1
        return z
    z['separated_locked']=1
    if full: z['locked_nonzero']=1
    which=candidates[0]
    med=tuple(d for d,v in prof if B<=d<lam)
    selected=list(which)
    S=sum(which)
    uses_sub=False
    if S<a:
        S+=sub; uses_sub=True
        for j in med:
            if S>=a: break
            selected.append(j)
            S+=j
    assert a<=S<=b
    q=Counter(selected)
    denom=prod(comb(r,q[j]) for j,r in Counter(big+med).items())
    # Test independent left/right conditions for ALL divisors: does this actually
    # recover exactly the prescribed split? Include illegal splits of small powers.
    witnesses=0
    for u in product(*(range(v+1) for d,v in prof)):
        if sum(r*d for r,(d,v) in zip(u,prof))!=S: continue
        if any((r!=v if uses_sub else r!=0) for r,(d,v) in zip(u,prof) if d<B): continue
        L=tuple(d for r,(d,v) in zip(u,prof) if r)
        R=tuple(d for r,(d,v) in zip(u,prof) if r<v)
        if tuple(j for j in L if j>=lam)!=which: continue
        mids=tuple(j for j in selected if j<lam)
        lm=tuple(j for j in L if B<=j<lam)
        rm=tuple(j for j in R if B<=j<lam)
        if not mids:
            if lm: continue
        else:
            j=mids[-1]
            if any(i>j for i in lm) or any(i<j for i in rm): continue
            if lm.count(j)!=mids.count(j): continue
            assert S-j<a<=S
        assert Counter(d for d in L if d>=B)==q
        assert conv(mob(L),mob(R))==m
        witnesses+=1
    assert witnesses==denom,(n,prof,which,selected,witnesses,denom)
    z['witnesses']=witnesses
    if denom>1: z['tie_profiles']=1
    if any(0<q[j]<big.count(j) for j in big): z['big_ties']=1
    if any(0<q[j]<med.count(j) for j in med): z['tiny_ties']=1
    if uses_sub and sub and any(j<B and v>1 for j,v in prof): z['assigned_repeat']=1
    return z

def main():
    ns=[(12,3,5,3,2),(13,3,5,3,2),(14,3,6,4,3),(15,3,6,4,3),
        (16,4,7,4,3),(17,4,7,4,3),(18,5,8,4,3)]
    fs=fact(max(x[0] for x in ns))
    total=Counter()
    for n,a,b,lam,B in ns:
        hist=Counter(tuple(sorted((deg(p),v) for p,v in Counter(fs(x)).items()))
                     for x in range(1<<n,2<<n))
        z=Counter()
        for prof,count in hist.items():
            s=verify(n,a,b,lam,B,prof)
            z.update({k:v*count for k,v in s.items()})
        assert z['rows']==1<<n
        print('degree',n,'profiles',len(hist),dict(sorted(z.items())))
        total.update(z)
    for k in ('tiny_ties','big_ties','assigned_repeat','open1_repeat','open2','open_nonzero','locked_nonzero'):
        assert total[k]>0,k
    print('exhaustive toy assertions passed:',dict(sorted(total.items())))
    for z in range(1,4097):
        assert sum((2*i+4)*(z>>i) for i in range(z.bit_length()))<=12*z
    print('Bonferroni degree budget checks passed: z=1,...,4096')
if __name__=='__main__': main()
