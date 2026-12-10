"""Independent binary polynomial sieve and degree-parity checks."""
import math


def mul(x,y):
    ans=0
    while y:
        if y & 1:
            ans ^= x
        y >>= 1
        x <<= 1
    return ans


def mobius_table(D):
    mu=[1]*(2<<D)
    mu[0]=0
    prime_counts=[0]*(D+1)
    composite=bytearray(2<<D)
    for p in range(2,2<<D):
        if composite[p]:
            continue
        d=p.bit_length()-1
        prime_counts[d]+=1
        x=0
        for i in range(1,(2<<D)>>d):
            x ^= p<<((i & -i).bit_length()-1)
            if x!=p:
                composite[x]=1
            mu[x]=-mu[x]
        if 2*d<=D:
            p2=mul(p,p)
            x=0
            for i in range(1,(2<<D)>>(2*d)):
                x ^= p2<<((i & -i).bit_length()-1)
                mu[x]=0
    return mu,prime_counts


def sf(x):
    return x>0 and all(x % (p*p) for p in range(2,math.isqrt(x)+1))


if __name__=='__main__':
    D=18
    mu,I=mobius_table(D)
    rows=[]
    for n in range(1,D+1):
        terms=[mu[f]*mu[f^1] for f in range(1<<n,2<<n)]
        c=sum(terms);q=sum(t*t for t in terms)
        if n>=3:
            assert (c-q)%8==0
        if n>=5:
            m=(n-1)//2
            assert (c-4*I[m])%8==0
            assert (c%8==4)==(m%2==0 and sf(m//2))
        assert (I[n]%2==1)==(n%2==0 and sf(n//2))
        rows.append((n,c,q))
    # Exact factorization-free necklace inversion in increasing degrees.
    Amax=5000
    degcounts=[0]*(Amax+1)
    lower=[0]*(Amax+1)
    for k in range(1,Amax+1):
        num=(1<<k)-lower[k]
        degcounts[k],rem=divmod(num,k)
        assert rem==0
        assert (degcounts[k]&1)==(k%2==0 and sf(k//2))
        for m in range(2*k,Amax+1,k):
            lower[m]+=num
    print("Direct C1,Q1 pairs and all F2 irreducible counts through n=18:",rows)
    print("Independent exact necklace divisions and support checks:",Amax)
