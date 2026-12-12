"""Binary checks for the two discrete Hayes estimates and Walsh normalization."""
from fractions import Fraction
from functools import cache

def div(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        d=a.bit_length()-b.bit_length()
        q ^= 1<<d
        a ^= b<<d
    return q,a

def coprime(x,y):
    while y:
        x,y=y,div(x,y)[1]
    return x==1

@cache
def factors(x):
    for d in range(1,(x.bit_length()-1)//2+1):
        for y in range(1<<d,2<<d):
            q,r=div(x,y)
            if not r:
                return [y]+factors(q)
    return [x] if x!=1 else []

def mobius(x):
    f=factors(x)
    return (-1)**len(f) if len(set(f))==len(f) else 0

def word(a,b,n):
    return sum((div(a<<(i+1),b)[0]&1)<<i for i in range(n))

def fwht(v):
    h=1
    while h<len(v):
        for start in range(0,len(v),2*h):
            for j in range(start,start+h):
                v[j],v[j+h]=v[j]+v[j+h],v[j]-v[j+h]
        h*=2

def layer(n):
    N=2**n
    cells=[None]*N
    energy=0
    for j in range(n//2+1):
        m=0
        for D in range(1<<j,2<<j):
            units=[a for a in range(1<<j) if coprime(a,D)]
            phi=len(units)
            m+=Fraction(1,phi**2)
            c=Fraction(1,n*phi)
            energy+=c*c*(1<<j)
            for a in units:
                bits=word(a,D,n+1)
                step=2**(n//2+j)
                for v in range(bits%step,N,step):
                    assert cells[v] is None
                    term=mobius(D)*N*c*(-1)**(bits>>n) if bits%N==v else 0
                    cells[v]=(term,c)
        # Finite range only: at d=6 this normalized sum exceeds eight.
        assert m*(1<<j)<=9
    assert energy<=9*Fraction(n//2+1,n**2)
    f=[int(len(factors(N+x))==1) for x in range(N)]
    fwht(f)
    for v,(main,c) in enumerate(cells):
        # Raise to the fourth power to avoid floating-point comparisons.
        assert abs(f[v]-main)**4 < 16*2**(3*n+1)
        assert abs(main)<=N*c
        assert max(Fraction(abs(f[v]),N)-c,0)**4<=Fraction(32,N)
    return N

if __name__=='__main__':
    print(sum(layer(n) for n in range(1,13)), 'binary modes checked, degrees 1 through 12')
