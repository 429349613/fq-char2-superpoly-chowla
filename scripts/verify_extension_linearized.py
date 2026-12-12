"""Finite checks for common square classes, affine multiples, and fibre sizes."""
from itertools import product
from random import Random

# Polynomials over F_4, little-endian base-four digits with a^2 = a+1.
def deg(x):
    return (x.bit_length()-1)//2

def mul(x,y):
    v=0
    while y:
        a=y&3
        if a&1:
            v ^= x
        if a&2:
            z=x
            i=0
            while z:
                v ^= (0,2,3,1)[z&3]<<i
                z >>= 2
                i += 2
        x <<= 2
        y >>= 2
    return v

def sq(x):
    return mul(x,x)

def div(x,y):
    assert y
    q=0
    while x and deg(x)>=deg(y):
        c=mul(x>>(2*deg(x)),sq(y>>(2*deg(y))))
        z=c<<(2*(deg(x)-deg(y)))
        q ^= z
        x ^= mul(z,y)
    return q,x

def normalize(x):
    assert x
    u=x>>(2*deg(x))
    x=mul(x,sq(u))
    b=sq(u)
    for d in range(1,deg(x)//2+1):
        for f in range(4**d,2*4**d):
            while True:
                v,r=div(x,sq(f))
                if r:
                    break
                x=v
                b=mul(b,f)
    return x,b

def family(q,a,b,c,x):
    x0=x
    y=0
    for coeff in c:
        y ^= mul(x,coeff)
        x=sq(x)
    return mul(q,sq(y)) ^ mul(a,x0) ^ b

def run():
    rnd=Random(1733)
    count=0
    for q in range(1,4**5):
        r,s=normalize(q)
        assert mul(r,sq(s))==q and r>>(2*deg(r))==1 and r
        assert all(div(r,sq(h))[1] for h in range(4,4**(deg(r)//2+1)))
        for d in range(4):
            a=rnd.randrange(1,64)
            b=rnd.randrange(64)
            c=[rnd.randrange(64) for _ in range(d)]+[rnd.randrange(1,64)]
            m=rnd.randrange(1,32)
            v=m
            cp=[]
            for f in c:
                cp.append(mul(mul(f,s),v))
                v=sq(v)
            h=max(map(deg,[q,a,b]+c))
            assert cp[-1] and max(map(deg,[r,mul(a,m),b]+cp))<=2*h+2**d*deg(m)
            for x in range(5):
                assert family(q,a,b,c,mul(m,x))==family(r,mul(a,m),b,cp,x)
                count+=1
    for n,h,v in product(range(1,81),repeat=3):
        if h<n and v<=n:
            b=max(2*(n-h-1)-1,0)//v
            assert max(0,b.bit_length()-1)+3<=4+(n//v).bit_length()-1
    print(f"F4 common square class and multiplier identities: {count} checks passed")
    print("Infinity degree comparison through degree 80 passed")



def binary_mul(x,y):
    z=0
    while y:
        if y&1:
            z ^= x
        x <<= 1
        y >>= 1
    return z

def check_prime_band():
    # Trial-sieve all monics of degree <= 16, recording distinct prime degrees.
    size=1<<17
    largest=[0]*size
    mass=[0]*size
    pi=[0]*17
    for p in range(2,size):
        if largest[p]:
            continue
        j=p.bit_length()-1
        pi[j]+=1
        for y in range(1,size>>j):
            f=binary_mul(p,y)
            largest[f]=j
            if 10<=j<=11:
                mass[f]+=j
    n,ell,b=15,4,11
    for h,c in [(1,0),(2,1),(7,3),(7,7),(6,16)]:
        vals=[binary_mul(h,x)^c for x in range(2**n)]
        d=max(f.bit_length()-1 for f in vals)
        total=sum(mass[f] for f in vals)
        expected=sum(j*pi[j]*(2**(n-j)-int(0 in vals)) for j in (10,11))
        assert total==expected
        count=sum(largest[f]>b for f in vals)
        assert b*count + (b-2*ell-1)*2**n <= (d+2)*2**n
    print('Binary affine first moment: five layers of 32768 parameters passed')

if __name__ == "__main__":
    run()
    check_prime_band()
