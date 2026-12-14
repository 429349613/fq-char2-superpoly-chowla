"""Small q=3 anti-reflection certificates. No dependencies beyond Python 3.
All lists here have constant coefficient FIRST. Run without -O.
"""
from math import gcd
from struct import Struct

assert __debug__
# Lucas certificates: p -> (witness, support of p-1). Hints are all checked below.
lucas = {5: (2, (2,)), 11: (2, (2, 5)), 3: (2, (2,)), 13: (2, (2, 3)),
 313: (10, (2, 3, 13)), 7: (3, (2, 3)), 757: (2, (2, 3, 7)),
 1093: (5, (2, 3, 7, 13)), 6553: (10, (2, 3, 7, 13)), 23: (5, (2, 11)),
 47: (5, (2, 23)), 7333: (6, (2, 3, 13, 47)), 368089: (11, (2, 3, 7, 313)),
 73: (5, (2, 3)), 797161: (17, (2, 3, 5, 7, 13, 73)), 37: (2, (2, 3)),
 593: (3, (2, 37)), 4162861: (7, (2, 3, 5, 13, 593)), 17: (3, (2,)),
 277: (5, (2, 3, 23)), 19: (2, (2, 3)), 419: (2, (2, 11, 19)),
 1846794457: (11, (2, 3, 13, 17, 277, 419)), 29: (2, (2, 7)),
 59: (2, (2, 29)), 2243: (2, (2, 19, 59)), 41: (6, (2, 5)), 53: (2, (2, 13)),
 107: (2, (2, 53)), 103: (5, (2, 3, 17)), 10301: (2, (2, 5, 103)),
 4098005627: (2, (2, 11, 13, 107, 10301)), 2688291691313: (3, (2, 41, 4098005627)),
 2821964307371847613: (2, (2, 3, 13, 2243, 2688291691313))}
certified = {2}

def check_support(n, primes):
    for p in primes:
        assert p in certified and n % p == 0
        while n % p == 0:
            n //= p
    assert n == 1

for p, (w, factors) in lucas.items():
    check_support(p-1, factors)
    assert pow(w, p-1, p) == 1
    for q in factors:
        assert gcd(pow(w, (p-1)//q, p)-1, p) == 1
    certified.add(p)

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def rem(f, g):
    f = list(f)
    while len(f) >= len(g):
        c = f[-1]*g[-1]   # 1 and 2 are self-inverse
        off = len(f)-len(g)
        for j, b in enumerate(g):
            f[j+off] = (f[j+off]-c*b) % 3
        trim(f)
    return f

def coprime(f,g):
    while g:
        f, g = g, rem(f,g)
    return len(f) == 1

class Algebra:
    # F3[X]/H. No field assumption before rabin().
    def __init__(self,H):
        n = len(H)-1
        assert n >= 2 and H[-1] == 1 and 4*n < 65536
        self.H, self.n = H,n
        self.S = Struct('<'+'H'*n)
        self.one = [1]+[0]*(n-1)
        self.x = [0,1]+[0]*(n-2)
        self.M = []
        t = self.one
        for _ in range(n):
            self.M.append(int.from_bytes(self.S.pack(*t),'little'))
            for _ in range(3):
                t = self.mulx(t)

    def mulx(self,f):
        return [(a-b*f[-1])%3 for a,b in zip([0]+f[:-1],self.H)]

    def cube(self,f):
        # M[i] encodes X^(3i). Each unsigned lane is <=4n, no carry.
        v = sum(a*b for a,b in zip(f,self.M) if a)
        return [a%3 for a in self.S.unpack(v.to_bytes(2*self.n,'little'))]

    def powerx(self,e):
        digits = []
        while e:
            e,a = divmod(e,3)
            digits.append(a)
        t = self.one
        for a in reversed(digits):
            t = self.cube(t)
            for _ in range(a):
                t = self.mulx(t)
        return t

    def rabin(self):
        checks = {self.n//p for p in range(2,self.n+1) if self.n%p==0
                  and all(p%a for a in range(2,p))}
        t = self.x
        for i in range(1,self.n+1):
            t = self.cube(t)
            if i in checks:
                g = [(a-b)%3 for a,b in zip(t,self.x)]
                assert coprime(self.H,trim(g))
        assert t == self.x

def mult(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] = (c[i+j]+x*y)%3
    return c

def dickson13():
    a,b = [2],[0,1]
    for _ in range(12):
        c = [0]+b
        for j,x in enumerate(a):
            c[j] = (c[j]-x)%3
        a,b=b,c
    return b

def lift(H):
    D = dickson13()
    out = [H[-1]]
    for c in H[-2::-1]:
        out = mult(out,D)
        out[0] = (out[0]+c)%3
    return out

def descend(H):
    r = len(H)-1
    assert r%2 and r>1 and H[-1]==1 and H[:2]==[2,1] and not any(H[2::2])
    a = [0]*(r+1)
    for j in range(r,1,-2):
        a[j] = (H[j]+(a[3*j-2] if 3*j-2<=r else 0))%3
    h = a[:]
    h[0],h[1] = 2,1
    for i in range(1,r+1,3):
        h[1+(i-1)//3] = (h[1+(i-1)//3]-a[i])%3
    assert h==H
    return a

def full(H,factors):
    K = Algebra(H)
    K.rabin()
    r=K.n
    m=(3**r-1)//2
    check_support(m,factors)
    assert K.powerx(m)==K.one
    for p in factors:
        assert K.powerx(m//p)!=K.one
    a=descend(H)
    print('r',r,'projective order FULL; corresponding certified degree',3*m)
    return a

H5 = [2,1,0,1,0,1]
a = full(H5,[11])
P = [0]*364
P[0],P[2],P[3] = 2,1,1
for i,x in enumerate(a):
    j = (3**i-1)//2
    P[3*j] = (P[3*j]+x)%3
    P[j+2] = (P[j+2]-x)%3
assert [(j,x) for j,x in enumerate(P) if x]==[(0,2),(2,1),(3,1),(15,2),(39,1),(123,2),(363,1)]
Q=P[:]
Q[0],Q[2] = 1,2
Algebra(P).rabin()
Algebra(Q).rabin()
print('n=363 both polynomials directly irreducible by Rabin')

H9 = [2,1,0,1,0,1,0,2,0,1]
full(H9,[13,757])
full(lift(H9),[13,313,757,6553,7333,797161,4162861,1846794457,2821964307371847613])

H21 = [2,1,0,1,0,1,0,1,0,2,0,1,0,1,0,2,0,1,0,0,0,1]
full(H21,[13,1093,368089])
H273 = lift(H21)
descend(H273)
K=Algebra(H273)
assert K.n==273
K.rabin()
assert next(i for i in range(1,313) if pow(3,i,313)==1)==39
m=(3**273-1)//2
assert m%313==0 and (3**21-1)%313!=0
assert K.powerx(m//313)==K.one
print('r=273 Rabin irreducible, but X^((3^273-1)/626)=1: FAILS full order at new prime 313')

