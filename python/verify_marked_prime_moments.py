"""Exhaust equal-degree ordered distinct-prime witnesses over F2 and F4."""
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import perm


class Ring:
    def __init__(self, width):
        self.w = width
        self.q = 1 << width
        self.mask = self.q - 1

    def deg(self, x):
        return (x.bit_length() - 1) // self.w

    @cache
    def scalar(self, x, y):
        v = 0
        while y:
            if y & 1:
                v ^= x
            x <<= 1
            if x >= self.q:
                x ^= 3 if self.w == 1 else 7
            y >>= 1
        return v

    def mul(self, f, g):
        if self.w == 1:
            z = 0
            while g:
                if g & 1:
                    z ^= f
                f <<= 1
                g >>= 1
            return z
        z = 0
        for i in range(self.deg(f) + 1):
            for j in range(self.deg(g) + 1):
                a,b = (f>>(self.w*i))&self.mask,(g>>(self.w*j))&self.mask
                z ^= self.scalar(a,b)<<(self.w*(i+j))
        return z

    def rem(self, x, p):
        d=self.deg(p)
        while x and self.deg(x)>=d:
            e=self.deg(x)
            x ^= self.mul(x>>(self.w*e),p) << (self.w*(e-d))
        return x

    def monics(self, n):
        return range(self.q**n, 2*self.q**n)

    def irreducibles(self,n):
        return [f for f in self.monics(n)
                if all(self.rem(f,g) for j in range(1,n//2+1) for g in self.monics(j))]

    @cache
    def odd(self, f):
        x = 0
        for j in range((self.deg(f)+1)//2):
            c=(f>>(self.w*(2*j+1)))&self.mask
            root=next(r for r in range(self.q) if self.scalar(r,r)==c)
            x ^= root << (self.w*j)
        return x


def check(w,n,r,t,shifts):
    K=Ring(w)
    axes,marks=K.irreducibles(r),K.irreducibles(t)
    tuples=list(permutations(marks,len(shifts)))
    mean=Fraction(len(tuples),K.q**(len(shifts)*t))
    assert len(tuples)==perm(len(marks),len(shifts))
    bad=[pi for pi in axes if any(K.odd(K.mul(pi,h^k))==0 for h,k in combinations(shifts,2))]
    assert len(bad)<=len(shifts)*(len(shifts)-1)//2
    # Compute marks only on actually attainable rows. A and B share all the mark choices.
    @cache
    def divisors(x):
        return {p for p in marks if K.rem(x,p)==0}
    ys={}
    for pi in axes:
        shiftrows=[K.odd(K.mul(pi,h)) for h in shifts]
        @cache
        def weigh(x):
            sets=[divisors(x^h) for h in shiftrows]
            return sum(all(p in s for p,s in zip(P,sets)) for P in tuples)
        ys[pi]=[weigh(K.odd(K.mul(pi,F))) for F in K.monics(n)]
        assert Fraction(sum(ys[pi]),K.q**n)==mean
    for a,b in combinations(axes,2):
        assert Fraction(sum(x*y for x,y in zip(ys[a],ys[b])),K.q**n)==mean**2
    print(f"q={K.q},n={n},r={r},T={t},k={len(shifts)},axes={len(axes)}, "
          f"excluded={len(bad)}, tuples={len(tuples)}, EY={mean}, EY1Y2={mean**2}")


if __name__=="__main__":
    check(1,12,1,3,[0,2])
    check(1,14,3,3,[0,11])
    check(2,4,1,1,[0,4])
    check(2,6,1,1,[0,4,5])
