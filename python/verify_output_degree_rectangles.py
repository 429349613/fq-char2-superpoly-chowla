"""Exact output-layer rectangles in the full shift box with adaptive row and column weights."""

from fractions import Fraction
from itertools import product
from verify_walsh_square_divisors import lam, mu, mult


def check(A, B, f):
    n, D = A+B, A+B+2
    av, bv = range(1 << A, 2 << A), range(1 << B, 2 << B)
    U = [Fraction(1, 2**((D-j-1)//2)) for j in range(D)]
    raw = Fraction()
    upper = Fraction()
    equal = []
    for h in range(1<<D):
        inputs = [[mult(a,b)^h for b in bv] for a in av]
        mat = [[f(z) for z in row] for row in inputs]
        layers = [[[f(z) if z.bit_length()==j+1 else 0 for z in row] for row in inputs] for j in range(D)]
        assert all(sum(l[i][k] for l in layers)==mat[i][k] for i in range(len(av)) for k in range(len(bv)))
        def rectangle(M):
            return Fraction(sum(sum(x*y for x,y in zip(r,s))**2 for r in M for s in M),
                            (len(av)*len(bv))**2)
        rhs = sum(U)**3*sum(rectangle(M)/u**3 for M,u in zip(layers,U))
        largest = 0
        for beta in product((-1,1), repeat=len(bv)):
            signed = sum(abs(sum(b*w for b,w in zip(row,beta))) for row in mat)
            largest = max(largest, signed)
        left = Fraction(largest,len(av)*len(bv))**4
        assert left <= rhs
        raw += left
        upper += rhs
        if h.bit_length()==n+1:
            equal.append(left)
    assert raw<=upper and len(equal)==1<<n
    print(A, B, f.__name__, "shifts", 1<<D, "equal-degree shifts", len(equal), "fourth moment", raw/(1<<D))


if __name__=='__main__':
    for a,b in ((2,1),(2,2),(3,2)):
        for arith in (mu,lam):
            check(a,b,arith)
