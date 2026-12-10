"""Exact two-axis CRT ranks and upper-shift normalization over F4."""
from fractions import Fraction
from itertools import product

from verify_frontier_4a_v2 import GF4, p4_add, p4_divmod, p4_mul, p4_trim, p4_mu
from verify_narrow_prime_crt import column_rank


def monics(n):
    return [digits+(1,) for digits in product(range(4), repeat=n)]


def primes(n):
    divisors = [p for d in range(1,n//2+1) for p in monics(d)]
    return [f for f in monics(n) if all(p4_divmod(f,p)[1] for p in divisors)]


def encode(p):
    return sum(c << (2*j) for j,c in enumerate(p))


def odd_coordinate(p):
    return p4_trim(tuple(GF4.SQRT[c] for c in p[1::2]))


def field_ranks(A):
    axes, slopes = [(2,1),(3,1)], [(1,1),(2,1)]
    m = A-(A+1)//2
    T = ((m+1)//2,m//3)
    ps = list(product(*(primes(t) for t in T)))
    columns = {}
    for i,pi in enumerate(axes):
        for row,b in enumerate(slopes):
            for P in primes(T[row]):
                cols = []
                for j in range(A):
                    for e in (1,2):
                        coef = odd_coordinate(p4_mul(pi,(0,)*j+(e,)))
                        cols.append(encode(p4_divmod(p4_mul(b,coef),P)[1]))
                columns[i,row,P] = cols
    half = []
    for i in range(2):
        channels = [[u | (v << (2*T[0])) for u,v in zip(columns[i,0,p],columns[i,1,q])]
                    for p,q in ps]
        assert all(column_rank(x) == 2*sum(T) for x in channels)
        half.append(channels)
    for left,right in product(*half):
        assert column_rank([l | (r << (2*sum(T))) for l,r in zip(left,right)]) == 4*sum(T)
    u = Fraction(len(ps),4**sum(T))
    print(f"F4 A={A}, marker degrees={T}, mean={u}, mixed mean={u*u}, mixed tuples={len(ps)**2}")


def scale(s,d,f):
    def power(k):
        if k % 3 == 0:
            return 1
        return s if k % 3 == 1 else GF4.MUL[s][s]
    return tuple(GF4.MUL[c][power(j-d)] for j,c in enumerate(f))


def normalization():
    A,B = 3,1
    long,short = monics(A),monics(B)
    h = (2,3,0,1,2,3)
    s = GF4.INV[h[-1]]
    normalized = scale(s,A+B,h)
    assert normalized[-1] == 1
    phases = [(1,0),(0,1),(-1,0),(0,-1)]
    sums = [[0,0],[0,0]]
    for a,b in product(long,short):
        # On the transformed monic space pull both coefficients back by s inverse.
        for idx in range(2):
            p,q = (a,b) if idx == 0 else (scale(GF4.INV[s],A,a),scale(GF4.INV[s],B,b))
            u,v = phases[(encode(p)+2*(encode(p)//4))%4]
            w,z = phases[(encode(q)+1)%4]
            sign = p4_mu(p4_add(p4_mul(a,b),h if idx == 0 else normalized))
            sums[idx][0] += (u*w-v*z)*sign
            sums[idx][1] += (u*z+v*w)*sign
        assert p4_mu(p4_add(p4_mul(a,b),h)) == p4_mu(p4_add(p4_mul(scale(s,A,a),scale(s,B,b)),normalized))
    assert sums[0] == sums[1]
    print(f"Nonmonic upper target: {len(long)*len(short)} pairs, weighted numerator={sums[0]}")


def mixed_slope_gram(A):
    B,t = 1,2
    large,small = monics(A),monics(B)
    axes,markers = primes(1),primes(t)
    h = (2,1) if A%2 == 0 else (3,) + (0,)*(A+B) + (1,)
    signs = [[p4_mu(p4_add(p4_mul(a,b),h)) for b in small] for a in large]
    def local_witness(pi,b,a):
        u = odd_coordinate(p4_mul(pi,p4_mul(b,p4_add(p4_mul(b,a),h))))
        return sum(not p4_divmod(u,P)[1] for P in markers)
    raw = [[[local_witness(pi,b,a) for b in small] for a in large] for pi in axes]
    L,H,I = len(small),len(large),len(axes)
    den = Fraction(len(markers),4**t)
    bs,xs = range(L),range(H)
    for grid in raw:
        assert all(Fraction(sum(grid[x][b] for x in xs),H) == den for b in bs)
    G = D = Gram = Fraction()
    for b,c in product(bs,repeat=2):
        row = [signs[x][b]*signs[x][c] for x in xs]
        Gram += abs(Fraction(sum(row),H))
        G += sum(abs(Fraction(sum(grid[x][b]*grid[x][c]*row[x] for x in xs),H)) for grid in raw)/I
        D += sum((Fraction(sum(grid[x][b]*grid[x][c] for grid in raw),I)-den**2)**2 for x in xs)/H
    G, D, Gram = G/(L*L), D/(L*L), Gram/(L*L)
    assert max(0,den**2*Gram-G)**2 <= D
    E = max(sum((Fraction(sum(g[x][b]*j[x][b] for b in bs),L)-den**2)**2 for x in xs)/H
            for i,g in enumerate(raw) for j in raw[i+1:])
    M = max(max(map(max,grid)) for grid in raw)
    assert max(0,D-Fraction(M**4,I)-E)**2 <= 4*den**4*E
    print(f"F4 A={A}, mixed-axis L2={E}, signed marked mean={G}, slope discrepancy={D}")


if __name__ == "__main__":
    field_ranks(12)
    field_ranks(13)
    normalization()
    mixed_slope_gram(4)
    mixed_slope_gram(5)
