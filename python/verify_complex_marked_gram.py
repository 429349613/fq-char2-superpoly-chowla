"""Exact binary-polynomial checks of the complex Gram transfer and its two schedules."""
from fractions import Fraction
from itertools import product
from random import Random

from verify_part42_large_sieve import axis, mul, primes, qr
from verify_walsh_square_divisors import mu, lam


def mean(xs):
    xs = list(xs)
    return Fraction(sum(xs), len(xs))


def check_gram(A, B, t, high, function):
    axes = primes(1)
    marker = primes(t)
    long = range(1 << A, 2 << A)
    short = range(1 << B, 2 << B)
    p = Fraction(len(marker), 1 << t)
    # Both targets share the nonsquarefree divisor T² with one short slope.
    h = 20 if not high else (1 << (A+B+1)) ^ 20
    assert (A+1) % 2 == (0 if high else 1)
    Z = [[[sum(qr(axis(pi, mul(b, mul(b, a) ^ h)), P)[1] == 0 for P in marker)
           for b in short] for a in long] for pi in axes]
    K = [[function(mul(a,b) ^ h) for b in short] for a in long]
    xvals, bvals, ivals = range(len(long)), range(len(short)), range(len(axes))
    M = max(max(row) for matrix in Z for row in matrix)
    assert M <= 4
    for i,b in product(ivals,bvals):
        assert mean(Z[i][x][b] for x in xvals) == p
    mixed_error = max(mean((mean(Z[i][x][b]*Z[j][x][b] for b in bvals)-p*p)**2 for x in xvals)
                      for i,j in product(ivals, repeat=2) if i != j)
    signed = mean(abs(mean(Z[i][x][b]*Z[i][x][c]*K[x][b]*K[x][c] for x in xvals))
                  for i,b,c in product(ivals,bvals,bvals))
    gram = mean(abs(mean(K[x][b]*K[x][c] for x in xvals)) for b,c in product(bvals,repeat=2))
    other = mean(abs(mean(K[x][b]*K[x][c] for x in xvals)) if b!=c else 0
                 for b,c in product(bvals,repeat=2))
    assert gram-other <= Fraction(1,len(short))
    # The first short slope is a multiple of T². So is h.
    if function is mu:
        assert all(K[x][0] == 0 for x in xvals)
    else:
        assert all(abs(K[x][0]) == 1 for x in xvals)
        assert gram-other == Fraction(1,len(short))
    discrepancy = mean((mean(Z[i][x][b]*Z[i][x][c] for i in ivals)-p*p)**2
                       for x,b,c in product(xvals,bvals,bvals))
    # Write the two inequalities using rational positive parts instead of rounding square roots.
    assert max(0,discrepancy-Fraction(M**4,len(axes))-mixed_error)**2 <= 4*p**4*mixed_error
    assert max(0,p*p*gram-signed)**2 <= discrepancy
    roots = [(1,0),(0,1),(-1,0),(0,-1)]
    rng = Random(A+B+t)
    nonzero = 0
    for _ in range(30):
        beta = [rng.choice(roots) for b in bvals]
        real = imag = 0
        for x in xvals:
            row_re = sum(K[x][b]*beta[b][0] for b in bvals)
            row_im = sum(K[x][b]*beta[b][1] for b in bvals)
            # Adapt the long-side phase to the complete complex row.
            u,v = max(roots,key=lambda z: z[0]*row_re-z[1]*row_im)
            real += u*row_re-v*row_im
            imag += v*row_re+u*row_im
        square = Fraction(real**2+imag**2,(len(long)*len(short))**2)
        nonzero += square > 0
        assert square <= gram
        assert max(0,p*p*square-signed)**2 <= discrepancy
    assert nonzero == 30
    print(f"A={A}, B={B}, high={high}, {function.__name__}, max witness={M}, "
          f"gram={gram}, marked signed={signed}")


def schedule_edges():
    counts = [0,0,0]
    for S in (40000,50001,131071,1000003):
        for j in range(8):
            n = 2*S*(16*S+11+j) + (17*j)
            end = (n-(2000*n+S-1)//S)//4
            for B in (n//20-1,n//20,n//20+1,end-1,end):
                assert 2000*n <= S*(n-4*B)
                for high in (0,1):
                    A = n-B-high
                    r = 2*(n//(2*S)) + (A+1-high)%2
                    d = (A+r)//2
                    m = A-d
                    cap = 2+22*r
                    assert (A+r)%2 == 1-high and cap <= 100*r
                    if 20*B <= n:
                        t,z = (m+1)//2,m//3
                        assert 0 < z < t and t+z <= m and B+2*r+2*cap < z
                        assert d+B+4*r <= m+z and t+4*r <= m and r+2*m <= A+1
                        counts[0] += 1
                    if n <= 20*B:
                        t = max((A+3)//4,B+160*r)
                        assert (m+1)//2 <= t and t+4*r <= m and d+B+4*r <= m+t
                        assert max(0,2*d-A)+2*max(0,2*t-d)+100*r <= B
                        counts[1] += 1
                    if n == 20*B:
                        counts[2] += 1
    assert all(counts)
    print(f"Exact integer schedules at the two boundaries: narrow={counts[0]}, wide={counts[1]}, overlap={counts[2]}")


if __name__ == "__main__":
    for A,B,t,high in ((6,2,3,False),(7,2,3,True),(8,3,4,False),(9,3,4,True)):
        for f in (mu,lam):
            check_gram(A,B,t,high,f)
    schedule_edges()
