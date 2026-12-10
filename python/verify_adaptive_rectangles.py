"""Check moving-target rectangles and their degeneracies in exact integer arithmetic."""

from itertools import product
from verify_walsh_square_divisors import factors, lam, mult, mu


def check(A, B, primes):
    a = [p for p in range(1 << A, 2 << A) if not primes or factors(p) == (p,)]
    b = [p for p in range(1 << B, 2 << B) if not primes or factors(p) == (p,)]
    n = A+B
    m = len(a)*len(b)
    repeated = total = 0
    corners = {}
    for p, r, q, s in product(a, a, b, b):
        z = (mult(p, q), mult(r, q), mult(p, s), mult(r, s))
        repeated += len(set(z)) < 4
        total += 1
        corners[z] = corners.get(z, 0)+1
    assert repeated*len(a)*len(b) <= total*(3*len(b)+len(a))
    for shifts in (range(1 << n), range(2 << n, 4 << n)):
        distinct = [z for z in corners if len(set(z)) == 4]
        for f in (mu, lam):
            rect_total = max_offdiag = 0
            for z, multz in corners.items():
                v = sum(f(h ^ z[0])*f(h ^ z[1])*f(h ^ z[2])*f(h ^ z[3]) for h in shifts)
                rect_total += multz*v
                if len(set(z)) == 4:
                    max_offdiag = max(max_offdiag, abs(v))
            assert 0 <= rect_total <= repeated*len(shifts)+(total-repeated)*max_offdiag
            for h in (shifts[0], shifts[len(shifts)//2], shifts[-1]):
                mat = [[f(h ^ mult(p,q)) for q in b] for p in a]
                r = sum(sum(x*y for x,y in zip(row,other))**2 for row in mat for other in mat)
                for beta in product([-1,1],repeat=len(b)):
                    best = sum(abs(sum(x*y for x,y in zip(row,beta))) for row in mat)
                    assert best**4 <= r*m**2
    print(f"A={A}, B={B}, prime rows={primes}, repeated={repeated}/{total}, shifts and adaptive signs passed")


if __name__ == "__main__":
    for A,B in [(1,1),(2,1),(2,2),(3,2),(3,3)]:
        for prime in (False,True):
            check(A,B,prime)
