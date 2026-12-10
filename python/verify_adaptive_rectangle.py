"""Exact rectangle bound for complex weights chosen separately for every matrix."""

from itertools import product

from verify_walsh_square_divisors import factors, lam, mult, mu


def two_rectangles(k):
    rows, cols = len(k), len(k[0])
    direct = sum(k[a][b]*k[c][b]*k[a][d]*k[c][d]
                 for a, c, b, d in product(range(rows), range(rows), range(cols), range(cols)))
    gram = sum(sum(k[a][b]*k[a][d] for a in range(rows))**2
               for b, d in product(range(cols), repeat=2))
    assert direct == gram >= 0
    return direct


def adaptive_phase(k):
    rows, cols = len(k), len(k[0])
    rectangle = two_rectangles(k)
    best = 0
    phases = (1, -1, 1j, -1j)
    for aphase in product(phases, repeat=rows-1):
        a = (1,) + aphase
        partial = tuple(sum(a[i]*k[i][b] for i in range(rows)) for b in range(cols))
        for bphase in product(phases, repeat=cols-1):
            b = (1,) + bphase
            s = sum(b[j]*partial[j] for j in range(cols))
            sq = int(s.real)**2 + int(s.imag)**2
            assert sq**2 <= rows**2*cols**2*rectangle
            best = max(best, sq)
    return best


if __name__ == "__main__":
    total = 0
    for vals in product((-1,0,1), repeat=6):
        matrix = (vals[:3], vals[3:])
        adaptive_phase(matrix)
        total += 1
    assert adaptive_phase(((1,-1),(-1,1))) == 16
    print("All ternary 2 by 3 kernels with fourth-root phase weights:", total)

    short = [p for p in range(8,16) if len(factors(p)) == 1]
    long = [p for p in range(16,32) if len(factors(p)) == 1]
    for f in (mu, lam):
        values = [adaptive_phase([[f(mult(a,b)^h) for b in short] for a in long]) for h in range(128)]
        print("Prime pairs, shift-adaptive squared numerators:", f.__name__,len(values),min(values),max(values))
