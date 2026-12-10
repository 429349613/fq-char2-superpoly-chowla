"""Exact finite enumerations for bin increments and signed axis freezing over F₂ and F₄."""
from collections import Counter
from fractions import Fraction
from functools import cache
from verify_marked_prime_moments import Ring
from itertools import product




def check_bin(width, target_degree, margin, bin_poly, slope):
    ring = Ring(width)
    p = ring.irreducibles(target_degree)[-1]
    assert ring.rem(ring.mul(bin_poly, slope), p)
    size = ring.q**target_degree
    roots = {ring.rem(ring.mul(x, x), p): x for x in range(size)}
    atoms = Counter(roots[ring.rem(ring.mul(slope, ring.mul(bin_poly, u)), p)]
                    for u in range(ring.q**margin))
    atom = Fraction(max(atoms.values()), ring.q**margin)
    assert atom == Fraction(1, ring.q**min(margin, target_degree))
    spans = {frozenset({0}): 1}
    for _ in range(3):
        nxt = Counter()
        for span, count in spans.items():
            for x, mult in atoms.items():
                if x not in span:
                    nxt[span | {x ^ z for z in span}] += count*mult
        spans = nxt
    bad = 1 - Fraction(sum(spans.values()), ring.q**(3*margin))
    assert bad <= 7*atom
    print(f"bin q={ring.q}, T={target_degree}, margin={margin}, "
          f"max atom {atom}, dependent triple {bad} <= {7*atom}")


def check_freezing(width, n, r, shifts, max_f):
    ring = Ring(width)
    q = ring.q
    assert (n+r)%2 == 1
    d = (n+r-1)//2
    m = n-d

    @cache
    def divrem(x, p):
        quotient = 0
        while x and ring.deg(x) >= ring.deg(p):
            e = ring.deg(x)
            term = (x >> (width*e)) << (width*(e-ring.deg(p)))
            x ^= ring.mul(term, p)
            quotient ^= term
        return quotient, x

    small_primes = [p for e in range(1, n//2+1) for p in ring.irreducibles(e)]

    @cache
    def factors(f):
        assert f
        counts = Counter()
        for p in small_primes:
            if ring.deg(p)*2 > ring.deg(f):
                break
            u, v = divrem(f, p)
            while v == 0:
                f = u
                counts[p] += 1
                u, v = divrem(f, p)
        if f != 1:
            counts[f] += 1
        return counts

    @cache
    def mu(f):
        fac = factors(f)
        return 0 if any(e > 1 for e in fac.values()) else (-1)**len(fac)

    checked = classes = no_trivial = 0
    signs = [1, 3, (q**n-1)//3]
    for pi, low in product(ring.irreducibles(r), range(max_f)):
        f = q**n + low
        rows = [ring.odd(ring.mul(pi, f^h)) for h in shifts]
        if not all(ring.rem(row, pi) for row in rows):
            continue
        freeze = q*q
        for row in rows:
            for p, e in factors(row).items():
                if e >= 2:
                    for _ in range(2*e):
                        freeze = ring.mul(freeze, p)
        deg_r = ring.deg(freeze)
        if deg_r > m:
            continue
        visited = set()
        direct = [0]*len(signs)
        frozen = [0]*len(signs)
        def axis(w):
            return ring.mul(pi, ring.mul(w, w))
        def walsh_mask(form, z):
            return (-1)**((form & z).bit_count() % 2)
        def mu_product(w):
            g = f^axis(w)
            out = 1
            for h in shifts:
                out *= mu(g^h)
            return out
        for w in range(q**m):
            val = mu_product(w)
            for j, form in enumerate(signs):
                direct[j] += val*walsh_mask(form, f^axis(w))
        for w0 in range(q**deg_r):
            classes += 1
            for v in range(q**(m-deg_r)):
                rv = ring.mul(freeze, v)
                w = w0 ^ rv
                assert w not in visited
                visited.add(w)
                val = mu_product(w)
                for j, form in enumerate(signs):
                    a = walsh_mask(form, f^axis(w0))
                    ell = walsh_mask(form, axis(rv))
                    assert a*ell == walsh_mask(form, f^axis(w))
                    frozen[j] += a*ell*val
        assert len(visited) == q**m and direct == frozen
        no_trivial += any(direct)
        checked += 1
    assert checked and no_trivial
    print(f"axis q={q}, n={n}, r={r}, k={len(shifts)}, "
          f"{checked} translates, {classes} residue classes, {no_trivial} nonzero Walsh vectors")


if __name__ == "__main__":
    check_bin(1, 5, 4, 7, 11)
    check_bin(1, 5, 6, 7, 5)
    check_bin(2, 3, 2, 5, 4)
    check_bin(2, 3, 4, 6, 7)
    check_freezing(1, 8, 1, [0, 2], 128)
    check_freezing(2, 6, 1, [0, 4], 48)
