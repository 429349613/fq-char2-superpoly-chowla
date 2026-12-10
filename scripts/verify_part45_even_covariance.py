"""Exhaust the even-coordinate fibre product and its normalized covariance."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_marked_prime_moments import Ring


def check(width, r, d):
    ring = Ring(width)
    q = ring.q
    A = 2 * d - r
    box = range(q**d)
    axes = ring.irreducibles(r)

    def even_part(f):
        return ring.odd(f << width)

    def monic_associate(f):
        lc = f >> (width * ring.deg(f))
        inverse = next(x for x in range(1, q) if ring.scalar(x, lc) == 1)
        return ring.mul(inverse, f)

    values = {p: [ring.odd(ring.mul(p, a)) for a in ring.monics(A)] for p in axes}
    for pi, tau in combinations(axes, 2):
        product = ring.mul(pi, tau)
        D = monic_associate(ring.odd(product))
        sigma = even_part(product)
        e = ring.deg(D)
        candidates = [
            z for z in range(q**e)
            if not ring.rem(ring.mul(z, ring.odd(pi)) ^ ring.odd(tau), D)
            and not ring.rem(ring.mul(z, even_part(pi)) ^ even_part(tau), D)
        ]
        assert len(candidates) == 1
        left, right = defaultdict(list), defaultdict(list)
        for groups, prime, coefficient, multiplier in (
            (left, pi, candidates[0], sigma), (right, tau, 1, pi)
        ):
            offset = values[prime][0]  # The first monic input is X^A.
            for u in box:
                v = u ^ offset
                label = ring.rem(ring.mul(coefficient, v), D), ring.mul(multiplier, v) >> (width*(d+e))
                groups[label].append(u)
            assert len(groups) == q**r
            assert all(len(fibre) == q**(d-r) for fibre in groups.values())
        assert left.keys() == right.keys()
        joint = Counter(zip(values[pi], values[tau]))
        assert joint == Counter((u, v) for label in left for u in left[label] for v in right[label])

        f = [(5*x*x + 7*x + 1) % 17 - 8 for x in box]
        g = [(3*x*x + 2*x + 5) % 13 - 6 for x in box]
        mf, mg = Fraction(sum(f), len(box)), Fraction(sum(g), len(box))
        cov = sum((f[u]-mf)*(g[v]-mg) for u, v in joint) / len(joint)
        lf = {z: sum(f[u]-mf for u in a) / len(a) for z, a in left.items()}
        rg = {z: sum(g[v]-mg for v in a) / len(a) for z, a in right.items()}
        assert cov == sum(lf[z]*rg[z] for z in left) / len(left)
        assert cov**2 <= sum(x*x for x in lf.values()) * sum(y*y for y in rg.values()) / len(left)**2
    return len(axes)*(len(axes)-1)//2


if __name__ == "__main__":
    cases = [(1, 1, 1), (1, 3, 3), (1, 3, 5), (1, 4, 5), (2, 1, 2), (2, 2, 2), (2, 2, 3)]
    count = sum(check(*case) for case in cases)
    print(f"{count} axis pairs over F2 and F4: exact images, uniform fibres and covariance verified.")
