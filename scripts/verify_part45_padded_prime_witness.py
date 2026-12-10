"""Check the exact padded prime-marker covariance over actual polynomial axes."""

from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_marked_prime_moments import Ring


def fibre_components(pairs):
    """Connected bipartite components are the common labels of the two axes."""
    neighbours = defaultdict(set)
    for u, v in pairs:
        neighbours[(0, u)].add((1, v))
        neighbours[(1, v)].add((0, u))
    remaining = set(neighbours)
    while remaining:
        start = remaining.pop()
        stack, left, right = [start], set(), set()
        while stack:
            side, u = stack.pop()
            (left if side == 0 else right).add(u)
            new = neighbours[side, u] & remaining
            remaining.difference_update(new)
            stack.extend(new)
        yield left, right


def check(width, a_degree, axis_degree, marker_degree, core_degree, shift):
    ring = Ring(width)
    axes = ring.irreducibles(axis_degree)[:2]
    markers = ring.irreducibles(marker_degree)
    cores = list(ring.monics(core_degree))
    primes = [p for d in range(1, core_degree+1) for p in ring.irreducibles(d)]
    inputs = list(ring.monics(a_degree))
    denominator = ring.q**marker_degree
    mean_numerator = len(markers)

    projections = [[ring.odd(ring.mul(pi, a)) for a in inputs] for pi in axes]
    pairs = Counter(zip(*projections))
    components = list(fibre_components(pairs))
    for left, right in components:
        multiplicities = {pairs[u, v] for u in left for v in right}
        assert len(multiplicities) == 1 and 0 not in multiplicities
    assert len({(len(left), len(right)) for left, right in components}) == 1

    def counts(pi, u):
        row = []
        for core in cores:
            divisors = [p for p in primes if ring.rem(core, p) == 0]
            excluded = (pi in divisors or any(ring.rem(shift, p) == 0 or
                        ring.rem(core, ring.mul(p, p)) == 0 for p in divisors))
            if excluded:
                row.append(mean_numerator)
            else:
                conductor = ring.mul(core, u) ^ ring.odd(ring.mul(pi, ring.mul(core, shift)))
                assert conductor != 0
                row.append(denominator * sum(ring.rem(conductor, p) == 0 for p in markers))
        return row

    matrices = [{u: counts(pi, u) for u in projection}
                for pi, projection in zip(axes, projections)]
    for matrix in matrices:
        for i in range(len(cores)):
            assert sum(row[i] for row in matrix.values()) == len(matrix)*mean_numerator

    direct, matched = 0, Fraction()
    for i in range(len(cores)):
        for b in range(len(cores)):
            centered = [{u: row[i]*row[b]-mean_numerator**2 for u, row in matrix.items()}
                        for matrix in matrices]
            direct += sum(count * centered[0][u] * centered[1][v] for (u, v), count in pairs.items())
            for left, right in components:
                matched += Fraction(sum(centered[0][u] for u in left) * sum(centered[1][v] for v in right),
                                    len(left)*len(right))
    assert Fraction(direct, len(inputs)) == matched / len(components)
    return len(pairs)*len(cores)**2


if __name__ == "__main__":
    comparisons = 0
    for width, a_degree, radius, marker, core in ((1, 8, 3, 4, 3), (1, 9, 3, 4, 3),
                                                   (2, 3, 2, 2, 1), (2, 4, 2, 2, 1)):
        for shift in (1, (1 << (width*(a_degree+core+1))) ^ 2):
            comparisons += check(width, a_degree, radius, marker, core, shift)
    print(f"Verified {comparisons} row and slope-pair cases over both parities and shift heights.")
