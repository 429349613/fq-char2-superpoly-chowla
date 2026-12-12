"""Exact finite centering, normalization and maximum for degree patterns."""
from collections import Counter
from fractions import Fraction as Q

from verify_extension_rough import factor, deg, local
from math import prod


def check(n):
    N = 1 << n
    fs = [factor(f) for f in range(N, 2*N)]
    ps = [i for i, t in enumerate(fs) if len(t) == 1]
    shifts = [h for h in range(1, N) if h % 2 == 0 and h.bit_count() % 2 == 0]
    s = {h: prod(local(p, h) for p in range(2, N) if factor(p) == (p,))
         for h in shifts}
    r = Q(n * len(ps), N)
    assert 2*r >= 1 and (1-r)**2 <= Q(4, N)
    cols = 0
    for u in (Q(5, 2), Q(3), Q(9, 2)):
        labels = [[(tuple(sorted(map(deg, t))), b) for b in (False, True)
                   if min(map(deg, t))*u > n and (not b or len(set(t)) == len(t))]
                  for t in fs]
        counts = Counter(p for row in labels for p in row)
        L = max(Q(N, m) for m in counts.values())
        cols += len(counts)
        rows = []
        for h in shifts:
            hits = Counter(p for x in ps for p in labels[x ^ h])
            t = sum((x ^ h) in ps for x in ps)
            y = s[h] - Q(n*n*t, N)
            errors = []
            for p, m in counts.items():
                err = Q(n*n, N) * (hits[p] - Q(m*t, len(ps)))
                rel = n*hits[p] / (m*s[h])-1
                assert rel == N*err/(n*m*s[h]) - y/(r*s[h]) + (1-r)/r
                assert rel**2 <= 972*L**2 * (err**2+y**2+(1-r)**2)
                errors.append(rel**2)
            rows.append(errors)
        assert sum(max(row) for row in rows) <= sum(sum(col) for col in zip(*rows))
    return cols


if __name__ == "__main__":
    print("Pattern normalizations:", sum(check(n) for n in range(4, 11)))
