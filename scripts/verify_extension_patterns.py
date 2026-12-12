"""Binary degree-pattern classes. Check exact counts independently of ordering."""

from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod

from verify_extension_rough import deg, factor


def partitions(n, z):
    if n == 0:
        yield ()
    for a in range(z, n+1):
        for later in partitions(n-a, a):
            yield (a, *later)


def verify(n, u, counts):
    z = n // u + 1
    patterns = list(partitions(n, z))
    K = -(-u.numerator // u.denominator)
    assert len(patterns) <= (K+1) * (n+1)**K
    all_counts = Counter()
    primitive = Counter()
    for f in range(1 << n, 2 << n):
        fs = factor(f)
        ds = tuple(sorted(map(deg, fs)))
        if min(ds) >= z:
            all_counts[ds] += 1
            if len(set(fs)) == len(fs):
                primitive[ds] += 1
    assert set(all_counts) <= set(patterns)
    for ds in patterns:
        r = len(ds)
        assert r < u
        cv = Counter(ds)
        total = prod(comb(counts[d]+k-1, k) for d, k in cv.items())
        distinct = prod(comb(counts[d], k) for d, k in cv.items())
        assert total == all_counts[ds] and distinct == primitive[ds]
        choices = prod(counts[d] for d in ds)
        collisions = factorial(r) * (n+1) * 2**(n-z)
        assert choices <= factorial(r)*distinct + collisions
        if 2*n**r*choices >= 2**n and 4*n**r*collisions <= 2**n:
            assert 4*factorial(r)*n**r*distinct >= 2**n
            assert 4*factorial(K)*n**K*total >= 2**n
    return len(patterns)


if __name__ == "__main__":
    counts = Counter(deg(f) for f in range(2, 2**15) if factor(f) == (f,))
    print("Pattern checks:", sum(verify(n, u, counts) for n in range(1, 15)
          for u in map(Fraction, ("1.25", "2", "2.5", "3", "4.5", "7", "16"))))
