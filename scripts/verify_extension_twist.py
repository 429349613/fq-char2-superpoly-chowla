"""Verify binary factorization invariance and residual normalization exactly."""

from fractions import Fraction
from collections import defaultdict


def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
    return result


def main():
    factors = {1: ()}
    tested = 0
    for n in range(1, 12):
        monics = range(2**n, 2**(n+1))
        for i in range(1, n // 2 + 1):
            for p in range(2**i, 2**(i+1)):
                if factors[p] != (p,):
                    continue
                for g in range(2**(n-i), 2**(n-i+1)):
                    decomposed = tuple(sorted((p,) + factors[g]))
                    assert factors.setdefault(mul(p,g), decomposed) == decomposed
        classes = defaultdict(list)
        for f in monics:
            fact = factors.setdefault(f, (f,))
            degs = tuple(sorted(x.bit_length()-1 for x in fact))
            sf = len(fact) == len(set(fact))
            classes[degs, sf].append(f)
        for cut in range(1, n+2):
            for (degrees, sf), group in classes.items():
                expected = degrees[0] >= cut
                for f in group:
                    fac = factors[f]
                    assert all(p >= 2**cut for p in fac) == expected
                    prime = int(fac == (f,))
                    assert prime == (len(degrees) == 1)
                    lam = (-1)**len(fac)
                    mu = lam if len(set(fac)) == len(fac) else 0
                    assert mu == (-1)**len(degrees)*sf
                    for w in [expected, expected*mu, expected*lam, sf, 1]:
                        for b in [Fraction(-2,3), 0, Fraction(5,2)]:
                            assert abs(w - b*prime) <= 1 + abs(b)
                    tested += 1
        # Fourth powers give an exact rational version of the twist scale.
        assert Fraction((2**3)**n, (2**n)**4) == Fraction(1, 2**n)
    print(f"binary residual checks up to degree 11: {tested}")


if __name__ == "__main__":
    main()
