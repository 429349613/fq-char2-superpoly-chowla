#!/usr/bin/env python3
"""Evaluate actual finite Rosser--Iwaniec masses by degree grouping.

Only ordinary local arithmetic, not an asymptotic certificate or twin proof.
The cohort binomial factor counts distinct polynomial labels even when their
degrees agree. Default binary h = X(X+1) removes precisely the two linear primes.
"""
from __future__ import annotations

import argparse
import math
from functools import lru_cache
from fractions import Fraction
from itertools import combinations


def irreducibles(q: int, z: int) -> list[int]:
    out = [0] * z
    for d in range(1, z):
        out[d] = (q**d - sum(e * out[e] for e in range(1, d) if d % e == 0)) // d
    return out


def ri(q: int, z: int, D: int, upper: bool, excluded_linear: int) -> tuple[float, float, float]:
    counts = irreducibles(q, z)
    counts[1] -= excluded_linear
    if min(counts) < 0 or (q == 2 and counts[1] != 0):
        raise ValueError("remove exactly two linear places over F_2")
    factors = [None]
    logV = 0.0
    for d in range(1, z):
        g = 1.0 / (q**d - 1)
        N = counts[d]
        if N > 0:
            logV += N * math.log1p(-g)
        a = [1.0]
        for j in range(1, min(N, (D - 1)//d) + 1):
            # Floating conversion of enormous q^d depends on the cutoff.
            a.append(-a[-1] * ((N + 1 - j) * g / j))
        factors.append(a)

    @lru_cache(maxsize=None)
    def W(d: int, acc: int, test: bool) -> float:
        if d == 0:
            return 1.0
        a = factors[d]
        assert a is not None
        allowed = [W(d-1, acc, test)]
        for j in range(1, min(len(a) - 1, (D - 1 - acc)//d) + 1):
            # Of the selected j labels of degree d, the most demanding
            # mandatory check is last. Checked 0-based parity is 0/1.
            k = j - 1
            if k % 2 != (0 if test else 1):
                k -= 1
            if k >= 0 and acc + (k + 3)*d >= D:
                break
            allowed.append(a[j] * W(d-1, acc+j*d, test ^ bool(j % 2)))
        return math.fsum(allowed)

    mass = W(z-1, 0, upper)
    V = math.exp(logV)
    return mass, V, mass/(V*math.exp(0.5772156649015328606))


def verify_small() -> None:
    """Independently enumerate each subset of eleven distinct binary places."""
    q, z = 2, 5
    counts = irreducibles(q, z)
    counts[1] -= 2
    degrees = [d for d in reversed(range(1, z)) for _ in range(counts[d])]
    for D in range(z, 3*z+2):
        for upper in (True, False):
            total = Fraction()
            for j in range(len(degrees) + 1):
                for picked in combinations(degrees, j):
                    t = 0
                    term = Fraction((-1)**j)
                    for i, d in enumerate(picked):
                        if (i % 2 == 0) == upper and t + 3*d >= D:
                            break
                        t += d
                        term /= q**d - 1
                    else:
                        total += term
            grouped, _, _ = ri(q, z, D, upper, 2)
            assert math.isclose(grouped, total, rel_tol=1e-12, abs_tol=1e-12), (D, upper)
    print("finite basis check: exact subset enumeration agrees in 24 profiles")

def main() -> None:
    verify_small()
    p = argparse.ArgumentParser()
    p.add_argument("--q", type=int, default=2)
    p.add_argument("--excluded-linear", type=int, default=2)
    p.add_argument("--z", type=int, nargs="+", default=[25, 50, 90])
    opt = p.parse_args()
    for z in opt.z:
        print(f"z={z} q={opt.q}")
        for ratio, upper in ((1.5, True), (2., True), (3., True),
                             (4.3, True), (5207/980, False)):
            D = int(ratio*z)
            _, _, val = ri(opt.q, z, D, upper, opt.excluded_linear)
            print(f"{'upper' if upper else 'lower'} s={D/z:.7f} normalized={val:.9f}")


if __name__ == "__main__":
    main()
