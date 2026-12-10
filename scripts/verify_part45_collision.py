"""Check the reduced witnesses directly in F2[T] and F4[T]."""

from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_marked_prime_moments import Ring


def check_witnesses(width, max_degree):
    ring = Ring(width)
    mul = cache(ring.mul)
    rem = cache(ring.rem)
    primes = {d: ring.irreducibles(d) for d in range(1, max_degree + 1)}
    all_primes = [p for layer in primes.values() for p in layer]
    cores = {}
    for d in range(max_degree + 1):
        for core in ring.monics(d):
            factors = [p for p in all_primes if rem(core, p) == 0]
            if all(rem(core, mul(p, p)) != 0 for p in factors):
                cores[core] = factors

    pairs = off_diagonal = divisor_tests = 0
    for axis, shift in product(primes[1], range(1, ring.q**2)):
        numerators = {}
        for core, factors in cores.items():
            if any(rem(axis, p) == 0 or rem(shift, p) == 0 for p in factors):
                continue
            numerator = ring.odd(mul(axis, mul(core, shift)))
            assert all(rem(numerator, p) != 0 for p in factors)
            numerators[core] = numerator

        for first, second in combinations_with_replacement(numerators, 2):
            cross = mul(second, numerators[first]) ^ mul(first, numerators[second])
            assert (cross == 0) == (first == second)
            pairs += 1
            if first == second:
                continue
            off_diagonal += 1
            for root in (1, ring.q, ring.q ^ 1):
                cleared = mul(root, cross)
                for degree, markers in primes.items():
                    if ring.deg(cleared) < 2 * degree:
                        assert sum(rem(cleared, p) == 0 for p in markers) <= 1
                        divisor_tests += 1

    assert off_diagonal and divisor_tests
    print(f"F{ring.q}: {pairs} pairs, {off_diagonal} off-diagonal, "
          f"{divisor_tests} divisor uniqueness checks")


if __name__ == "__main__":
    check_witnesses(1, 4)
    check_witnesses(2, 2)
