"""Exact tests of fractional least-prime removal on F2[T] and F4[T]."""
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_marked_prime_moments import Ring


def check(width, max_degree):
    ring = Ring(width)
    small_primes = [p for d in range(1, max_degree // 2 + 1) for p in ring.irreducibles(d)]
    counts = Counter()

    @cache
    def divide(f, p):
        quotient = 0
        while f and ring.deg(f) >= ring.deg(p):
            delta = width * (ring.deg(f) - ring.deg(p))
            lead = f >> (width * ring.deg(f))
            quotient ^= lead << delta
            f ^= ring.mul(lead, p) << delta
        assert f == 0
        return quotient

    @cache
    def factors(f):
        if f == 1:
            return ()
        for p in small_primes:
            if 2 * ring.deg(p) > ring.deg(f):
                break
            if ring.rem(f, p) == 0:
                return (p,) + factors(divide(f, p))
        return (f,)

    @cache
    def rough(f, d):
        return all(ring.deg(p) >= d for p in factors(f))

    @cache
    def weight(a, d):
        occurrences = sum(ring.deg(p) == d for p in factors(a))
        return Fraction(int(rough(a, d)), 1 + occurrences)

    @cache
    def band(a, z, y):
        return tuple(p for p in set(factors(a)) if z <= ring.deg(p) <= y)

    @cache
    def step(f, d):
        primes = band(f, d, d)
        mass = sum(weight(divide(f, p), d) for p in primes)
        occurrences = sum(ring.deg(p) == d for p in factors(f))
        expected = Fraction(len(primes), occurrences) if rough(f, d) and occurrences else 0
        assert mass == expected
        residual = int(rough(f, d)) - int(rough(f, d + 1)) - mass
        square = any(ring.rem(f, ring.mul(p, p)) == 0 for p in primes)
        assert 0 <= residual <= int(square)
        counts["step checks"] += 1
        if rough(f, d) and len(primes) > 1 and len(primes) == occurrences:
            counts["distinct least ties"] += 1
        if residual > 0:
            counts["positive repeated-least losses"] += 1
        return mass, residual

    def test_function(f):
        fs = factors(f ^ 1)
        return 0 if len(fs) != len(set(fs)) else (-1) ** len(fs)

    for n in range(4, max_degree + 1):
        for z0, z, y in ((1, 2, n // 2), (1, 3, n // 2), (2, 3, n // 2)):
            if z + y > n or z > y:
                continue
            exact, base, loss, marked_loss = 0, 0, 0, 0
            abs_loss, abs_marked = 0, 0
            for f in ring.monics(n):
                phi = test_function(f)
                markers = band(f, z, y)
                exact += phi * (int(rough(f, z)) - sum(rough(divide(f, p), z) for p in markers))
                base += phi * (int(rough(f, z0)) - sum(rough(divide(f, p), z0) for p in markers))
                for d in range(z0, z):
                    error = step(f, d)[1]
                    loss += phi * error
                    abs_loss += error
                    for p in markers:
                        if ring.rem(f, ring.mul(p, p)) == 0:
                            counts["repeated large markers"] += 1
                        error = step(divide(f, p), d)[1]
                        marked_loss += phi * error
                        abs_marked += error
                        counts["marked step checks"] += 1
            unmarked_type_ii, marked_type_ii = 0, 0
            for d in range(z0, z):
                for p in ring.irreducibles(d):
                    for a in ring.monics(n - d):
                        phi = test_function(ring.mul(a, p))
                        unmarked_type_ii += phi * weight(a, d)
                        marked_type_ii += phi * sum(weight(divide(a, big), d) for big in band(a, z, y))
            assert exact == base - unmarked_type_ii + marked_type_ii - loss + marked_loss
            tail = Fraction(ring.q ** n, ring.q ** z0) / (1 - Fraction(1, ring.q))
            assert abs_loss <= tail and abs_marked <= Fraction(y - z + 1, z) * tail
            counts["signed sieve layer checks"] += 1
    assert all(counts[name] for name in ("distinct least ties", "positive repeated-least losses", "repeated large markers"))
    print(f"F{ring.q}: " + ", ".join(f"{name}={amount}" for name, amount in sorted(counts.items())))


if __name__ == "__main__":
    check(1, 10)
    check(2, 6)
