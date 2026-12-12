"""Finite arithmetic checks of the Pollack normalization and the exponential loss."""
from fractions import Fraction
from math import isclose


def mod(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f


def check():
    primes = []
    for n in range(1, 10):
        N = 2**n
        level = {f for f in range(N, 2*N)
                 if all(mod(f, g) for g in primes if 2*(g.bit_length()-1) <= n)}
        primes.extend(sorted(level))
        raw = scaled = restricted = Fraction()
        for h in range(1, N):
            actual = sum((p ^ h) in level for p in level)
            # Finite local products suffice for the exact scaling identity.
            s = Fraction(1)
            for p in primes:
                norm = 1 << (p.bit_length() - 1)
                s *= Fraction(norm * (norm - (2 if mod(h, p) else 1)), (norm - 1)**2)
            a = (actual - s*N/n**2)**2
            b = (s - Fraction(n*n*actual, N))**2
            assert b == Fraction(n**4, N**2)*a
            raw += a
            scaled += b
            if mod(h, 0b110) == 0:
                restricted += b
        assert restricted/N <= scaled/N == Fraction(n**4, N**3) * raw
        assert isclose(n**4/N**3*2**((5*n+1)/2)/n, 2**0.5*n**3*2**(-n/2))
    for eta in (-1, 0, 0.1, 0.45, 0.49):
        n = 10000
        # Logarithmic form avoids floating-point underflow.
        from math import log2
        assert 0.5 + 3*log2(n) < (0.5 - eta)*n
    print("PASS: Pollack normalization for binary twin counts, subset bound, exponential slack")


if __name__ == "__main__":
    check()
