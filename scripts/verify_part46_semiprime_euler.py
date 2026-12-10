"""Exact finite checks for inversion of prime multipliers in the square sieve."""

from fractions import Fraction
from functools import cache, reduce


def mul(a, b):
    answer = 0
    while b:
        if b & 1:
            answer ^= a
        a <<= 1
        b >>= 1
    return answer


@cache
def mod(a, m):
    while a and a.bit_length() >= m.bit_length():
        a ^= m << (a.bit_length() - m.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, mod(a, b)
    return a


@cache
def primes(d):
    return [f for f in range(1 << d, 2 << d) if all(
        mod(f, p) for j in range(1, d // 2 + 1) for p in primes(j)
    )]


def passes(x, squares):
    return all(mod(x, p2) for p2 in squares)


def run(markers, h):
    squares = [mul(p, p) for p in markers]
    modulus = reduce(mul, squares, 1)
    assert gcd(h, modulus) == 1
    units = [x for x in range(1 << (modulus.bit_length() - 1)) if gcd(x, modulus) == 1]
    count = sum(passes(x ^ h, squares) for x in units)
    target = Fraction(1)
    for p in markers:
        norm = 1 << (p.bit_length() - 1)
        target *= 1 - Fraction(1, norm * (norm - 1))
    assert Fraction(count, len(units)) == target

    tested = 0
    for a, b in ((4, 5), (5, 7), (7, 5), (6, 6)):
        for r in primes(b):
            inverse = next(x for x in units if mod(mul(r, x), modulus) == 1)
            reduced_shift = mod(mul(h, inverse), modulus)
            for p in primes(a):
                assert passes(mul(r, p) ^ h, squares) == passes(p ^ reduced_shift, squares)
                tested += 1
    return tested


if __name__ == "__main__":
    # T, T+1, T²+T+1 are pairwise coprime primes.
    pairs = run([2, 3, 7], 1) + run([2, 7], 3) + run([3, 7], 2)
    print(f"Three finite Euler products and {pairs} ordered prime-pair reductions passed")
