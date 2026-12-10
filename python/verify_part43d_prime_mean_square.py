"""Exact binary XOR-convolution and same-shell correlations in small full height boxes."""
from fractions import Fraction


def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f


def multiply(f, g):
    out = 0
    while g:
        if g & 1:
            out ^= f
        f <<= 1
        g >>= 1
    return out


def tables(width):
    size = 1 << width
    mu = [1] * size
    mu[0] = 0
    primes = []
    for p in range(2, size):
        degree = p.bit_length() - 1
        if any(remainder(p, q) == 0 for q in primes if 2*(q.bit_length()-1) <= degree):
            continue
        primes.append(p)
        for u in range(1, 1 << (width-degree)):
            mu[multiply(p, u)] *= -1
        if 2*degree < width:
            square = multiply(p, p)
            for u in range(1, 1 << (width-2*degree)):
                mu[multiply(square, u)] = 0
    return mu, primes


def verify(n, mu, all_primes):
    width = n+2
    size = 1 << width
    primes = [p for p in all_primes if p.bit_length() == n+1]
    counts = [sum(mu[p^x] for p in primes) for x in range(size)]
    energy = Fraction(sum(t*t for t in counts), size*len(primes)**2)
    gram = sum(sum(mu[p^x]*mu[q^x] for x in range(size)) for p in primes for q in primes)
    assert energy == Fraction(gram, size*len(primes)**2)
    for d in {p^q for p in primes for q in primes}:
        for j in range(width):
            lo, hi = 1 << j, 2 << j
            selected = [x for x in range(size) if lo <= x < hi and lo <= x^d < hi]
            expected = list(range(lo, hi)) if d < lo else []
            assert selected == expected
            actual = sum(mu[x]*mu[x^d] for x in selected)
            predicted = sum(mu[x]*mu[x^d] for x in range(lo,hi)) if d < lo else 0
            assert actual == predicted
    for t in (Fraction(1,4), Fraction(1,2), Fraction(3,4)):
        exceptional = sum(abs(s) >= t*len(primes) for s in counts)
        assert Fraction(exceptional, size)*t*t <= energy
    return len(primes), energy


if __name__ == "__main__":
    mobius, primes = tables(10)
    for n in range(1,9):
        how_many, energy = verify(n, mobius, primes)
        print(f"n={n} I={how_many} full-box mean square={energy}")
