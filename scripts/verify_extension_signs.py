"""Check exact sign identities on complete prime layers over F_2 and F_4."""

from fractions import Fraction
from math import comb, prod


def multiply(a, b, width):
    """Encode polynomials in blocks of 'width' bits, constant term first."""
    mask = (1 << width) - 1
    result = 0
    while b:
        coeff = b & mask
        for shift in range(0, a.bit_length(), width):
            x = (a >> shift) & mask
            y = coeff
            product = 0
            while y:
                if y & 1:
                    product ^= x
                y >>= 1
                x <<= 1
                if x > mask:
                    x ^= 0b111  # F_4 = F_2[w]/(w^2+w+1)
            result ^= product << shift
        b >>= width
        a <<= width
    return result


def layers(width, bound):
    """Use unique factorization to generate all signs by increasing degree."""
    q = 1 << width
    data = {1: ()}
    for n in range(1, bound + 1):
        for i in range(1, n // 2 + 1):
            for a in range(q**i, 2*q**i):
                if len(data[a]) != 1:
                    continue
                for b in range(q**(n-i), 2*q**(n-i)):
                    product = multiply(a, b, width)
                    factors = tuple(sorted((a,) + data[b]))
                    assert data.setdefault(product, factors) == factors
        primes = []
        monics = range(q**n, 2*q**n)
        for f in monics:
            if f not in data:
                data[f] = (f,)
                primes.append(f)
        assert primes
        lam = {f: (-1)**len(data[f]) for f in monics}
        mu = {f: lam[f] if len(set(data[f])) == len(data[f]) else 0 for f in monics}
        for h in range(1, q**n):
            m = [mu[p ^ h] for p in primes]
            l = [lam[p ^ h] for p in primes]
            sf = sum(v != 0 for v in m)
            signed = Fraction(sum(m), len(primes))
            density = Fraction(sf, len(primes))
            for s in (-1, 1):
                assert 2*Fraction(m.count(s), len(primes)) == density + s*signed
                if sf:
                    bias = Fraction(m.count(s), sf) - Fraction(1, 2)
                    assert 2*bias*density == s*signed
                assert 2*Fraction(l.count(s), len(primes)) == 1 + s*Fraction(sum(l), len(l))
            if h <= q and n >= 3:
                for z in range(1, min(5, n)):
                    eligible = {
                        r for r in data if data[r] == (r,) and r < 2*q**z
                        and (r.bit_length() - 1) >= 2 and r not in data.get(h, ())
                    }
                    eligible = {r for r in eligible if h != r}
                    verify_rough(q, n, primes, data, h, eligible, z)
            yield sf > 0


def verify_rough(q, n, primes, data, h, eligible, z):
    """Exact finite bracket and density comparison for h=1,...,q."""
    width = q.bit_length() - 1
    bins = {}
    for r in eligible:
        degree = (r.bit_length() - 1) // width
        idx = (z // degree).bit_length() - 1
        bins.setdefault(idx, set()).add(r)
    density = prod((1 - Fraction(1, (1 << (r.bit_length()-1)) - 1)
                    for r in eligible), start=Fraction(1))
    model = Fraction(1)
    for idx, members in bins.items():
        coeffs = [Fraction(1)] + [Fraction(0)] * (2 * idx + 2)
        for r in members:
            prob = Fraction(1, (1 << (r.bit_length()-1)) - 1)
            for j in reversed(range(1, len(coeffs))):
                coeffs[j] -= prob * coeffs[j-1]
        model *= sum(coeffs)
    assert model >= density > 0
    rough = upper = gap = 0
    for p in primes:
        factors = set(data[p ^ h])
        rough += not factors & eligible
        sizes = {i: len(m & factors) for i, m in bins.items()}
        up = {i: sum((-1)**j * comb(size, j) for j in range(2*i+3))
              for i, size in sizes.items()}
        upper += prod(up.values())
        gap += sum(comb(size, 2*i+2)*prod(u for j, u in up.items() if j != i)
                   for i, size in sizes.items())
    assert 0 <= upper - rough <= gap
    expected = len(primes)*density
    assert abs(rough/expected - 1) <= (
        gap + abs(upper - len(primes)*model))/expected + (model/density - 1)


if __name__ == "__main__":
    for width, n in ((1, 9), (2, 5)):
        checks = list(layers(width, n))
        print(f"q={1<<width}, n=1..{n}, shifts checked={len(checks)}, "
              f"nonempty squarefree layers={sum(checks)}")
