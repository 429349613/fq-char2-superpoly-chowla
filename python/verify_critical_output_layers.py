"""Exact checks of recentering when the shift and product have the same degree."""

from functools import cache
from itertools import combinations

from verify_marked_prime_moments import Ring

from verify_walsh_square_divisors import lam, mult, mu


def monics(degree):
    return range(1 << degree, 2 << degree)


def verify(a_degree, b_degree):
    n = a_degree + b_degree
    counts = {}
    for shift in monics(n):
        for b, c in combinations(monics(b_degree), 2):
            for base in monics(a_degree):
                y = mult(b, base) ^ shift
                z = mult(c, base) ^ shift
                if y.bit_length() != z.bit_length() or not y:
                    continue
                drop = n + 1 - y.bit_length()
                if drop >= a_degree:
                    continue
                m = a_degree - drop
                u = y ^ (b << m)
                v = z ^ (c << m)
                assert u.bit_length() <= m + b_degree
                assert v.bit_length() <= m + b_degree
                assert mult(c, u) ^ mult(b, v) == mult(b ^ c, shift) != 0

                # Once per occupied coset, compare the two signed sums directly.
                if base % (1 << m):
                    continue
                a_fibre = [base ^ t for t in range(1 << m)]
                for weight in (mu, lam):
                    before = sum(weight(mult(b, a) ^ shift) * weight(mult(c, a) ^ shift)
                                 for a in a_fibre)
                    after = sum(weight(mult(b, g) ^ u) * weight(mult(c, g) ^ v)
                                for g in monics(m))
                    assert before == after
                counts[drop] = counts.get(drop, 0) + 1
    return counts


def verify_upper_slice(width):
    ring = Ring(width)
    q = ring.q
    n = 3
    slopes = (1, q + 1)
    shifts = (q**(n + 1) ^ q ^ 1, q**(n + 3) ^ q**2 ^ 1)

    def trace(value):
        total = 0
        for _ in range(width):
            total ^= value
            value = ring.scalar(value, value)
        assert total in (0, 1)
        return total

    small_primes = [p for d in range(1, (n + 3)//2 + 1) for p in ring.irreducibles(d)]

    @cache
    def mobius(f):
        if f in (0, 1):
            return f
        for p in small_primes:
            if 2*ring.deg(p) > ring.deg(f):
                break
            quotient, remainder = 0, f
            while remainder and ring.deg(remainder) >= ring.deg(p):
                top = ring.deg(remainder)
                factor = (remainder >> (width*top)) << (width*(top - ring.deg(p)))
                remainder ^= ring.mul(factor, p)
                quotient ^= factor
            if not remainder:
                return -mobius(quotient) if ring.rem(quotient, p) else 0
        return -1

    def product_at(x, offsets):
        rows = [ring.mul(ring.mul(c, c), x) ^ off
                for c, off in zip(slopes, offsets)]
        return mobius(rows[0]) * mobius(rows[1])

    lower = tuple(z ^ ring.mul(ring.mul(c, c), q**(n + 1))
                  for c, z in zip(slopes, shifts))
    assert all(ring.deg(v) < n + 1 + 2*ring.deg(c) for c, v in zip(slopes, lower))
    direct = sum(product_at(x, shifts) for x in ring.monics(n))
    spectra = []
    for t in range(q):
        value = 0
        for y in ring.monics(n + 1):
            coefficient = (y // q**n) % q
            value += (-1)**trace(ring.scalar(t, coefficient)) * product_at(y, lower)
        spectra.append(value)
    assert q * direct == sum((-1)**trace(t) * v for t, v in enumerate(spectra))
    return direct, spectra


if __name__ == "__main__":
    strata = {(a, b): verify(a, b) for a, b in ((5, 2), (6, 2), (5, 3))}
    assert all(1 in counts for counts in strata.values())
    assert any(2 in counts for counts in strata.values())
    print("Verified occupied cosets by input degrees and leading degree drop:", strata)
    for width in (1, 2):
        print("Direct upper-row sum and complete lower-row spectrum:", 2**width, verify_upper_slice(width))
