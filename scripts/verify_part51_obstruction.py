"""Finite-field checks for the two algebraic Frontier 10A obstructions."""
from collections import Counter, defaultdict
from itertools import product


class Poly:
    """Polynomials with tuples in ascending coefficient order over GF(2) or GF(4)."""

    def __init__(self, q):
        self.q = q
        self.width = q.bit_length() - 1

    def fm(self, a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= 0b111 if self.q == 4 else 0b11
        return z

    @staticmethod
    def trim(p):
        while p and not p[-1]:
            p.pop()
        return tuple(p)

    def add(self, a, b):
        return self.trim([(a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0)
                          for i in range(max(len(a), len(b)))])

    def mul(self, a, b):
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] ^= self.fm(x, y)
        return self.trim(out)

    def sq(self, a):
        return self.mul(a, a)

    def divrem_monic(self, a, b):
        assert b and b[-1] == 1
        rem = list(a)
        quot = [0] * max(0, len(a) - len(b) + 1)
        while len(rem) >= len(b):
            k, v = len(rem) - len(b), rem[-1]
            quot[k] = v
            for j, y in enumerate(b):
                rem[k + j] ^= self.fm(v, y)
            rem = list(self.trim(rem))
        return self.trim(quot), tuple(rem)

    def monic(self, degree):
        for coeffs in product(range(self.q), repeat=degree):
            yield coeffs + (1,)

    def irreducibles(self, d):
        known = []
        for degree in range(1, d + 1):
            known += [b for b in self.monic(degree)
                      if all(self.divrem_monic(b, p)[1] for p in known)]
        return known

    def core(self, a, primes):
        out = (1,)
        for p in primes:
            parity = False
            while len(a) >= len(p):
                quotient, rem = self.divrem_monic(a, p)
                if rem:
                    break
                parity = not parity
                a = quotient
            if parity:
                out = self.mul(out, p)
        assert len(a) == 1
        return out

    def odd(self, a):
        # In GF(4), inverse Frobenius equals Frobenius. In GF(2) both are identity.
        return self.trim([self.fm(x, x) for x in a[1::2]])

    def pack(self, a):
        return sum(c << (self.width * i) for i, c in enumerate(a))

    def fiber(self, a):
        return self.odd(self.add(self.mul(self.sq(a), a), (0, 1)))


def binary_rank(columns):
    pivots = {}
    for col in columns:
        while col:
            p = col.bit_length() - 1
            if p not in pivots:
                pivots[p] = col
                break
            col ^= pivots[p]
    return len(pivots)


def quadratic_test(q, b_degree, w_bound):
    r = Poly(q)
    bs = list(r.monic(b_degree))
    primes = r.irreducibles(b_degree)
    cores = {b: r.core(b, primes) for b in bs}
    basis = [(0,) * i + (1 << j,) for i in range(w_bound) for j in range(r.width)]
    fixed = ((1,), (0, 1), (1, 0, 1), (1, 1, 1))
    counts = Counter()
    for a in fixed:
        parts = {b: [r.pack(r.odd(r.mul(r.mul(a, b), w))) for w in basis] for b in bs}
        shift = 1 + max(x.bit_length() for xs in parts.values() for x in xs)
        for b, c in product(bs, repeat=2):
            nullity = len(basis) - binary_rank(x | (y << shift)
                                              for x, y in zip(parts[b], parts[c]))
            equal_core = cores[b] == cores[c]
            if equal_core:
                w = r.mul(a, cores[b])
                assert w and len(w) <= w_bound
                assert not r.odd(r.mul(r.mul(a, b), w))
                assert not r.odd(r.mul(r.mul(a, c), w))
                assert nullity > 0
            else:
                assert nullity == 0
            counts[equal_core] += 1
    print(f"GF({q}) quadratic: {counts[False]} distinct-core and "
          f"{counts[True]} equal-core pairs verified.")


def cubic_test(q, degree):
    r = Poly(q)
    rows = defaultdict(set)
    hist = Counter()
    for f in r.monic(degree):
        d, row = r.fiber(f), r.odd(f)
        assert d == r.add(r.mul(row, f), (1,))
        assert (d == (1,)) == (not row)
        if row:
            assert d not in rows[row]
            rows[row].add(d)
        hist[d] += 1
    for coeffs in product(range(q), repeat=3):
        f = r.trim(list(coeffs))
        for w in ((1,), (0, 1), (1, 1)):
            shifted = r.add(f, r.sq(w))
            assert r.odd(f) == r.odd(shifted)
            assert r.fiber(shifted) == r.add(r.fiber(f), r.mul(r.odd(f), r.sq(w)))
            if r.odd(f):
                assert r.fiber(f) != r.fiber(shifted)
    mixed = ()
    for f in ((), (1,), (0, 1), (1, 1)):
        mixed = r.add(mixed, r.fiber(f))
    assert mixed == (1,)
    print(f"GF({q}) cubic at degree {degree}: {len(hist)} fibers; "
          f"size histogram {dict(sorted(Counter(hist.values()).items()))}.")


if __name__ == "__main__":
    quadratic_test(2, 4, 10)
    quadratic_test(4, 2, 6)
    cubic_test(2, 10)
    cubic_test(4, 5)
