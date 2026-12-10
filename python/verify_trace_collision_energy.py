"""Check trace-character collision energies and the exceptional square term over F4 and F8."""

from functools import cache
from itertools import product

from verify_marked_prime_moments import Ring


class TraceRing(Ring):
    @cache
    def scalar(self, x, y):
        modulus = {2: 0b111, 3: 0b1011}[self.w]
        answer = 0
        while y:
            if y & 1:
                answer ^= x
            x <<= 1
            if x >= self.q:
                x ^= modulus
            y >>= 1
        return answer

    @cache
    def divide(self, x, p):
        qpoly = 0
        while x and self.deg(x) >= self.deg(p):
            e = self.deg(x)
            term = (x >> (self.w*e)) << (self.w*(e-self.deg(p)))
            qpoly ^= term
            x ^= self.mul(term, p)
        return qpoly, x

    @cache
    def sign(self, p, u, x):
        quot, _ = self.divide(self.mul(u, x) << self.w, p)
        a = quot & self.mask
        t = 0
        for _ in range(self.w):
            t ^= a
            a = self.scalar(a, a)
        assert t <= 1
        return 1-2*t


def check(width):
    field = TraceRing(width)
    q = field.q
    t, big, h = 2, q**2, q**2 ^ q ^ 1
    axes = (q, q ^ 1)
    primes = field.irreducibles(t)
    slopes = list(field.monics(1))
    weights = [(-1, 0, 1)[i % 3] for i, _ in enumerate(slopes)]
    assert primes

    @cache
    def offset(pi, p, b):
        u = field.odd(field.mul(pi, field.mul(b, h)))
        v = next(x for x in range(big) if field.rem(field.mul(b, x) ^ u, p) == 0)
        return v

    @cache
    def fourier_row(pi, p, b):
        return tuple(field.sign(p, u, offset(pi, p, b)) for u in range(big))

    # Reconstruct each Gram entry both from the complete trace sum and
    # by checking divisibility of the cleared collision polynomial.
    hits = {}
    for pi in axes:
        for b, c in product(slopes, repeat=2):
            total = 0
            det = field.mul(b, field.mul(c, field.mul(b ^ c, h)))
            delta = field.odd(field.mul(pi, det))
            for p in primes:
                actual = sum(x*y for x, y in zip(fourier_row(pi,p,b), fourier_row(pi,p,c)))
                hit = not field.rem(delta, p)
                assert actual == big*hit
                total += hit
            hits[pi,b,c] = total
            if delta:
                assert total <= field.deg(delta)//t
            else:
                value = field.mul(pi, det)
                assert not field.odd(value)
    degree_max = 0
    offdiag = 0
    for b, c in product(slopes, repeat=2):
        if b == c:
            continue
        det = field.mul(b, field.mul(c, field.mul(b ^ c, h)))
        deltas = tuple(field.odd(field.mul(pi,det)) for pi in axes)
        assert any(deltas)
        budget = max(field.deg(d) for d in deltas)//t
        assert hits[axes[0],b,c]*hits[axes[1],b,c] <= len(primes)*budget
        degree_max = max(degree_max, budget)
        offdiag += 1
    total_energy = sum(weights[i]*weights[j]*hits[axes[0],b,c]*hits[axes[1],b,c]
                       for i, b in enumerate(slopes) for j, c in enumerate(slopes))
    assert 0 <= total_energy <= q*len(primes)**2+q*q*len(primes)*degree_max

    # Evaluate two complete frequency boxes directly as independent checks.
    for p, p1 in ((primes[0],primes[0]), (primes[0],primes[-1])):
        box = sum(sum(weights[i]*fourier_row(axes[0],p,b)[u]*fourier_row(axes[1],p1,b)[v]
                      for i, b in enumerate(slopes))**2 for u, v in product(range(big), repeat=2))
        collisions = sum(weights[i]*weights[j]
                         for i, b in enumerate(slopes) for j, c in enumerate(slopes)
                         if offset(axes[0],p,b)==offset(axes[0],p,c)
                         and offset(axes[1],p1,b)==offset(axes[1],p1,c))
        assert box == big**2*collisions
    return len(primes), offdiag, total_energy


if __name__ == "__main__":
    for width in (2, 3):
        print("q, primes, distinct ordered slopes, joint energy:", 2**width, *check(width))
