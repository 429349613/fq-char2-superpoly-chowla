"""Exact finite-layer checks for Part 48 over F2 and F4 (standard library only)."""

from functools import lru_cache
from itertools import product
from typing import NamedTuple


class Eisenstein(NamedTuple):
    """a + b*w, where w is a primitive cubic root of unity."""

    a: int
    b: int

    def __add__(self, z):
        return Eisenstein(self.a + z.a, self.b + z.b)

    def __sub__(self, z):
        return Eisenstein(self.a - z.a, self.b - z.b)

    def __mul__(self, z):
        cross = self.b * z.b
        return Eisenstein(self.a * z.a - cross, self.a * z.b + self.b * z.a - cross)

    def scale(self, k):
        return Eisenstein(self.a * k, self.b * k)


ZERO, ONE, OMEGA = Eisenstein(0, 0), Eisenstein(1, 0), Eisenstein(0, 1)
CUBIC = (ONE, OMEGA, OMEGA * OMEGA)


class PolynomialRing:
    """F2 or F2[a]/(a²+a+1) with coefficients packed in increasing degree."""

    def __init__(self, q):
        self.q = q
        self.bits = {2: 1, 4: 2}[q]

    def degree(self, f):
        return (f.bit_length() - 1) // self.bits

    def monics(self, n):
        return range(self.q ** n, 2 * self.q ** n)

    def field_mul(self, a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= {2: 3, 4: 7}[self.q]
        return out

    def scale(self, f, a):
        result = 0
        for j in range(self.degree(f) + 1):
            coeff = (f >> (j * self.bits)) % self.q
            result |= self.field_mul(coeff, a) << (j * self.bits)
        return result

    def multiply(self, f, g):
        result = 0
        for j in range(self.degree(g) + 1):
            result ^= self.scale(f, (g >> (j * self.bits)) % self.q) << (j * self.bits)
        return result

    @lru_cache(maxsize=65536)
    def divide(self, f, monic):
        d = self.degree(monic)
        assert monic and monic >> (self.bits * d) == 1
        quotient = 0
        while f and self.degree(f) >= d:
            e = self.degree(f)
            shift = self.bits * (e - d)
            lead = f >> (self.bits * e)
            quotient |= lead << shift
            f ^= self.scale(monic, lead) << shift
        return quotient, f

    def weights(self, max_degree):
        """Trial division gives actual mu and lambda on every monic polynomial."""
        primes = []
        mu, lam = {1: 1}, {1: 1}
        for n in range(1, max_degree + 1):
            for f in self.monics(n):
                for p in primes:
                    if 2 * self.degree(p) > n:
                        break
                    g, rem = self.divide(f, p)
                    if not rem:
                        lam[f] = -lam[g]
                        mu[f] = -mu[g] if self.divide(g, p)[1] else 0
                        break
                if f not in mu:
                    mu[f] = lam[f] = -1
                    primes.append(f)
        return mu, lam

    def cubic_chars(self, p):
        """The chosen residue fields have four elements in both examples."""
        residues = range(self.q ** self.degree(p))
        assert len(residues) == 4
        generator = 2
        square = self.divide(self.multiply(generator, generator), p)[1]
        assert {1, generator, square} == {1, 2, 3}
        assert self.divide(self.multiply(generator, square), p)[1] == 1
        chars = [{0: ZERO, 1: ONE, generator: CUBIC[k], square: CUBIC[2 * k % 3]}
                 for k in range(3)]
        for k, row in enumerate(chars):
            squared = {a: z * z for a, z in row.items()}
            assert squared == chars[2 * k % 3]
            for a, b in product(residues, repeat=2):
                assert row[self.divide(self.multiply(a, b), p)[1]] == row[a] * row[b]
        assert {2 * k % 3 for k in [1, 2]} == {1, 2}
        return [lambda f, row=row: row[self.divide(f, p)[1]] for row in chars]

    def wild(self, f):
        """A quadratic character on units modulo T², extended by zero."""
        c = f % self.q
        if c == 0:
            return ZERO
        inv = next(x for x in range(1, self.q) if self.field_mul(c, x) == 1)
        value = self.field_mul((f // self.q) % self.q, inv)
        return ONE.scale((-1) ** (value & 1))


def conv(a, b):
    return [sum((a[k] * b[n-k] for k in range(n+1)), ZERO) for n in range(len(a))]


def partial(a, u):
    return [z if j <= u else ZERO for j, z in enumerate(a)]


def check_character(ring, mu, lam, character, degree, max_degree, nonprincipal):
    nmax = max_degree
    L, M, A, squared = [], [], [], []
    for n in range(nmax+1):
        sums = [ZERO] * 4
        for f in ring.monics(n):
            z = character(f)
            for i, term in enumerate([z, z.scale(mu[f]), z.scale(lam[f]), z*z]):
                sums[i] += term
        for series, term in zip([L, M, A, squared], sums):
            series.append(term)
    S = [ZERO if i % 2 else squared[i//2] for i in range(nmax+1)]
    one = [ONE] + [ZERO] * nmax
    assert conv(M, L) == one and conv(A, L) == S
    if nonprincipal:
        assert all(z == ZERO for z in L[degree:])
    tests = nonzero_short = 0
    for u, v in product(range(3), repeat=2):
        mcut = partial(M, u)
        tail = [a-b for a, b in zip(M, mcut)]
        for coeff, target in [(M, one), (A, S)]:
            vcut = partial(coeff, v)
            second = [a-b for a, b in zip(target, conv(L, vcut))]
            assert second[:v+1] == [ZERO] * (v+1)
            long = conv(tail, second)
            short = conv(mcut, target)
            type_i = conv(conv(mcut, vcut), L)
            for n in range(nmax+1):
                assert coeff[n] == vcut[n] + short[n] - type_i[n] + long[n]
                if nonprincipal and degree + u + v <= n:
                    assert type_i[n] == ZERO
                    if n > max(u, v):
                        if target is S:
                            direct_short = sum((M[j] * squared[(n-j)//2]
                                                for j in range(u+1) if (n-j) % 2 == 0), ZERO)
                            assert direct_short == short[n]
                            nonzero_short += direct_short != ZERO
                        assert coeff[n] == long[n] + short[n]
                tests += 1
    return tests, nonzero_short


def check_p4(ring, mu, lam, max_degree):
    t = ring.q
    tests = mask_matters = 0
    for other in (t, t ^ 1):
        modulus = ring.multiply(t, other)
        for n in range(3, max_degree+1):
            # gcd(T*other,T) = T, including when other=T.
            original = [f for f in ring.monics(n) if not ring.divide(f ^ t, modulus)[1]]
            reduced = [g for g in ring.monics(n-1) if not ring.divide(g ^ 1, other)[1]]
            assert original == sorted(ring.multiply(t, g) for g in reduced)
            masked = mu[t] * sum(mu[g] for g in reduced if g % ring.q)
            assert sum(mu[f] for f in original) == masked
            assert sum(lam[f] for f in original) == lam[t] * sum(lam[g] for g in reduced)
            mask_matters += masked != mu[t] * sum(mu[g] for g in reduced)
            if ring.degree(modulus) + ring.degree(t) <= n // 2:
                assert ring.degree(modulus) + 2 * ((n-1)//4) <= n-1
            tests += 1
    assert mask_matters > 0
    return tests


def check(q, nmax):
    ring = PolynomialRing(q)
    mu, lam = ring.weights(nmax)
    p = 7 if q == 2 else q ^ 1  # T²+T+1 over F2, T+1 over F4.
    chars = ring.cubic_chars(p)
    t2 = q*q
    for a, b in product(range(t2), repeat=2):
        assert ring.wild(ring.multiply(a, b)) == ring.wild(a) * ring.wild(b)
    cases = [(chi, ring.degree(p), k != 0) for k, chi in enumerate(chars)]
    cases.append((ring.wild, 2, True))
    cases.extend((lambda f, chi=chi: chi(f) * ring.wild(f), ring.degree(p)+2, True)
                 for chi in chars)
    total = nonzero = 0
    for chi, degree, nonprincipal in cases:
        checks, short = check_character(ring, mu, lam, chi, degree, nmax, nonprincipal)
        total += checks
        nonzero += short
    assert nonzero > 0
    p4 = check_p4(ring, mu, lam, nmax)
    print(f"F{q}, n <= {nmax}: {total} exact Vaughan coefficients, "
          f"{nonzero} nonzero retained square terms, {p4} nonunit progression cases")


if __name__ == "__main__":
    check(2, 9)
    check(4, 6)
