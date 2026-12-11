"""Finite-field regression checks for the exact Frontier 10A reductions.

The checks are finite and do not certify any asymptotic estimate. Polynomial
coefficients use fixed-width binary blocks over F_2 and F_4.
"""

from itertools import product


class Ring:
    def __init__(self, width):
        self.width = width
        self.q = 1 << width
        self.mask = self.q - 1
        self.x = self.q

    def deg(self, n):
        return (n.bit_length() - 1) // self.width

    def mul_k(self, a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            if a & self.q:
                a ^= 3 if self.width == 1 else 7
            b >>= 1
        return r

    def pow_k(self, x, n):
        r = 1
        for _ in range(n):
            r = self.mul_k(r, x)
        return r

    def mul(self, p, q):
        r = 0
        for i in range(self.deg(p) + 1):
            a = (p >> (self.width * i)) & self.mask
            for j in range(self.deg(q) + 1):
                b = (q >> (self.width * j)) & self.mask
                r ^= self.mul_k(a, b) << (self.width * (i + j))
        return r

    def pow(self, p, n):
        r = 1
        while n:
            if n & 1:
                r = self.mul(r, p)
            n >>= 1
            if n:
                p = self.mul(p, p)
        return r

    def divmod(self, n, d):
        assert d
        r = n
        q = 0
        k = self.deg(d)
        v = self.pow_k(d >> (self.width * k), self.q - 2)
        while r and self.deg(r) >= k:
            j = self.deg(r) - k
            c = self.mul_k(r >> (self.width * (j + k)), v)
            a = c << (self.width * j)
            q ^= a
            r ^= self.mul(a, d)
        return q, r

    def rem(self, n, d):
        return self.divmod(n, d)[1]

    def quo(self, n, d):
        q, r = self.divmod(n, d)
        assert not r
        return q

    def gcd(self, a, b):
        while b:
            a, b = b, self.rem(a, b)
        if a:
            u = a >> (self.width * self.deg(a))
            a = self.mul(self.pow_k(u, self.q - 2), a)
        return a

    def split(self, f):
        out = [0, 0]
        for i in range(self.deg(f) + 1):
            c = (f >> (self.width * i)) & self.mask
            out[i & 1] ^= self.pow_k(c, self.q // 2) << (self.width * (i // 2))
        return tuple(out)

    def deriv(self, f):
        return self.pow(self.split(f)[1], 2)

    def monic(self, n):
        s = self.q ** n
        return range(s, 2 * s)

    def is_irred(self, f):
        return self.deg(f) > 0 and all(
            self.rem(f, p)
            for d in range(1, self.deg(f) // 2 + 1)
            for p in self.monic(d)
        )

    def factor(self, f):
        assert f
        d = 1
        while d <= self.deg(f) // 2:
            for p in self.monic(d):
                if not self.is_irred(p):
                    continue
                e = 0
                while not self.rem(f, p):
                    f = self.quo(f, p)
                    e += 1
                if e:
                    yield p, e
            d += 1
        if self.deg(f) > 0:
            yield self.mul(f, self.pow_k(f >> (self.width * self.deg(f)), self.q - 2)), 1

    def mu_lam(self, f):
        if not f:
            return 0, 0
        factors = list(self.factor(f))
        return (
            0 if any(e > 1 for _, e in factors) else (-1) ** len(factors),
            (-1) ** sum(e for _, e in factors),
        )

    def lin(self, Q, A, B, cs, F):
        r = self.mul(A, F) ^ B
        for j, c in enumerate(cs):
            r ^= self.mul(Q, self.pow(self.mul(c, self.pow(F, 1 << j)), 2))
        return r


def check_boundary(R):
    x = R.x
    Q = R.mul(x, x ^ 1)
    Q2 = R.pow(Q, 2)
    # The aggregate test is weaker than the individual boundary-prime tests.
    aggregate_counterexample = R.mul(R.pow(x, 2), x ^ 1)
    assert R.gcd(Q, aggregate_counterexample) == Q
    assert R.rem(aggregate_counterexample, Q2)
    assert not R.rem(aggregate_counterexample, R.pow(x, 2))
    clauses = counts = 0
    for F0, B, cs in product(range(R.q ** 2), (1, x, aggregate_counterexample), ((1,), (1, x))):
        G0 = R.lin(Q, 1, B, cs, F0)
        g = R.gcd(Q, G0)
        R0 = R.quo(Q, g)
        for H in (0, 1, x, x ^ 1):
            F = F0 ^ R.mul(Q2, H)
            G = R.lin(Q, 1, B, cs, F)
            assert not R.rem(G ^ G0, Q2)
            assert R.gcd(Q, G) == g
            assert all(
                bool(R.rem(G, R.pow(p, 2))) == bool(R.rem(G0, R.pow(p, 2)))
                for p in (x, x ^ 1)
            )
            # Verify the cleared class identity, even on classes later discarded.
            B0 = R.mul(R0, R.quo(G0, g))
            A0 = R.mul(g, R.pow(R0, 3))
            c0 = tuple(R.mul(R.mul(R0, c), R.pow(Q2, 1 << j)) for j, c in enumerate(cs))
            W = R.lin(1, A0, B0, c0, H)
            assert R.mul(R.pow(g, 2), W) == R.mul(Q, G)
            if H in (0, 1) and len(cs) == 1:
                mu, lam = R.mu_lam(G)
                assert R.mu_lam(Q)[1] * R.mu_lam(R.mul(Q, G))[1] == lam
                V = R.quo(G, g)
                if R.gcd(g, V) == 1:
                    assert R.mu_lam(Q)[0] * R.mu_lam(W)[0] == mu
                    clauses += 1
                else:
                    assert mu == 0
            counts += 1
    return counts, clauses


def check_typei(R):
    x = R.x
    total = 0
    for S in (1, x, R.pow(x, 2)):
        Q = x ^ 1
        B = x
        for n in range(2, 5):
            D0 = {R.split(R.mul(Q, H))[1] for H in R.monic(n)}
            D = {R.split(R.mul(R.mul(R.pow(S, 2), Q), H) ^ B)[1] for H in R.monic(n)}
            assert D == {R.mul(S, f) ^ 1 for f in D0}
            assert len(D) == len(D0)
            assert all(R.rem(f, S) == R.rem(1, S) for f in D)
            if S != 1:
                assert all(R.gcd(S, f) == 1 for f in D)
            total += len(D)

    M = R.pow(x, 4)
    for H in R.monic(3):
        F = R.mul(M, H)
        cs = (1, x)
        scaled = tuple(R.mul(c, R.pow(M, 1 << j)) for j, c in enumerate(cs))
        assert R.lin(1, x ^ 1, 1, cs, F) == R.lin(1, R.mul(x ^ 1, M), 1, scaled, H)
        # No cancellation of the large coset modulus is justified by gcd(M,1).
        D = R.split(F ^ x)[1]
        assert R.rem(D, R.pow(x, 2)) == 1
    return total


def check_square_stripping(R):
    x = R.x
    hits = degenerate = 0
    good_counts = []
    for k in range(1, 5 if R.q == 4 else 7):
        modulus = R.pow(x, k)
        count_good = count_bad = 0
        for f in range(R.q ** k):
            # A unit derivative gives the same number of roots at every lift.
            count_good += not R.rem(R.lin(1, 1, 0, (1,), f), modulus)
            count_bad += not R.rem(R.lin(1, R.pow(x, 2), R.pow(x, 4), (1,), f), modulus)
        assert count_good == 2
        assert count_bad <= R.q ** 5
        good_counts.append((k, count_good, count_bad))
    for F in R.monic(4):
        G = R.lin(1, x, 1, (1,), F)
        E, D = R.split(G)
        S = R.gcd(E, D)
        assert G == R.pow(E, 2) ^ R.mul(x, R.pow(D, 2))
        assert R.gcd(G, R.deriv(G)) == R.pow(S, 2)
        W = R.quo(G, R.pow(S, 2))
        assert R.mu_lam(G)[1] == R.mu_lam(W)[0]
        for P in (x, x ^ 1, R.mul(x, x ^ 1)):
            assert (not R.rem(G, R.pow(P, 2))) == (
                not R.rem(E, P) and not R.rem(D, P)
            )
            hits += 1
    degenerate = sum(not R.split(R.lin(1, x, 1, (1,), F))[1] for F in R.monic(5))
    assert degenerate == R.q ** 2
    return hits, degenerate, good_counts


def main():
    for width in (1, 2):
        R = Ring(width)
        boundary, exact = check_boundary(R)
        coset = check_typei(R)
        strip, zeros, hensel = check_square_stripping(R)
        print(f"F_{R.q}: {boundary} residue checks, {exact} Mobius transfers, "
              f"{coset} coset images, {strip} square-divisor checks, {zeros} zero fibres")
        print(f"F_{R.q}: Hensel root counts (precision, good, bad) {hensel}")


if __name__ == "__main__":
    main()
