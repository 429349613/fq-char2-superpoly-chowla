"""Check finite local phases and the odd reciprocal correction over F2 and F4.

The reference sign is computed independently by the Berlekamp fixed-space
dimension. This is a finite regression, not a proof of the phase identity.
"""
from random import Random


class PolynomialRing:
    def __init__(self, dimension):
        self.dimension = dimension
        self.size = 1 << dimension
        self.field_modulus = {1: 0b11, 2: 0b111}[dimension]
        self.table = [[self._field_mul(a, b) for b in range(self.size)]
                      for a in range(self.size)]
        self.inv = [0] + [next(b for b in range(1, self.size)
                              if self.table[a][b] == 1)
                          for a in range(1, self.size)]
        self.x = self.size

    def _field_mul(self, a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & self.size:
                a ^= self.field_modulus
        return result

    def degree(self, f):
        return (f.bit_length() - 1) // self.dimension if f else -1

    def coeff(self, f, i):
        return (f >> (self.dimension * i)) & (self.size - 1)

    def monomial(self, i):
        return 1 << (self.dimension * i)

    def scale(self, f, c):
        result = 0
        for i in range(self.degree(f) + 1):
            result |= self.table[self.coeff(f, i)][c] << (i * self.dimension)
        return result

    def mul(self, f, g):
        result = 0
        for i in range(self.degree(g) + 1):
            c = self.coeff(g, i)
            if c:
                result ^= self.scale(f, c) << (i * self.dimension)
        return result

    def square(self, f):
        result = 0
        for i in range(self.degree(f) + 1):
            c = self.coeff(f, i)
            result |= self.table[c][c] << (2 * i * self.dimension)
        return result

    def power(self, f, n):
        result = 1
        while n:
            if n & 1:
                result = self.mul(result, f)
            f = self.square(f)
            n >>= 1
        return result

    def divmod(self, f, g):
        assert g
        quotient = 0
        dg = self.degree(g)
        leading_inverse = self.inv[self.coeff(g, dg)]
        while f and self.degree(f) >= dg:
            df = self.degree(f)
            c = self.table[self.coeff(f, df)][leading_inverse]
            shift = (df - dg) * self.dimension
            quotient ^= c << shift
            f ^= self.scale(g, c) << shift
        return quotient, f

    def mod(self, f, g):
        return self.divmod(f, g)[1]

    def gcd(self, f, g):
        while g:
            f, g = g, self.mod(f, g)
        return self.scale(f, self.inv[self.coeff(f, self.degree(f))]) if f else 0

    def inverse_mod(self, f, modulus):
        f, g = modulus, self.mod(f, modulus)
        a, b = 0, 1
        while g:
            q, r = self.divmod(f, g)
            f, g, a, b = g, r, b, a ^ self.mul(q, b)
        assert self.degree(f) == 0
        return self.mod(self.scale(a, self.inv[f]), modulus)

    def derivative(self, f):
        return sum(self.coeff(f, i) << ((i - 1) * self.dimension)
                   for i in range(1, self.degree(f) + 1, 2))

    def reverse(self, f, degree):
        return sum(self.coeff(f, i) << ((degree - i) * self.dimension)
                   for i in range(degree + 1))

    def trace(self, c):
        result = 0
        for _ in range(self.dimension):
            result ^= c
            c = self.table[c][c]
        assert result in (0, 1)
        return result

    def mobius(self, f):
        if not f or self.gcd(f, self.derivative(f)) != 1:
            return 0
        degree = self.degree(f)
        if degree == 0:
            return 1
        matrix_basis = {}
        frob_x = self.mod(self.monomial(self.size), f)
        power = 1
        for i in range(degree):
            row = power ^ self.monomial(i)
            while row:
                pivot = self.degree(row)
                c = self.coeff(row, pivot)
                if pivot not in matrix_basis:
                    matrix_basis[pivot] = self.scale(row, self.inv[c])
                    break
                row ^= self.scale(matrix_basis[pivot], c)
            power = self.mod(self.mul(power, frob_x), f)
        return (-1) ** (degree - len(matrix_basis))

    def finite_bit(self, p, e, q, a):
        if e == 0:
            return 0
        pe = self.power(p, e)
        modulus = self.square(pe)
        d = self.mul(pe, q)
        ad, dd = self.derivative(a), self.derivative(d)
        ainv = self.inverse_mod(a, modulus)
        y = self.mul(self.x, self.mul(ad, ainv))
        y ^= self.mul(self.square(self.x), self.mul(d, self.mul(dd, self.square(ainv))))
        y = self.mod(y, modulus)
        u = self.mul(self.inverse_mod(self.square(q), modulus),
                     self.square(ad) ^ self.mul(d, dd) ^ self.mul(self.x, self.square(dd)))
        if e & 1:
            u ^= self.mul(self.power(p, 2 * e - 1), self.derivative(p))
        residue = self.mod(self.mul(y ^ self.square(y), u), modulus)
        return self.trace(self.coeff(residue, self.degree(modulus) - 1))

    def odd_correction_bit(self, e, a, q):
        qi = self.inverse_mod(q, self.monomial(2 * e + 2))
        correction = self.mul(self.mul(a, self.derivative(a)), self.square(qi))
        return self.trace(self.coeff(correction, 2 * e))


def boolean_degree(values):
    coefficients = list(values)
    for i in range(len(coefficients).bit_length() - 1):
        for mask in range(len(coefficients)):
            if mask & (1 << i):
                coefficients[mask] ^= coefficients[mask ^ (1 << i)]
    return max((mask.bit_count() for mask, c in enumerate(coefficients) if c),
               default=0)


def check(dimension):
    ring = PolynomialRing(dimension)
    rng = Random(1050 + dimension)
    d_cases = [
        [],
        [(ring.x ^ 1, 1)],
        [(ring.x, 2), (ring.x ^ 1, 3)],
        [(ring.x ^ 1, 2)],
        [(ring.monomial(2) ^ ring.x ^ (1 if dimension == 1 else 2), 1)],
    ]
    comparisons = 0
    for factors in d_cases:
        d = 1
        for p, e in factors:
            assert ring.mobius(p) == -1
            d = ring.mul(d, ring.power(p, e))
        dd = ring.degree(d)
        dr = ring.reverse(d, dd)
        for m in (dd + 2, dd + 3, dd + 4):
            e_inf = m - 1 - dd
            signs = set()
            for _ in range(32):
                a = ring.monomial(m) | rng.randrange(ring.monomial(m))
                if ring.gcd(a, d) != 1:
                    continue
                actual = ring.mobius(ring.square(a) ^ ring.mul(ring.x, ring.square(d)))
                assert actual != 0
                bit = 0
                for p, e in factors:
                    q, rem = ring.divmod(d, ring.power(p, e))
                    assert rem == 0
                    bit ^= ring.finite_bit(p, e, q, a)
                a_rev = ring.reverse(a, m)
                bit ^= ring.finite_bit(ring.x, e_inf, dr, a_rev)
                if m & 1:
                    bit ^= ring.odd_correction_bit(e_inf, a_rev, dr)
                signs.add(actual * (-1) ** bit)
                comparisons += 1
            assert len(signs) == 1, (dimension, factors, m, signs)

    # Three independent variations show the carry is at most quadratic.
    # Its last relevant input is the coefficient of S^(2e+1).
    e = 3
    q = 1 ^ ring.x ^ ring.monomial(3)
    trace_one = 1 if dimension == 1 else 2
    directions = (ring.monomial(1), ring.scale(ring.monomial(2 * e), trace_one),
                  ring.scale(ring.monomial(2 * e + 1), trace_one))
    table = []
    for mask in range(8):
        a = 1
        for i, shift in enumerate(directions):
            if mask & (1 << i):
                a ^= shift
        bit = ring.odd_correction_bit(e, a, q)
        assert bit == ring.odd_correction_bit(e, a ^ ring.monomial(2 * e + 2), q)
        table.append(bit)
    assert boolean_degree(table) <= 2
    # At depth 2e the even surrogate is blind, but the true odd phase
    # changes: the coefficient at S^(2e+1) pairs with R(0)=1.
    assert table[0] != table[4]
    assert boolean_degree(table) == 2
    print(f"F{ring.size}: {comparisons} phase comparisons; odd carry degree "
          f"{boolean_degree(table)}, depth-{2 * e + 2} threshold verified")


if __name__ == "__main__":
    check(1)
    check(2)
