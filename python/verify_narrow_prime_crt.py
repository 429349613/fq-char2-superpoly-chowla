"""Check exact one- and two-axis moments with unequal marker degrees over F2."""
from fractions import Fraction
from itertools import product
from verify_part42_large_sieve import axis, mul, primes, qr


def column_rank(columns):
    pivots = {}
    for value in columns:
        while value:
            index = value.bit_length() - 1
            if index not in pivots:
                pivots[index] = value
                break
            value ^= pivots[index]
    return len(pivots)


def check(A, B, h):
    # Each local mark reads the residue of b D_pi(a)+D_pi(b h).
    r = 1
    d = (A + r) // 2
    m = A - d
    degrees = ((m + 1) // 2, m // 3)
    slopes = ((1 << B) + 1, (1 << B) + 2)
    axes = primes(r)
    tuples = list(product(*(primes(t) for t in degrees)))
    density = Fraction(len(tuples), 1 << sum(degrees))
    residues = {}
    for pi, row in product(axes, range(2)):
        b = slopes[row]
        for p in primes(degrees[row]):
            shift = axis(pi, mul(b, h))
            constant = qr(mul(b, axis(pi, 1 << A)) ^ shift, p)[1]
            columns = [qr(mul(b, axis(pi, 1 << i)), p)[1] for i in range(A)]
            residues[pi, row, p] = columns, constant
            for i in (0, A // 2, A - 1):
                a = (1 << A) ^ (1 << i)
                assert qr(axis(pi, mul(b, mul(b, a) ^ h)), p)[1] == constant ^ columns[i]

    def probability(hits):
        columns = [0] * A
        rhs, bits = 0, 0
        for pi, markers in hits:
            for row, p in enumerate(markers):
                coeff, c = residues[pi, row, p]
                columns = [x ^ (y << bits) for x, y in zip(columns, coeff)]
                rhs ^= c << bits
                bits += degrees[row]
        rank = column_rank(columns)
        assert rank == bits
        assert column_rank(columns + [rhs]) == rank
        return Fraction(1, 1 << rank)

    for pi in axes:
        assert sum(probability([(pi, marks)]) for marks in tuples) == density
    # The same prime may occur on both axes. Each pair still contributes.
    mixed = sum(probability(list(zip(axes, (left, right))))
                for left, right in product(tuples, repeat=2))
    assert mixed == density * density
    print(f"A={A}, B={B}, marker degrees={degrees}, h degree={h.bit_length()-1}, "
          f"axis mean={density}, mixed mean={mixed}, tuple pairs={len(tuples)**2}")


if __name__ == "__main__":
    check(22, 2, 0b101)
    check(23, 2, (1 << 26) | 0b101)
