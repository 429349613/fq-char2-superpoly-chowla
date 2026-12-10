"""Certified decimal interval for the squarefree density over F_2[T] at shift 1."""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext


def irred_counts(q, degree):
    counts = [0] * (degree + 1)
    for d in range(1, degree + 1):
        remainder = q**d - sum(j * counts[j] for j in range(1, d) if d % j == 0)
        counts[d], rem = divmod(remainder, d)
        assert rem == 0
    return counts


def integer_power(x, n):
    # Every factor is positive; directed multiplication brackets every power.
    product = Decimal(1)
    while n:
        if n & 1:
            product *= x
        x *= x
        n >>= 1
    return product


def finite_product(counts, rounding):
    with localcontext(Context(prec=60, rounding=rounding)):
        result = Decimal(1)
        for d, copies in enumerate(counts):
            if d:
                norm = 2**d
                denom = norm * (norm - 1)
                factor = Decimal(denom - 1) / Decimal(denom)
                result *= integer_power(factor, copies)
        return result


if __name__ == "__main__":
    cutoff = 72
    counts = irred_counts(2, cutoff)
    assert counts[1:6] == [2, 1, 2, 3, 6]
    high = finite_product(counts, ROUND_CEILING)
    with localcontext(Context(prec=60, rounding=ROUND_FLOOR)):
        # I_2(d) <= 2^d; 1/(2^d-1) <= 2*2^-d. Sum over d > cutoff.
        tail = Decimal(2) ** (1 - cutoff)
        low = finite_product(counts, ROUND_FLOOR) - tail
    assert Decimal("0.2160792508") < low <= high < Decimal("0.2160792510")
    assert high - low < Decimal("1e-20")
    print(f"Euler product lies in [{low}, {high}]")
