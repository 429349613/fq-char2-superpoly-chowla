"""Finite checks of the two independent square slices on binary monic layers."""

from functools import cache
from itertools import product


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a <<= 1
    return value


@cache
def divide(a, b):
    quotient = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        a ^= b << shift
        quotient ^= 1 << shift
    return quotient, a


@cache
def factor(f):
    factors = []
    for b in range(2, 1 << ((f.bit_length() - 1) // 2 + 1)):
        if 2 * (b.bit_length() - 1) > f.bit_length() - 1:
            break
        multiplicity = 0
        while True:
            quotient, rem = divide(f, b)
            if rem:
                break
            f = quotient
            multiplicity += 1
        if multiplicity:
            factors.append(multiplicity)
    if f > 1:
        factors.append(1)
    return factors


def mobius(f):
    if not f:
        return 0
    values = factor(f)
    return 0 if any(x > 1 for x in values) else (-1) ** len(values)


def liouville(f):
    return (-1) ** sum(factor(f)) if f else 0


@cache
def slices(f, j):
    values = {}
    for d in range(1, 1 << (j + 1)):
        quotient, rem = divide(f, mul(d, d))
        if not rem and (value := mobius(quotient)):
            values[d] = value
    return values


def check_layer(a_deg, b_deg, root, cores, shift, j):
    slopes = [mul(mul(root, root), core) for core in cores]
    assert all(x.bit_length() - 1 == b_deg for x in slopes)
    total = clipped = tail = unequal = 0
    cell_sums = {}
    for a in range(1 << a_deg, 2 << a_deg):
        x, y = (mul(b, a) ^ shift for b in slopes)
        first, second = slices(x, j), slices(y, j)
        assert len(first) <= 1 and len(second) <= 1
        weight = 1 + int(a % 3 == 0)
        actual = weight * liouville(x) * liouville(y)
        head = weight * sum(first.values()) * sum(second.values())
        for (d, v), (e, w) in product(first.items(), second.items()):
            unequal += int(d != e)
            cell_sums[d, e] = cell_sums.get((d, e), 0) + weight * v * w
        total += actual
        clipped += head
        tail += abs(actual - head)
    assert clipped == sum(cell_sums.values())
    assert abs(total - clipped) <= tail
    # The Part45r tail bound for witness weights bounded by 2.
    assert tail * (1 << j) <= 16 * 2 * (1 << a_deg)
    return unequal


if __name__ == "__main__":
    unequal = cases = 0
    for a_deg, b_deg, root, cores in [(8, 3, 3, (2, 3)), (10, 4, 2, (6, 7))]:
        for shift in (1, (1 << (a_deg + b_deg + 1)) ^ 3):
            for j in (1, 2, 3):
                unequal += check_layer(a_deg, b_deg, root, cores, shift, j)
                cases += 1
    assert unequal > 0
    print(f"{cases} finite layers passed; {unequal} nonzero slices had unequal square divisors")
