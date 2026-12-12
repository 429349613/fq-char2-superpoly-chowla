"""Exact controls for the finite formulas in Part 59. Python standard library."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, prod


def multiplicity(nu, degree, i):
    return sum(comb(nu - 1, j) * comb(degree - nu, i - j) * 2 ** (i - j)
               for j in range(i + 1))


def cap(nu, degree, i):
    return sum(comb(nu + 1, j) * comb(degree - nu, i - j) * 2 ** (i - j)
               for j in range(i + 1))


def partitions(n, bound=None):
    if n == 0:
        yield ()
        return
    for j in range(1, min(n, bound or n) + 1):
        for tail in partitions(n - j, j):
            yield (j,) + tail


@cache
def cycle_weights(degree):
    """Signed cycle index, enumerating selected supports before simplification."""
    out = [Fraction(0)] * (degree + 1)
    for parts in partitions(degree):
        centralizer = prod(a**parts.count(a) * factorial(parts.count(a)) for a in set(parts))
        factor = Fraction((-1)**(degree - len(parts)), centralizer)
        for mask in range(1 << len(parts)):
            i = mask.bit_count()
            out[i] += factor * factorial(i) * prod(
                a for j, a in enumerate(parts) if (mask >> j) & 1)
    return out


def check_coefficients():
    total = 0
    t = Fraction(1, 42)
    for r, s in product(range(2, 13), [0, *range(2, 13)]):
        degree = r + s
        nu = 4 if s else 2
        for i in range(degree + 2):
            raw = multiplicity(nu, degree, i)
            if i < degree:
                c = degree - i
                polar = sum(x * y * (-1)**(a + b - c + i) * comb(a + b - 1, c - 1)
                            for a, x in enumerate(cycle_weights(r))
                            for b, y in enumerate(cycle_weights(s)) if a + b >= c)
                assert raw == polar
            else:
                assert raw == 0
            after = sum(comb(2, d) * multiplicity(nu, degree, i - d)
                        for d in range(min(2, i) + 1))
            assert after == cap(nu, degree, i)
            assert after * t**i <= (1 + t)**2 * (1 + 2*t)**degree
            total += 1
    return total


def check_support():
    q = 16384
    assert 42**27 * 22**610 < 121**27 * 21**610
    assert 121**180 < q**89
    assert Fraction(27, 500 * 180) == Fraction(3, 10000)
    assert Fraction(3, 10000) - Fraction(1, 4000) == Fraction(1, 20000)
    count = 0
    for n in [*range(41, 400), 999, 1000, 1001, 2999, 3000, 3001, 10000]:
        start = 18*n//25 + 1 - n//2
        assert 11*n <= 50*start
        # Every possible free length, with the largest allowed repeated part.
        for length in range(start, n + 1):
            rho = n//1000
            i_min = max(0, (length + 3)//4 - 2 - rho)
            assert 4*(i_min + rho + 2) >= length
            assert i_min == 0 or 4*(i_min + rho + 1) < length
            assert 27*n <= 500*(i_min + 2)
            assert 27*(n + length) <= 610*(i_min + 2)
            count += 1
    return count


def convolution(a, b):
    return [sum(a[j] * b[d-j] for j in range(d+1)) for d in range(len(a))]


def check_euler(hit, depth=15):
    """Compare squarefree divisor coefficients with all prime-power layers."""
    q = 16384
    primes = {}
    mobius = [Fraction(1)] + [Fraction(0)] * depth
    mass = mobius.copy()
    for d in range(1, depth + 1):
        x = q**d
        primes[d] = (x - sum(e*a for e, a in primes.items() if d % e == 0)) // d
        bad = hit.get(d, 0)
        good = primes[d] - bad
        c = -Fraction(1, x - 1)
        mobius = convolution(mobius, [
            comb(good, k//d) * c**(k//d) if k % d == 0 else 0 for k in range(depth + 1)])
        for size, z in [(good, c), (bad, Fraction(1))]:
            group = [Fraction(1)] + [Fraction(0)] * depth
            for k in range(1, depth//d + 1):
                group[k*d] = sum((comb(size, j)*comb(k-1, j-1)*z**j
                                  for j in range(1, min(size, k)+1)), Fraction(0)) / x**k
            mass = convolution(mass, group)
    for j in range(depth + 1):
        assert isinstance(mass[j], Fraction)
        assert sum(mobius[:j+1]) == mass[j]
        assert sum(-k*mobius[k] for k in range(j+1)) == sum(mass[:j]) - j*mass[j]
        assert abs(mass[j])**4 * q**j <= Fraction(3, 2)**4
        assert sum(mass[:j+1]) >= Fraction(1, 2)
    return depth + 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('These checks require Python assertions.')
    print('Coefficient and deletion controls', check_coefficients())
    print('Degree and rounding controls', check_support())
    print('Euler layers', sum(check_euler(h) for h in ({}, {1: 1}, {2: 1}, {1: 2})))
