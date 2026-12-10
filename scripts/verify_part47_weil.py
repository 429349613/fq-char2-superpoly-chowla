"""Finite F2[T] checks for trivial factors and the Part47b reciprocal-root bounds."""

from math import exp, sqrt


# Gaussian integers, kept exact for the character and series identities.
ZERO, ONE, NEG_ONE, I = (0, 0), (1, 0), (-1, 0), (0, 1)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(c, a):
    return c * a[0], c * a[1]


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def power(a, n):
    result = ONE
    for _ in range(n):
        result = mul(result, a)
    return result


def norm_squared(a):
    return a[0] ** 2 + a[1] ** 2


def product_series(a, b, limit):
    result = [ZERO] * (limit + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[: limit + 1 - i]):
            result[i + j] = add(result[i + j], mul(x, y))
    return result


def divrem(f, p):
    quotient = 0
    while f and f.bit_length() >= p.bit_length():
        shift = f.bit_length() - p.bit_length()
        quotient |= 1 << shift
        f ^= p << shift
    return quotient, f


def mobius_liouville(limit):
    primes = []
    mu = [0] * (1 << (limit + 1))
    lam = mu.copy()
    mu[1] = lam[1] = 1
    for f in range(2, len(mu)):
        for p in primes:
            if 2 * (p.bit_length() - 1) > f.bit_length() - 1:
                break
            g, remainder = divrem(f, p)
            if not remainder:
                mu[f] = -mu[g] if divrem(g, p)[1] else 0
                lam[f] = -lam[g]
                break
        if not lam[f]:
            primes.append(f)
            mu[f] = lam[f] = -1
    return mu, lam


def check_character(modulus_degree, units, roots, mu, lam, limit):
    mask = (1 << modulus_degree) - 1
    chi = lambda f: units.get(f & mask, ZERO)
    lfun, mobius, liouville, lfun_chi_squared = [], [], [], []
    for n in range(limit + 1):
        totals = [ZERO] * 4
        for f in range(1 << n, 2 << n):
            x = chi(f)
            values = [x, scale(mu[f], x), scale(lam[f], x), mul(x, x)]
            totals = [add(a, b) for a, b in zip(totals, values)]
        for series, total in zip((lfun, mobius, liouville, lfun_chi_squared), totals):
            series.append(total)

    # Euler identities, with the numerator kept also when chi squared is principal.
    assert product_series(lfun, mobius, limit) == [ONE] + [ZERO] * limit
    numerator = [lfun_chi_squared[k // 2] if k % 2 == 0 else ZERO for k in range(limit + 1)]
    assert product_series(lfun, liouville, limit) == numerator
    if modulus_degree == 2:
        # The quadratic character modulo T² has L(u)=1-u and trivial zero 1.
        # Its Liouville numerator equals (1-u²)/(1-2u²).
        assert lfun == [ONE, NEG_ONE] + [ZERO] * (limit - 1)
        assert product_series(numerator, [ONE, ZERO, (-2, 0)], limit) == (
            [ONE, ZERO, NEG_ONE] + [ZERO] * (limit - 2)
        )
    else:
        # The order-four character modulo T³ is primitive: 1+T² maps to -1.
        assert chi(0b101) != chi(1)
        assert lfun == [ONE, I, (-1, -1)] + [ZERO] * (limit - 2)

    factored = [ONE]
    for root in roots:
        assert norm_squared(root) <= 2
        factored = product_series(factored, [ONE, scale(-1, root)], len(factored))
    assert lfun[: len(factored)] == factored
    for j in range(1, limit + 1):
        total = ZERO
        for root in roots:
            total = add(total, power(root, j))
        assert norm_squared(total) <= 2 ** (2 * j)

    # Finite numerical samples of the analytic circle and coefficient bounds.
    circle_cases = coefficient_cases = 0
    for radius in (0.25, 0.45, 0.6):
        t = sqrt(2) * radius
        for cutoff in (0, 1, 2, 5):
            low = sum((2 * radius) ** j / j for j in range(1, cutoff + 1))
            tail = len(roots) * t ** (cutoff + 1) / ((cutoff + 1) * (1 - t))
            majorant = exp(low + tail)
            for direction in (1, -1, 1j, -1j):
                value = 1
                for root in roots:
                    value *= 1 - complex(*root) * radius * direction
                assert abs(1 / value) <= majorant * (1 + 1e-12)
                circle_cases += 1
            for n, coeff in enumerate(mobius):
                assert sqrt(norm_squared(coeff)) * radius**n <= majorant * (1 + 1e-12)
                coefficient_cases += 1
    return circle_cases, coefficient_cases


if __name__ == "__main__":
    limit = 11
    mu, lam = mobius_liouville(limit)
    examples = [
        (2, {1: ONE, 3: NEG_ONE}, [ONE]),
        (3, {1: ONE, 3: I, 5: NEG_ONE, 7: (0, -1)}, [ONE, (-1, -1)]),
    ]
    for degree, character, roots in examples:
        circles, coeffs = check_character(degree, character, roots, mu, lam, limit)
        print(f"mod T^{degree}: exact character series through degree {limit}; "
              f"{circles} circle and {coeffs} coefficient samples passed")
