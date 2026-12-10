"""Finite independent checks of the two-step Buchstab weights over F_2[T]."""

from functools import cache


def quotient_remainder(numerator, divisor):
    quotient = 0
    while numerator.bit_length() >= divisor.bit_length():
        exponent = numerator.bit_length() - divisor.bit_length()
        quotient ^= 1 << exponent
        numerator ^= divisor << exponent
    return quotient, numerator


@cache
def factors(polynomial):
    if polynomial == 1:
        return ()
    degree = polynomial.bit_length() - 1
    for divisor in range(2, 1 << (degree // 2 + 1)):
        quotient, remainder = quotient_remainder(polynomial, divisor)
        if remainder == 0:
            return (divisor,) + factors(quotient)
    return (polynomial,)


def degree(polynomial):
    return polynomial.bit_length() - 1


def rough(polynomial, cutoff):
    return all(degree(p) >= cutoff for p in factors(polynomial))


def multiply(left, right):
    product = 0
    while right:
        if right & 1:
            product ^= left
        left <<= 1
        right >>= 1
    return product


def check_weights(max_degree=12):
    checks = 0
    for n in range(2, max_degree + 1):
        for polynomial in range(1 << n, 1 << (n + 1)):
            multiset = factors(polynomial)
            prime = len(multiset) == 1
            distinct = set(multiset)
            for y in range(n // 3, n):
                strip = len(multiset) == 2 and rough(polynomial, y + 1)
                for z in range(1, y + 1):
                    band = [p for p in distinct if z <= degree(p) <= y]
                    a = rough(polynomial, z)
                    b = sum(rough(quotient_remainder(polynomial, p)[0], z) for p in band)
                    full_triple = len(multiset) == len(band) == 3
                    residual = max(0, len(band) - 1) if a and not full_triple else 0
                    assert a - b == prime + strip - 2 * full_triple - residual
                    assert a - b <= prime + strip
                    if 4 * z > n:
                        assert residual <= 1
                    checks += 1
    return checks


def check_strip_counts(max_degree=14):
    samples = 0
    for n in range(1, max_degree + 1):
        polys = range(1 << n, 1 << (n + 1))
        prime_count = sum(len(factors(f)) == 1 for f in polys)
        for y in range(n + 1):
            count = sum(len(factors(f)) == 2 and rough(f, y + 1) for f in polys)
            width = max(0, n // 2 - y)
            assert (y + 1) ** 2 * count <= width * (1 << n)
            assert (y + 1) ** 2 * count <= 2 * n * width * prime_count
            samples += 1
    return samples


def check_signed_reductions():
    cases = 0
    for n in range(6, 13):
        for z, y in {(n // 3, (n - 1) // 2), (n // 4, n // 3)}:
            for shift in (1, 2, 3):
                prime_sum = [0, 0]
                sieve_and_triples = [0, 0]
                strip_and_residual = [0, 0]
                error_mass = 0
                for f in range(1 << n, 1 << (n + 1)):
                    ps = factors(f)
                    band = {p for p in ps if z <= degree(p) <= y}
                    triple = len(ps) == len(band) == 3
                    strip = len(ps) == 2 and rough(f, y + 1)
                    a = rough(f, z)
                    b = sum(rough(quotient_remainder(f, p)[0], z) for p in band)
                    residual = max(0, len(band) - 1) if a and not triple else 0
                    shifted_factors = factors(f ^ shift)
                    lam = (-1) ** len(shifted_factors)
                    mu = lam if len(shifted_factors) == len(set(shifted_factors)) else 0
                    for i, value in enumerate((mu, lam)):
                        prime_sum[i] += (len(ps) == 1) * value
                        sieve_and_triples[i] += (a - b + 2 * triple) * value
                        strip_and_residual[i] += (residual - strip) * value
                    error_mass += strip + residual
                for i in (0, 1):
                    assert prime_sum[i] == sieve_and_triples[i] + strip_and_residual[i]
                    assert abs(prime_sum[i] - sieve_and_triples[i]) <= error_mass
                    cases += 1
    return cases


def degree_tie(poly, lo, hi):
    degrees = sorted(map(degree, factors(poly)))
    return len(degrees) >= 2 and lo <= degrees[0] < hi and degrees[0] == degrees[1]


def shifted_sign(poly, shift, use_mobius):
    ps = factors(poly ^ shift)
    if use_mobius and len(set(ps)) < len(ps):
        return 0
    return (-1) ** len(ps)


def check_separated_layers():
    """Compare output-first and small-prime-first sums, preserving both tie signs."""
    count = 0
    for n in range(7, 12):
        z, y = n // 3, (n - 1) // 2
        for lo in range(1, z + 1):
            for shift in (1, 3):
                for mobius in (True, False):
                    actual = base = marked_base = tie_a = tie_b = 0
                    for poly in range(1 << n, 2 << n):
                        value = shifted_sign(poly, shift, mobius)
                        marks = {p for p in factors(poly) if z <= degree(p) <= y}
                        actual += rough(poly, z) * (1 - len(marks)) * value
                        base += rough(poly, lo) * value
                        tie_a += degree_tie(poly, lo, z) * value
                        for p in marks:
                            cofactor = quotient_remainder(poly, p)[0]
                            marked_base += rough(cofactor, lo) * value
                            tie_b += degree_tie(cofactor, lo, z) * value
                    layer_a = layer_b = 0
                    for d in range(lo, z):
                        primes = [q for q in range(1 << d, 2 << d) if len(factors(q)) == 1]
                        for cofactor in range(1 << (n-d), 2 << (n-d)):
                            weight_a = rough(cofactor, d + 1)
                            weight_b = sum(
                                rough(quotient_remainder(cofactor, p)[0], d + 1)
                                for p in set(factors(cofactor)) if z <= degree(p) <= y
                            )
                            for q in primes:
                                signed = shifted_sign(multiply(q, cofactor), shift, mobius)
                                layer_a += weight_a * signed
                                layer_b += weight_b * signed
                    assert actual == base - marked_base - layer_a + layer_b - tie_a + tie_b
                    count += 1
    return count


def check_degree_tie():
    # At y=n/3, three different irreducibles of the same degree are eligible.
    primes = (0b10011, 0b11001, 0b11111)
    polynomial = multiply(multiply(primes[0], primes[1]), primes[2])
    assert factors(polynomial) == primes
    assert degree(polynomial) == 12
    assert rough(polynomial, 3)
    b = sum(
        rough(quotient_remainder(polynomial, p)[0], 3)
        for p in primes if 3 <= degree(p) <= 4
    )
    assert 1 - b == -2


if __name__ == "__main__":
    check_degree_tie()
    print(f"Passed {check_separated_layers()} separated signed sieve sums.")
    print(f"Passed {check_signed_reductions()} signed prime-sum identities and bounds.")
    print(f"Passed {check_strip_counts()} finite semiprime strip bounds.")
    print(f"Passed {check_weights():,} polynomial/cutoff cases and the degree-tie test.")
