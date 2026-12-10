"""Check the exact common-factor reduction on monic progression sums over F2 and F4."""

from functools import cache


def check_field(bits, max_degree, modulus_degree):
    """Polynomial coefficients occupy successive blocks of one or two bits."""
    q = 1 << bits
    mask = q - 1
    reduction = {1: 0b11, 2: 0b111}[bits]

    def field_mul(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= reduction
        return result

    def scale(f, c):
        result = 0
        offset = 0
        while f:
            result |= field_mul(f & mask, c) << offset
            f >>= bits
            offset += bits
        return result

    def degree(f):
        return (f.bit_length() - 1) // bits

    def monics(d):
        return range(q**d, 2 * q**d)

    def lead(f):
        return f >> (bits * degree(f))

    def inverse(c):
        return next(x for x in range(1, q) if field_mul(x, c) == 1)

    @cache
    def divrem(a, b):
        assert b
        quotient = 0
        inv = inverse(lead(b))
        while a and degree(a) >= degree(b):
            shift = bits * (degree(a) - degree(b))
            c = field_mul(lead(a), inv)
            quotient ^= c << shift
            a ^= scale(b, c) << shift
        return quotient, a

    def gcd(a, b):
        while b:
            a, b = b, divrem(a, b)[1]
        return scale(a, inverse(lead(a)))

    # Factorization by trial division supplies the values on each side.
    primes = []
    mu = {1: 1}
    liouville = {1: 1}
    for d in range(1, max_degree + 1):
        for f in monics(d):
            for p in primes:
                if degree(p) * 2 > d:
                    break
                cofactor, remainder = divrem(f, p)
                if not remainder:
                    mu[f] = -mu[cofactor] if divrem(cofactor, p)[1] else 0
                    liouville[f] = -liouville[cofactor]
                    break
            if f not in mu:
                primes.append(f)
                mu[f] = liouville[f] = -1

    checks = 0
    for modulus_deg in range(1, modulus_degree + 1):
        for modulus in monics(modulus_deg):
            for residue in range(q**modulus_deg):
                g = gcd(modulus, residue)
                m, rem_m = divrem(modulus, g)
                h, rem_h = divrem(residue, g)
                assert rem_m == rem_h == 0
                for n in range(degree(g), max_degree + 1):
                    original = [f for f in monics(n) if divrem(f ^ residue, modulus)[1] == 0]
                    reduced = [f for f in monics(n - degree(g)) if divrem(f ^ h, m)[1] == 0]
                    assert len(original) == len(reduced)
                    assert sum(mu[f] for f in original) == mu[g] * sum(
                        mu[f] for f in reduced if gcd(f, g) == 1
                    )
                    assert sum(liouville[f] for f in original) == liouville[g] * sum(
                        liouville[f] for f in reduced
                    )
                    checks += 1
    return checks


if __name__ == "__main__":
    for args in [(1, 8, 4), (2, 4, 2)]:
        count = check_field(*args)
        print(f"F_{1 << args[0]}: {count} exact residue-class and degree cases passed")
