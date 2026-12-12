"""Checks for extracting an isolated squarefree coefficient in characteristic two."""
from math import gcd, isqrt


def squarefree(n):
    return n > 0 and all(n % (d * d) for d in range(2, isqrt(n) + 1))


def bit(n):
    return int(n in (2, 4) or n % 4 in (1, 2) and squarefree(n // 4))


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def isolate(i, j, offsets):
    """Impose one squared prime factor for each offset not aligned with the target."""
    c, o = 4 ** (i + 1), j + 2 * 4**i
    a, m, r = 0, 1, 2
    constraints = []
    for b in offsets:
        if b == o:
            continue
        r += 1
        while not prime(r) or (b - o) % r == 0:
            r += 1
        t = (b - o) * pow(c, -1, r**2) % (r**2)
        a += m * ((t - a) * pow(m, -1, r**2) % (r**2))
        m *= r**2
        assert gcd(a, m) == 1
        constraints.append((b, r))
    while a < 5 or not prime(a):
        a += m
    n = c * a + o
    assert all((n - b) % (r * r) == 0 for b, r in constraints)
    assert bit((n - j) // 4**i) == 1
    for k in range(i + 1):
        for shift in range(j + 1 if k == i else j + 6):
            if (k, shift) == (i, j):
                continue
            if (n - shift) % 4**k == 0:
                v = (n - shift) // 4**k
                if v % 4 in (1, 2) and shift + (v % 4) * 4**k in offsets | {o}:
                    assert bit(v) == 0


def main():
    for i in range(3):
        for j in range(4):
            o = j + 2 * 4**i
            isolate(i, j, {o, o - 1, o + 1, o + 2})
    # Direct Frobenius and integer reduction tests with the small exact signed sums.
    signed = [0, 2, -2, 0, 4, 4, 4, -8, 8, -12, -20, -24]
    for n, v in enumerate(signed):
        assert v // 4 % 2 == bit(n)
        assert (v - (v % 4 if n < 5 else 0)) // 4 % 2 == bit(n)
    for i in range(3):
        for j in range(3):
            seen = False
            for p in range(5, 20000):
                if not prime(p):
                    continue
                n = j + 4**i * (4 * p + 2)
                if all(not bit((n - k) // 4**h)
                       for h in range(i + 1) for k in range(j + 1)
                       if (h, k) != (i, j) and (n - k) % 4**h == 0):
                    seen = True
                    break
            assert seen
    print("PASS: squarefree offsets, isolated Frobenius coefficients, integer bit extraction")


if __name__ == "__main__":
    main()
