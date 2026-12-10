"""Check square-divisor slices on actual two-row Frobenius fibres over F2."""
from itertools import product
from random import Random

from verify_walsh_square_divisors import divmod2, factors, mu, mult


def square(f):
    return mult(f, f)


def divides(d, f):
    return divmod2(f, d)[1] == 0


def split(f, parity):
    return sum(((f >> (2 * i + parity)) & 1) << i for i in range((f.bit_length() + 1) // 2))


def gcd(a, b):
    while b:
        a, b = b, divmod2(a, b)[1]
    return a


def check():
    rng = Random(4204)
    count = [0, 0, 0, 0]
    for _ in range(180):
        pi = rng.choice((2, 3, 7))
        a = rng.randrange(16, 32)
        slopes = rng.sample(range(2, 8), 2)
        h = rng.randrange(1, 32)
        rows = []
        for b in slopes:
            g = gcd(b, h)
            e = divmod2(b, g)[0]
            z = divmod2(h, g)[0]
            core = 1
            root = 1
            primes = factors(e)
            for p in set(primes):
                if primes.count(p) % 2:
                    core = mult(core, p)
                for _ in range(primes.count(p) // 2):
                    root = mult(root, p)
            n = mult(pi, core)
            f = mult(e, a) ^ z
            u, v = split(mult(n, f), 0), split(mult(n, f), 1)
            if divides(pi, v) or divides(pi, core):
                break
            rows.append((n, e, z, u, v, mult(pi, mult(core, root))))
        if len(rows) != 2:
            continue
        for ds in product(range(1, 4), repeat=2):
            L = mult(*ds)
            width = L.bit_length() - 1
            for x in range(1 << width):
                for y in range(1 << (4-width)):
                    w = x ^ mult(L, y)
                    raw_product = 1
                    class_product = 1
                    for (n, e, z, u, v, c), d in zip(rows, ds):
                        raw = mult(e, a ^ mult(pi, square(w))) ^ z
                        raw0 = mult(e, a ^ mult(pi, square(x))) ^ z
                        hit = divides(square(d), raw)
                        assert hit == divides(square(d), raw0)
                        if hit:
                            v1, r1 = divmod2(v, d)
                            u1, r0 = divmod2(u ^ mult(c, x), d)
                            assert not r1 and not r0
                            slope = mult(c, divmod2(L, d)[0])
                            sliced = square(u1 ^ mult(slope, y)) ^ (square(v1) << 1)
                            q = divmod2(raw, square(d))[0]
                            assert sliced == mult(n, q)
                            raw_product *= mu(q)
                            class_product *= mu(n) * mu(sliced)
                        else:
                            raw_product = class_product = 0
                    assert raw_product == class_product
                    count[0] += 1
                    if raw_product:
                        count[1] += 1
                        count[2] += ds != (1, 1)
                        count[3] += ds[0] == ds[1] != 1
    assert all(count)
    return count


if __name__ == "__main__":
    print("Fibre tuples, nonzero terms, nontrivial square tuples, shared square roots:", *check())
