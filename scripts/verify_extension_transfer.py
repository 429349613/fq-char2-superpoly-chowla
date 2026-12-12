"""Finite checks of the transfer on monic binary layers. No external packages."""
from collections import Counter


def rem(x, d):
    while x.bit_length() >= d.bit_length():
        x ^= d << (x.bit_length() - d.bit_length())
    return x


def is_prime(f):
    return f > 1 and all(rem(f, d) for d in range(2, 1 << ((f.bit_length() - 1) // 2 + 1)))


def coprime(f, d):
    while d:
        f, d = d, rem(f, d)
    return f == 1


def rat(d, a, n):
    out = 0
    for i in range(n):
        out |= (a >> (d.bit_length() - 2)) << i if d > 1 else 0
        a = rem(2 * a, d)
    return out


def walsh(f):
    v = list(f)
    step = 1
    while step < len(v):
        for j in range(0, len(v), 2 * step):
            for i in range(j, j + step):
                x, y = v[i], v[i + step]
                v[i], v[i + step] = x + y, x - y
        step *= 2
    return v


def check(n):
    size = 1 << n
    tails = range(size)
    primes = [int(is_prime(size + x)) for x in tails]
    a = walsh(primes)
    phi = {}
    modes = {}
    reduced = {}
    for d in range(1, 1 << (n // 2 + 1)):
        norm = 1 << (d.bit_length() - 1)
        modes[d] = set()
        phi[d] = 0
        for r in range(norm):
            t = rat(d, r, n)
            modes[d].add(t)
            if coprime(r, d):
                phi[d] += 1
                assert t not in reduced
                reduced[t] = d
        assert len(modes[d]) == norm
    # Integer fourth-power version of Hayes's 2 * 2^(1/4) N^(3/4).
    for i in tails:
        denom = n * phi[reduced[i]] if i in reduced else 1
        excess = abs(a[i]) * denom - (size if i in reduced else 0)
        assert max(0, excess)**4 <= 32 * size**3 * denom**4

    weights = [[(-1)**x * (x % 7 - 3) for x in tails],
               [int((size + x).bit_count() % 2 == 1) for x in tails],
               [int(n % 2 == 0 and any(rem(size + x, f) == 0
                    for f in range(1 << (n // 2), 2 << (n // 2)) if is_prime(f)))
                for x in tails]]
    for w in weights:
        h = [sum(primes)*u - sum(w)*v for u, v in zip(w, primes)]
        assert sum(h) == 0
        b = walsh(h)
        shifts = [sum(h[x ^ y] for x in tails if primes[x]) for y in tails]
        assert size * sum(z*z for z in shifts) == sum((x*y)**2 for x, y in zip(a, b))
        budget = 0
        for d in modes:
            cells = Counter()
            for x in tails:
                cells[rem(size + x, d)] += h[x]
            moment = sum(y*y for y in cells.values())
            # Unit/nonunit split, including the possible bias of the trivial character.
            unit = [y for r, y in cells.items() if coprime(r, d)]
            bad_mass = sum(abs(h[x]) for x in tails if not coprime(size + x, d))
            assert abs(sum(unit)) <= bad_mass
            off = phi[d] * sum(y*y for y in unit) - sum(unit)**2
            assert off >= 0 and phi[d] * moment <= off + 2 * phi[d] * bad_mass**2
            norm = 1 << (d.bit_length() - 1)
            assert sum(b[i]**2 for i in modes[d]) == norm * moment
            budget += (size / (n * phi[d]))**2 * norm * moment
        assert size * sum(z*z for z in shifts) <= 2*(32*size**3)**0.5*sum(y*y for y in b) + 2*budget


if __name__ == "__main__":
    for n in range(2, 11):
        check(n)
    print("Binary transfer: degrees 2..10, three families, all shift and denominator cells passed.")
