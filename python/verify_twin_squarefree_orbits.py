"""Verify exact binary twin-squarefree and translation-orbit identities."""
import argparse


def multiply(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def mobius_table(max_degree):
    limit = 1 << (max_degree + 1)
    prime_factor = [0] * limit
    quotient = [0] * limit
    mu = [0] * limit
    mu[1] = 1
    for p in range(2, 1 << (max_degree // 2 + 1)):
        if prime_factor[p]:
            continue
        for g in range(2, limit >> (p.bit_length()-1)):
            f = multiply(p, g)
            if not prime_factor[f]:
                prime_factor[f], quotient[f] = p, g
    for f in range(2, limit):
        p = prime_factor[f]
        if p == 0:
            prime_factor[f], mu[f] = f, -1
        elif prime_factor[quotient[f]] != p:
            mu[f] = -mu[quotient[f]]
    return mu


def compose(f, g):
    value = 0
    for j in reversed(range(f.bit_length())):
        value = multiply(value, g) ^ ((f >> j) & 1)
    return value


def verify(limit):
    mu = mobius_table(limit)
    squarefree_counts = []
    checked = 0
    for n in range(limit+1):
        start = 1 << n
        twins = sum(mu[f]**2 * mu[f^1]**2 for f in range(start, 2*start))
        c = sum(mu[f] * mu[f^1] for f in range(start, 2*start))
        squarefree_counts.append(twins)
        if n >= 3:
            assert (twins - c) % 8 == 0
        if n >= 2 and n % 2 == 0:
            assert twins == squarefree_counts[n-1] + 2*squarefree_counts[n-2]
        if n >= 4 and n % 2 == 0:
            k = n//2
            fixed = {}
            swapped = {}
            for g in range(1 << k, 2 << k):
                f = compose(g, 6)
                sign = (-1) ** ((g >> (k-1)) & 1)
                assert mu[f] == sign * mu[g]**2
                fixed[f] = mu[f] * mu[f^1]
                swapped[f^2] = mu[f^2]**2
            assert sum(fixed.values()) == squarefree_counts[k]
            for f in range(start, 2*start):
                image = compose(f, 3)
                assert (image == f) == (f in fixed)
                assert (image == f^1) == (f in swapped)
                if f in fixed or f in swapped:
                    assert mu[f]*mu[f^1] == (fixed | swapped)[f]
                checked += 1
        print(n, twins, c)
    print(f'All checks passed through degree {limit}, including {checked} orbit classifications.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--degree', type=int, default=16)
    verify(parser.parse_args().degree)
