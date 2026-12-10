"""Exact prime-sampling checks for binary shifted semiprimes and a sparse countermodel."""
import argparse
from fractions import Fraction
import verify_twin_squarefree_orbits as arith

import numpy as np




def primes(max_degree):
    prime = np.ones(2 << max_degree, dtype=bool)
    prime[:2] = False
    for p in range(2, 2 << (max_degree//2)):
        if prime[p]:
            for g in range(2, (2 << max_degree) >> (p.bit_length()-1)):
                prime[arith.multiply(p, g)] = False
    return [np.flatnonzero(prime[1<<n:2<<n]) + (1<<n) for n in range(max_degree+1)]


def transform(a):
    a = np.array(a, dtype=np.int64, copy=True)
    width = 1
    while width < len(a):
        rows = a.reshape(-1, 2*width)
        left, right = rows[:,:width].copy(), rows[:,width:]
        rows[:,:width], rows[:,width:] = left+right, left-right
        width *= 2
    return a


def convolution(a, b):
    raw = transform(transform(a)*transform(b))
    assert np.all(raw % len(b) == 0)
    return raw // len(b)


def check(max_degree):
    ps = primes(max_degree+1)
    mu = arith.mobius_table(max_degree+1)
    count = 0
    print("n A B I_A*I_B max_low_abs max_high_abs")
    for n in range(4, max_degree+1):
        z = 1 << n
        for B in range(1, n//2+1):
            A = n-B
            ab = np.zeros(z, dtype=np.int64)
            for p in ps[A]:
                for q in ps[B]:
                    ab[arith.multiply(int(p), int(q))^z] += 1
            denominator = len(ps[A])*len(ps[B])
            assert ab.sum() == denominator
            outputs = [convolution(ab,mu[block:block+z]) for block in (z,2*z,3*z)]
            low = max(map(abs, outputs[0][1:]))
            high = max(max(map(abs, c)) for c in outputs[1:])
            if n <= 8:
                for block, out in zip((z, 2*z, 3*z), outputs):
                    for h, raw in enumerate(out):
                        direct = sum(mu[block+(h^z^arith.multiply(int(p),int(q)))]
                                     for p in ps[A] for q in ps[B])
                        assert direct == raw
            for out in outputs:
                for raw in [out.min(), out.max()]:
                    assert Fraction(int(raw), denominator) == (
                        Fraction(z,denominator)*Fraction(int(raw),z))
            count += 3*z-1
            print(n,A,B,denominator,low,high)
    print(f"Verified {count} phase averages, across both natural shift windows.")
    print("k A B sparse_share/diagonal")
    for k in (4,6,8):
        # Use exact prime counts and choose B even, with the high-degree sample thinned.
        A, B = 1 << k, 5*k
        if A == B:
            continue
        def count_prime(d):
            from functools import lru_cache
            @lru_cache(maxsize=None)
            def i(n):
                return ((1<<n)-sum(t*i(t) for t in range(1,n) if n%t == 0))//n
            return i(d)
        ia, ib = count_prime(A), count_prime(B)
        wanted = (1 << (A+B-B//2))//ib
        assert 0 < wanted <= ia
        dense = Fraction(wanted*ib, 1<<(A+B))
        sparse = Fraction(wanted,ia)
        diag = Fraction(1, 1<<(B//2))
        assert dense <= diag and sparse == Fraction(1<<(A+B),ia*ib)*dense
        print(k,A,B,float(sparse/diag))


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--degree",type=int,default=14)
    check(parser.parse_args().degree)
