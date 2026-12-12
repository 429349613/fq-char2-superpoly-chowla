"""Exhaustive binary-polynomial sieve for the small-degree examples."""
from math import isqrt
from itertools import product as tuples

def product(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out

def run(N=18):
    size = 1 << (N + 1)
    mu = [1] * size
    mu[0] = 0
    composite = bytearray(size)
    I = [0]*(N+1)
    for p in range(2, size):
        if composite[p]:
            continue
        d = p.bit_length()-1
        I[d] += 1
        mu[p] = -1
        for a in range(2, size >> d):
            m = product(p, a)
            composite[m] = 1
            mu[m] *= -1
        for a in range(1, size >> (2*d)):
            mu[product(product(p,p),a)] = 0
    S, C = [], []
    for n in range(N+1):
        w = [mu[f]*mu[f^1] for f in range(1 << n, 2 << n)]
        S.append(sum(map(abs,w)))
        C.append(sum(w))
        if n >= 3:
            assert (C[n]-S[n]) % 8 == 0
        if n >= 2 and n % 2 == 0:
            assert S[n] == S[n-1]+2*S[n-2]
        if n >= 5:
            assert (C[n]-4*I[(n-1)//2]) % 8 == 0
        k = n//4
        sqfree = k >= 1 and all(k % (e*e) for e in range(2,isqrt(k)+1))
        bit = int(n in (2,4) or (n%4 in (1,2) and sqfree))
        assert (C[n]//4)%2 == bit
    # Test all short multipliers, using a nonzero tail window after the prefix.
    for q in tuples(range(8), repeat=4):
        tail = [sum(c * C[n-j] for j,c in enumerate(q)) % 8 for n in range(8, N+1)]
        assert (not any(tail)) == all(c % 2 == 0 for c in q)
    assert C[:5] == [0,2,-2,0,4]

if __name__ == "__main__":
    run()
    print("OK: binary layers through 18 and 4096 short denominator tests")
