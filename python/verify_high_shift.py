"""Unbounded-shift anti/periodicity, checked by binary Berlekamp nullity."""
from collections import Counter


def divmod2(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        i = a.bit_length() - b.bit_length()
        a ^= b << i
        q ^= 1 << i
    return q, a


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def gcd(a, b):
    while b:
        a, b = b, divmod2(a,b)[1]
    return a


def derivative(f):
    return (f >> 1) & sum(1 << i for i in range(0, f.bit_length(), 2))


def mobius_berlekamp(f):
    """dim ker(x -> x^2-x) counts factors for squarefree inputs."""
    if f == 0 or gcd(f, derivative(f)) != 1:
        return 0
    d = f.bit_length() - 1
    pivots, v = {}, 1
    for j in range(d):
        w = v ^ (1 << j)
        while w:
            i = w.bit_length()-1
            if i not in pivots:
                pivots[i] = w
                break
            w ^= pivots[i]
        v = divmod2(v << 2, f)[1]
    return (-1)**(d-len(pivots))


def irreducible_trial(f):
    return all(divmod2(f, g)[1] != 0
               for g in range(2, 2 << ((f.bit_length()-1)//2)))


def test(n):
    family = range(1 << n, 2 << n)
    M = 1
    for f in family:
        u = derivative(f)
        M = mul(divmod2(M, gcd(M,u))[0], u)
    d = (n-1)//2
    L = 1
    for j in range(1, d+1):
        L = mul(L, (1 << (1 << j)) ^ 2)
    assert mul(L,L) == M
    N = L
    for _ in range(3):
        N = mul(N,N)
    sign = -1 if n % 8 in (1,7) else 1
    counts, prime_sum, prime_count = Counter(), 0, 0
    for f in family:
        mu, shifted = mobius_berlekamp(f), mobius_berlekamp(f ^ N)
        assert shifted == sign*mu
        counts[mu, shifted] += 1
        if irreducible_trial(f):
            prime_count += 1
            prime_sum += shifted
    A, B = (n+1)//2, n//2
    kernel_sum = squarefree_count = 0
    for a in range(1<<A, 2<<A):
        for b in range(1<<B, 2<<B):
            ab = mul(a,b)
            kernel_sum += mobius_berlekamp(a)*mobius_berlekamp(b)*sign*mobius_berlekamp(ab)
            squarefree_count += int(gcd(ab,derivative(ab)) == 1)
    assert kernel_sum == sign*squarefree_count
    assert N.bit_length()-1 == 8*((1 << (d+1))-2)
    print(f'n={n}, degL={L.bit_length()-1}, degN={N.bit_length()-1}, full_table={dict(sorted(counts.items()))}, '
          f'prime_sum={prime_sum}/{prime_count}, balanced correlation={kernel_sum}/{1<<n}')


if __name__ == '__main__':
    for deg in (3,5,7,9,11):
        test(deg)
