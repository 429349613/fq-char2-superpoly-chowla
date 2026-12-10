"""Exact binary Fourier and collision checks for shifted prime pairs, including A=B."""

from collections import Counter
from itertools import product

from verify_walsh_square_divisors import factors, fwht, mult, mu


def check(A, B):
    n = A + B
    size = 1 << (n + 2)
    pa = [p for p in range(1 << A, 2 << A) if factors(p) == (p,)]
    pb = [p for p in range(1 << B, 2 << B) if factors(p) == (p,)]
    indices = list(product(pa, pb))
    support = Counter(mult(p, q) for p, q in indices)
    cap = 2 if A == B else 1
    assert max(support.values()) <= cap
    mobius = [mu(h) for h in range(size)]
    spec = fwht(mobius)
    shell_specs = [fwht([mu(x) if x.bit_length() == j+1 else 0 for x in range(size)])
                   for j in range(n+2)]
    assert spec == [sum(row[i] for row in shell_specs) for i in range(size)]
    for phase in (0, 1):
        real, imag = [0]*size, [0]*size
        for i, (p, q) in enumerate(indices):
            k = 0 if phase == 0 else (i + p - 2*q) % 4
            real[mult(p,q)] += (1,0,-1,0)[k]
            imag[mult(p,q)] += (0,1,0,-1)[k]
        energy = sum(x*x + y*y for x,y in zip(real,imag))
        assert energy <= cap*len(indices)
        for density in (real, imag):
            ds = fwht(density)
            got = fwht([x*y for x,y in zip(spec,ds)])
            direct = [sum(density[v]*mobius[h ^ v] for v in support) for h in range(size)]
            assert got == [size*x for x in direct]
            assert sum(x*x for x in got) == size*sum((x*y)**2 for x,y in zip(spec,ds))
            assert sum(x*x for x in direct) <= max(map(abs,spec))**2*sum(x*x for x in density)
    print(f"A={A}, B={B}, ordered pairs={len(indices)}, max multiplicity={max(support.values())}, "
          f"shift count={size}, max absolute unnormalized Walsh coefficient={max(map(abs,spec))}")


if __name__ == "__main__":
    for p in [(1,1),(2,2),(3,1),(3,3),(4,2),(5,4),(5,5)]:
        check(*p)
