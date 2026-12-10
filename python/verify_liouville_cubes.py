"""Exact Liouville cube and Walsh normalization checks on binary monic layers."""

from fractions import Fraction
from itertools import product
from math import prod
from verify_walsh_square_divisors import lam
from verify_marked_prime_moments import Ring


def cube(directions):
    vertices = [0]
    for u in directions:
        vertices += [x ^ u for x in vertices]
    return vertices


def check(n, shifts, order, field_degree=1):
    size = 1 << (field_degree*n)
    arithmetic = lam
    if field_degree == 2:
        field = Ring(2)
        primes = {d: field.irreducibles(d) for d in range(1, n+1)}
        signs = {1: 1}
        for m in range(1, n+1):
            for d in range(1, m+1):
                for p, f in product(primes[d], field.monics(m-d)):
                    polynomial = field.mul(p, f)
                    expected = -signs[f]
                    assert signs.setdefault(polynomial, expected) == expected
        arithmetic = signs.__getitem__
    def value(x):
        return prod(arithmetic(size ^ x ^ h) for h in shifts)
    values = [value(x) for x in range(size)]
    total = collisions = 0
    for step in product(range(size), repeat=order):
        vertices = cube(step)
        flat = [w ^ h for w in vertices for h in shifts]
        collisions += len(flat) != len(set(flat))
        signed = sum(prod(values[x ^ w] for w in vertices) for x in range(size))
        flat_total = sum(prod(arithmetic((size ^ x) ^ a) for a in flat) for x in range(size))
        assert flat_total == signed
        total += signed
    mass = Fraction(total, size ** (order+1))
    assert Fraction(collisions, size**order) <= Fraction(len(shifts)**2*2**order, size)
    if order == 2:
        coeff = [Fraction(sum((-1)**((x & w).bit_count())*v for x, v in enumerate(values)),
                          size) for w in range(size)]
        assert mass == sum(v**4 for v in coeff)
        for w in range(size):
            twisted = Fraction(sum((-1)**(((size+x) & (size+w)).bit_count())*v
                                   for x, v in enumerate(values)), size)
            assert twisted == -coeff[w]
    return mass, collisions


if __name__ == "__main__":
    for n, shifts, s in ((3,(2,),1),(3,(0,2),2),(4,(1,3,5),2),(3,(0,5),3)):
        print("degree", n, "shifts", shifts, "order", s, "power and bad cubes", check(n,shifts,s))
    print("F4 degree 3, shifted pair, order 2:", check(3, (0,5), 2, field_degree=2))
