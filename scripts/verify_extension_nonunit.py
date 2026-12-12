"""Exhaust rough nonunit supports and signed residuals over the binary field."""
from math import gcd


def rem(x: int, y: int) -> int:
    while x.bit_length() >= y.bit_length():
        x ^= y << (x.bit_length()-y.bit_length())
    return x


def coprime(x: int, y: int) -> bool:
    while y:
        x, y = y, rem(x, y)
    return x == 1


def main() -> None:
    deltas = (-3, 0, 2)
    primes = []
    least_degree = {}
    for f in range(2, 512):
        for p in primes:
            if not rem(f, p):
                least_degree[f] = p.bit_length()-1
                break
        else:
            primes.append(f)
            least_degree[f] = f.bit_length()-1
    prime_set = set(primes)
    total = 0
    for n in range(1, 9):
        layer = range(1 << n, 2 << n)
        count = sum(f in prime_set for f in layer)
        assert 2*n*count >= 2**n
        for z in range(1, n+1):
            for weights in ([2 if least_degree[f] >= z else 0 for f in layer],
                            [(f % 5-2) if least_degree[f] >= z else 0 for f in layer]):
                b_num = sum(weights)
                assert abs(b_num) <= 2*n*2*count
                centered = [v*count-b_num*(f in prime_set)
                            for v, f in zip(weights, layer)]
                assert sum(centered) == 0
                assert sum(x*x for x in centered) <= 2**n*((2+4*n)*n*count)**2
        for d in range(1, 2 << n):
            bad = [f for f in range(1 << n, 2 << n) if not coprime(f, d)]
            for z in range(1, n+1):
                support = [f for f in bad if least_degree[f] >= z]
                cap = ((d.bit_length()-1)//z) * 2**(n-z)
                assert len(support) <= cap
                for b in deltas:
                    mass = sum(abs((f % 5-2)-b*(f in prime_set)) for f in support)
                    assert mass <= (2+abs(b))*cap
                    total += 1
        for a in range(2, 17):
            for den in range(1, a):
                if gcd(a, den) != 1:
                    continue
                z = (n*den)//a+1
                assert 1 <= z <= n and z*a > n*den
    print("Binary nonunit mass checks passed:", total)


if __name__ == "__main__":
    main()
