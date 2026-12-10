"""Check prime fractions, Frobenius axes and bandwidth margins over F_2[T]."""

from collections import Counter
from itertools import product
from random import Random


def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def qr(a, b):
    quotient = 0
    while a and a.bit_length() >= b.bit_length():
        power = a.bit_length() - b.bit_length()
        quotient ^= 1 << power
        a ^= b << power
    return quotient, a


def primes(t):
    return [p for p in range(1 << t, 2 << t)
            if all(qr(p, d)[1] for d in range(2, 2 << (t // 2)))]


def freq(d, p, u):
    return qr(u << d, p)[0]


def sign(p, u, x):
    return 1 - 2 * (freq(1, p, mul(u, x)) & 1)


def axis(p, x):
    val = mul(p, x)
    return sum(((val >> (2 * j + 1)) & 1) << j for j in range(val.bit_length() // 2))


def fractions_test():
    count = 0
    for t in range(1, 6):
        fractions = list(product(primes(t), range(1, 1 << t)))
        assert len({freq(2 * t, p, u) for p, u in fractions}) == len(fractions)
        for d in range(1, 2 * t + 2):
            clusters = Counter(freq(d, p, u) for p, u in fractions)
            assert max(clusters.values()) <= 1 << max(0, 2 * t - d)
        for p in primes(t):
            for a in range(2 << t):
                assert sum(sign(p, u, a) for u in range(1 << t)) == ((1 << t) if not qr(a, p)[1] else 0)
                for u in range(1, 1 << t):
                    for d in range(1, t + 1):
                        x = (a + p + u) % (1 << d)
                        assert sign(p, u, x) == 1 - 2 * ((mul(freq(d, p, u), x) >> (d - 1)) & 1)
                        count += 1
    return count


def joint_test():
    rng = Random(421337)
    checked = 0
    for t in (2, 3):
        fractions = list(product(primes(t), range(1, 1 << t)))
        nfreq = len(fractions)
        coef = [[rng.randrange(-4, 5) for _ in fractions] for _ in fractions]
        l2 = sum(a * a for row in coef for a in row)
        pi, tau = primes(3)
        for A in range(3, 10):
            d = (A + 3) // 2
            base = 1 << A
            offsets = axis(pi, base), axis(tau, base)
            image = {(axis(pi, a) ^ offsets[0], axis(tau, a) ^ offsets[1]) for a in range(base, 2 * base)}
            assert len(image) == base
            assert all(x < 1 << d and y < 1 << d for x, y in image)
            table = [[sign(p, u, x) for p, u in fractions] for x in range(1 << d)]
            rhs = (1 << (2 * d + 2 * max(0, 2 * t - d))) * l2
            total = 0
            for x, y in image:
                total += sum(table[x][i] * sum(coef[i][j] * table[y][j] for j in range(nfreq))
                             for i in range(nfreq)) ** 2
            assert total <= rhs
            checked += len(image)
    return checked


def residue_energy_test():
    checked = 0
    rng = Random(422025)
    pi, tau = primes(3)
    for B, t in ((1, 3), (2, 3), (2, 4), (3, 4), (3, 5)):
        slopes = list(range(1 << B, 2 << B))
        pset = primes(t)
        for shift in (1, 3, (1 << (B + 4)) | 5):
            def residue(p, b, a):
                inverse = next(u for u in range(1, 1 << t) if qr(mul(u, b), p)[1] == 1)
                return qr(mul(inverse, axis(a, mul(b, shift))), p)[1]

            reps = {(p, b, a): residue(p, b, a) for p in pset for b in slopes for a in (pi, tau)}
            weights = {b: rng.choice((-1, 0, 1)) for b in slopes}
            left = right = 0
            for p, q in product(pset, repeat=2):
                for u, v in product(range(1 << t), repeat=2):
                    left += sum(weights[b]*sign(p, u, reps[p, b, pi])*sign(q, v, reps[q, b, tau])
                                for b in slopes) ** 2
                for b, c in product(slopes, repeat=2):
                    if reps[p, b, pi] == reps[p, c, pi] and reps[q, b, tau] == reps[q, c, tau]:
                        right += weights[b]*weights[c]*(1 << (2*t))
            assert left == right
            nonzero_max = 0
            for b, c in product(slopes, repeat=2):
                if b == c:
                    continue
                core = mul(mul(mul(b, c), b ^ c), shift)
                pair_count = 1
                sizes = [max(0, axis(a, core).bit_length() - 1) for a in (pi, tau)]
                divisor_budget = max(sizes) // t
                for a in (pi, tau):
                    pair_count *= sum(reps[p, b, a] == reps[p, c, a] for p in pset)
                assert pair_count <= len(pset)*divisor_budget
                nonzero_max = max(nonzero_max, divisor_budget)
            assert left <= (1 << (2*t))*(len(slopes)*len(pset)**2+len(slopes)**2*len(pset)*nonzero_max)
            checked += 1
    return checked


def budgets_test():
    checked = 0
    for r in range(1, 7):
        for n in (20000*r, 20000*r+1, 27000*r+3, 100003*r):
            for B in sorted({0, n//20-1, n//20, (n+19)//20, (n-1000*r)//4, n//10}):
                for delta in (0, 1):
                    A = n - B - delta
                    d = (A + r)//2
                    for R in (0, 100*r):
                        mbox = A - d - R
                        if n <= 20*B and 4*B+1000*r <= n:
                            T = max((A+3)//4, B+160*r)
                            assert (mbox+1)//2 <= T and T+4*r <= mbox and d+B-T+4*r <= mbox
                            assert 2*d-A + 2*max(0,2*T-d) + 100*r <= B
                            checked += 1
                        if 20*B <= n:
                            T = A//8
                            assert 4*T <= A//2 and B+2*r < T and 2*T <= mbox
                            assert d+B-T+4*r <= mbox and T+4*r <= mbox
                            checked += 1
    return checked


if __name__ == "__main__":
    print("Local character and prefix checks:", fractions_test())
    print("Joint Frobenius image points across cases:", joint_test())
    print("Complete two-prime energy and collision scenarios:", residue_energy_test())
    print("Boundary bandwidth budgets:", budgets_test())
