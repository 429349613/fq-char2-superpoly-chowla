"""Exact finite tests for a real, completely multiplicative lower witness.

An integer encodes a polynomial over F_2, with bit j the coefficient of T^j.
The cutoff J=1 exercises the algebra of the construction on small degrees.
It does not test the asymptotic size of the large-square tail.
"""

from array import array
from collections import Counter
from math import prod

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')


def monics(n):
    return range(1 << n, 2 << n)


def degree(f):
    return f.bit_length() - 1


def mul(f, g):
    result = 0
    while g:
        if g & 1:
            result ^= f
        f <<= 1
        g >>= 1
    return result


def square(f):
    return mul(f, f)


def divide(f, modulus):
    assert modulus
    q = 0
    while degree(f) >= degree(modulus):
        k = degree(f) - degree(modulus)
        q ^= 1 << k
        f ^= modulus << k
    return q, f


def rem(f, modulus):
    return divide(f, modulus)[1]


def sign(mask):
    return -1 if mask.bit_count() & 1 else 1


J = 1
SMALL = (2, 3)  # T and T+1
Q = mul(square(2), square(3))
L = degree(Q)
MAX_N = 18
LIMIT = 2 << MAX_N


def arithmetic():
    """Independent smallest-factor sieve, with multiplicities retained."""
    least = array("I", [0]) * LIMIT
    rest = array("I", [0]) * LIMIT
    for p in range(2, 2 << (MAX_N // 2)):
        if least[p]:
            continue
        for b in range(1, 2 << (MAX_N - degree(p))):
            f = mul(b, p)
            if not least[f]:
                least[f], rest[f] = p, b
    mu = array("b", [0]) * LIMIT
    lam = array("b", [0]) * LIMIT
    low = array("I", [0]) * LIMIT
    mu[1] = lam[1] = 1
    primes = [[] for _ in range(MAX_N + 1)]
    low_bits = {}
    for f in range(2, LIMIT):
        if not least[f]:
            least[f], rest[f] = f, 1
        p, b = least[f], rest[f]
        if p == f:
            primes[degree(f)].append(f)
            if degree(f) <= L:
                low_bits[f] = 1 << len(low_bits)
        lam[f] = -lam[b]
        mu[f] = 0 if least[b] == p else -mu[b]
        low[f] = low[b] ^ low_bits.get(p, 0)
    for n in range(1, MAX_N + 1):
        assert sum(d * len(primes[d]) for d in range(1, n + 1) if n % d == 0) == 1 << n
        assert sum(abs(mu[f]) for f in monics(n)) == (2 if n == 1 else 1 << (n - 1))
    return least, rest, mu, lam, low, primes, low_bits


least, rest, mu, lam, low, primes, low_bits = arithmetic()
CONFIGS = 1 << len(low_bits)


def local(mobius):
    """Return H and the exact number of allowed small classes of squarefree A."""
    # All cases below have fewer than 15 mu rows, so no prime of degree
    # at least 2 can be forced, or have all its residue classes excluded.
    assert len(mobius) < 15
    h, count = 1, 1
    for r in SMALL:
        bad = {rem(u, square(r)) for u in mobius}
        if len(bad) == 4:
            return None, 0
        if bad == {1, 2, 3}:
            h = mul(h, r)
            count *= 3
        else:
            count *= 4 - len(bad | {0})
    return h, count


def walsh(values):
    """Evaluate the parity polynomial at every low-prime sign assignment."""
    data = list(values)
    width = 1
    while width < len(data):
        for start in range(0, len(data), 2 * width):
            for j in range(start, start + width):
                a, b = data[j], data[j + width]
                data[j], data[j + width] = a + b, a - b
        width *= 2
    return data


def character_mask(n):
    return (1 << (n - 1)) | 0b10101


def value(f, mobius, liouville, mask):
    return (sign(f & mask) * prod(mu[f ^ h] for h in mobius)
            * prod(lam[f ^ h] for h in liouville))


def check_case(n, mobius, liouville, expected_h):
    """Take the exact coefficient of epsilon times the sign monomial for A."""
    shifts = mobius + liouville
    assert len(set(shifts)) == len(shifts) and all(0 < h < 1 << n for h in shifts)
    h, local_count = local(mobius)
    assert h == expected_h and local_count > 0
    h2 = square(h)
    m = n - L - degree(h2)
    assert L < m < n and n - degree(h2) < 2 * m
    mask = character_mask(n)
    base = [0] * CONFIGS
    marked = []
    total = 0
    for f in monics(n):
        y = value(f, mobius, liouville, mask)
        if not y:
            continue
        total += 1
        assert rem(f, h2) == 0
        # Compute the coefficient index from the actual factors of f.
        b, p = f, 0
        while b != 1:
            if degree(least[b]) == m:
                assert not p
                p = least[b]
            b = rest[b]
        if p:
            marked.append((f, p, y))
        else:
            base[low[f]] += y
    base_values = walsh(base)
    squarefree = [a for a in monics(L) if mu[a]]
    targets = {a: {} for a in squarefree}
    for p in primes[m]:
        good_classes = 0
        for a in monics(L):
            f = mul(mul(h2, a), p)
            assert degree(f) == n
            if all(rem(a, square(r)) and all(rem(f ^ u, square(r)) for u in mobius)
                   for r in SMALL):
                good_classes += 1
            if mu[a]:
                targets[a][p] = value(f, mobius, liouville, mask)
        assert good_classes == local_count
    best = None
    for a, signs in targets.items():
        # At degree m choose g(p)=epsilon times the target sign, giving zeros
        # an arbitrary unit sign. All other high-prime signs are fixed to +1.
        expected = sum(abs(y) for y in signs.values())
        raw = [0] * CONFIGS
        picked = set()
        for f, p, y in marked:
            raw[low[f]] += (signs[p] or 1) * y
            if low[f] == low[a]:
                assert f == mul(mul(h2, a), p)
                picked.add(p)
        assert picked == {p for p, y in signs.items() if y}
        high = walsh(raw)
        extraction = 0
        for x in range(CONFIGS):
            for eps in (-1, 1):
                full_sum = base_values[x] + eps * high[x]
                extraction += eps * sign(x & low[a]) * full_sum
        assert extraction == 2 * CONFIGS * expected
        assert max(map(abs, high)) >= expected
        if best is None or expected > best[0]:
            best = expected, a, signs, high
    count, a, signs, high = best
    assert count > 0
    print(f"n={n} H={h} L={L} m={m} mu={mobius} lambda={liouville} "
          f"local={local_count}/16 supported={total} marked={len(marked)} "
          f"best_A={a} selected={count}/{len(primes[m])}")
    return n, m, mobius, liouville, count, signs, high


def check_shared_assignment(cases):
    """Construct one actual sign function on all primes through MAX_N."""
    assert all(a[0] < b[1] for a, b in zip(cases, cases[1:]))
    eligible = [x for x in range(CONFIGS) if all(abs(t[-1][x]) >= t[4] for t in cases)]
    assert eligible
    x = eligible[0]
    g = array("b", [1]) * LIMIT
    for p, bit in low_bits.items():
        g[p] = sign(x & bit)
    frozen = 1
    results = []
    for n, m, mobius, liouville, count, signs, high in cases:
        assert degree(frozen) < m
        for p in primes[m]:
            g[p] = signs[p] or 1
        for f in range(frozen + 1, 2 << n):
            if least[f] != f:
                g[f] = g[least[f]] * g[rest[f]]
        mask = character_mask(n)
        before = sum(g[f] * value(f, mobius, liouville, mask) for f in monics(n))
        unmarked = before - high[x]
        eps = 1 if unmarked * high[x] >= 0 else -1
        if eps < 0:
            for p in primes[m]:
                g[p] = -g[p]
            for f in range(frozen + 1, 2 << n):
                if least[f] != f:
                    g[f] = g[least[f]] * g[rest[f]]
        result = unmarked + eps * high[x]
        assert abs(result) >= count
        results.append(result)
        frozen = (2 << n) - 1
    for case, result in zip(cases, results):
        n, _, mobius, liouville = case[:4]
        assert sum(g[f] * value(f, mobius, liouville, character_mask(n))
                   for f in monics(n)) == result
    assert all(abs(g[f]) == 1 and g[f] == g[least[f]] * g[rest[f]]
               for f in range(2, frozen + 1))
    print(f"shared low assignments={len(eligible)}/{CONFIGS} selected={x} "
          f"degrees={[t[0] for t in cases]} final signed sums={results}")


def check_exceptions():
    # Two distinct obstructions: full residue coverage, and insufficient degree.
    blocked = (1, 2, 3, 4)
    assert local(blocked) == (None, 0)
    for n in range(3, 13):
        assert not any(all(mu[f ^ u] for u in blocked) for f in monics(n))
    for n, rows in [(2, (1, 2)), (3, (2, 3)), (4, (1, 2, 3)), (5, (1, 2, 3))]:
        assert local(rows)[1] > 0
        assert not any(all(mu[f ^ u] for u in rows) for f in monics(n))
    print("Complete local obstruction for mu=(1,2,3,4) at n=3..12")
    print("Local tests pass with empty support at n=2,3,4,5 including cubic mu=(2,3)")
    # A projection at a non-squarefree mark can admit several distinct cofactors.
    collision = [a for a in monics(L) if low[a] == low[16]]
    assert collision == [16, 17, 20, 21]
    print("Repeated-factor marks with the same parity vector", collision)


def check_shifts():
    counts = []
    for n in range(9, 13):
        m = n - L
        pairs = [mul(a, p) for a in monics(L) for p in primes[m]]
        assert Counter(rem(f, Q) for f in pairs) == Counter({r: len(primes[m]) for r in range(16)})
        minimum = min(sum(abs(mu[f ^ h]) for f in pairs) for h in range(1, 1 << n))
        # Both unit residues mod T^2 are forbidden here. Plain prime support fails.
        assert not any(mu[p ^ 1] * mu[p ^ 3] for p in primes[n])
        dual = sum(abs(mu[f ^ 1] * mu[f ^ 3]) for f in pairs)
        assert minimum and dual
        counts.append((n, minimum, len(pairs), dual))
    print("Single shifts with unrestricted A (n,min good,total,good for (1,3))", counts)


if __name__ == "__main__":
    print("F2[T], integer bit encoding, exact integer calculations, J=1, Q=20")
    check_exceptions()
    check_shifts()
    a = check_case(9, (1, 3), (6,), 1)
    check_case(10, (513,), (), 1)
    check_case(11, (1, 2, 7), (6,), 2)
    check_case(13, (1, 2, 3), (6,), 6)
    check_case(14, (), (1, 3, 6), 1)
    b = check_case(18, (1, 2, 7), (6,), 2)
    check_shared_assignment([a, b])
    print("PASS. These checks cover finite identities only.")
