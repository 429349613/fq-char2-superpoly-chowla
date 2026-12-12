"""Exact checks for affine Walsh restriction on additive binary groups."""

from itertools import combinations, product


def divmod_binary(a, b):
    quotient = 0
    while a.bit_length() >= b.bit_length():
        bit = a.bit_length() - b.bit_length()
        quotient ^= 1 << bit
        a ^= b << bit
    return quotient, a


def arithmetic(f):
    """Trial division in F_2[T], increasing the divisor at each step."""
    mu = liouville = 1
    for p in range(2, f + 1):
        if f == 1:
            break
        exponent = 0
        while True:
            quotient, residue = divmod_binary(f, p)
            if residue:
                break
            f = quotient
            exponent += 1
            liouville *= -1
        if exponent > 1:
            mu = 0
    return mu * liouville, liouville


def subspaces(size):
    # Breadth first search, adding one new generator at a time.
    known = {frozenset({0})}
    frontier = list(known)
    while frontier:
        space = frontier.pop()
        yield sorted(space)
        for v in range(1, size):
            if v not in space:
                larger = space.union(u ^ v for u in space)
                if larger not in known:
                    known.add(larger)
                    frontier.append(larger)


def check(n):
    size = 1 << n
    elements = range(size)
    signs = [[(-1) ** ((x & y).bit_count()) for x in elements] for y in elements]
    spaces = list(subspaces(size))
    assert len(spaces) == [1, 2, 5, 16, 67][n]
    # Group all extensions by their restriction, and check the exact index.
    classes = []
    for h in spaces:
        data = {}
        for y in elements:
            data.setdefault(tuple(signs[y][x] for x in h), []).append(y)
        assert len(data) == len(h)
        for xi, extensions in data.items():
            assert len(extensions) * len(h) == size
            classes.append((h, xi, extensions))
    values = [arithmetic(size + x) for x in elements]
    samples = [tuple(int(i == 0) for i in elements)]
    for order in (1, 2):
        for shifts in combinations(elements, order):
            for column in (0, 1):
                samples.append(tuple(
                    values[x ^ shifts[0]][column]
                    * (values[x ^ shifts[1]][column] if order == 2 else 1)
                    for x in elements
                ))
    count = 0
    for f in set(samples):
        spectrum = [sum(f[x] * y[x] for x in elements) for y in signs]
        peak = max(map(abs, spectrum))
        for a, (h, xi, extensions) in product(elements, classes):
            direct = sum(s * f[a ^ x] for s, x in zip(xi, h))
            expanded = sum(signs[y][a] * spectrum[y] for y in extensions)
            assert direct * size == expanded * len(h)
            assert abs(direct) <= peak
            count += 1
    return count



def cubes(n):
    """Check the unnormalized cube and low-degree phase inequalities."""
    size = 1 << n
    values = [arithmetic(size + x) for x in range(size)]
    total = 0
    for s in range(1, 4):
        monomials = [m for m in range(size) if m.bit_count() < s]
        phases = {tuple(1 for _ in range(size))}
        for m in monomials:
            phases |= {tuple(-v if (i & m) == m else v for i, v in enumerate(p)) for p in phases}
        for column in (0, 1):
            for shifts in [(0,), (0, 1)]:
                def value(x):
                    y = 1
                    for h in shifts:
                        y *= values[x ^ h][column]
                    return y

                f = tuple(map(value, range(size)))
                cube = collisions = 0
                for directions in product(range(size), repeat=s):
                    vertices = [0]
                    for u in directions:
                        vertices += [v ^ u for v in vertices]
                    rows = [v ^ h for v in vertices for h in shifts]
                    collisions += len(set(rows)) != len(rows)
                    for x in range(size):
                        y = z = 1
                        for v in vertices:
                            y *= f[x ^ v]
                        for row in rows:
                            z *= values[x ^ row][column]
                        assert y == z
                        cube += y
                assert collisions * size <= len(shifts) ** 2 * (2**s) * size**s
                for phase in phases:
                    corr = sum(x * y for x, y in zip(f, phase))
                    assert abs(corr) ** (2**s) * size ** (s + 1) <= cube * size ** (2**s)
                    total += 1
    return total

if __name__ == "__main__":
    total = sum(check(n) for n in range(5))
    print(f"Affine Walsh restriction: {total} exact checks passed.")

    print(sum(cubes(n) for n in (1, 2, 3)), "cube and phase checks passed.")
