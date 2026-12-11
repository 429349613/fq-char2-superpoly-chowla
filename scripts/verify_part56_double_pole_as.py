#!/usr/bin/env python3
"""Exact finite-field sweep of S=Σ_base (-1)^Tr(a/x+b/(x+h)+c*x).

No floating point and no curve-point theorem is used by the checker.
The smooth model has one point above each actual simple pole.
"""
from argparse import ArgumentParser
from random import Random

# Polynomial-basis moduli for degrees 1..8. Invertibility of all
# nonzero elements is checked during Field construction.
MOD = (0, 0x3, 0x7, 0xB, 0x13, 0x25, 0x43, 0x83, 0x11B)


class Field:
    def __init__(self, m):
        self.q = q = 1 << m
        self.mul = table = [
            [self.multiply(a, b, q, MOD[m]) for b in range(q)] for a in range(q)
        ]
        self.inverse = [0] + [table[a].index(1) for a in range(1, q)]
        self.trace = []
        for a in range(q):
            t, x = 0, a
            for _ in range(m):
                t ^= x
                x = table[x][x]
            assert x == a and t in (0, 1)
            self.trace.append(t)
        self.dual = [
            sum(self.trace[table[c][1 << i]] << i for i in range(m)) for c in range(q)
        ]
        assert sorted(self.dual) == list(range(q))
        self.as_count = [0] * q
        for y in range(q):
            self.as_count[table[y][y] ^ y] += 1
        assert all(self.as_count[a] == 2 * (1 - self.trace[a]) for a in range(q))

    @staticmethod
    def multiply(a, b, q, mod):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            if a & q:
                a ^= mod
            b >>= 1
        return out

    def direct(self, a, b, c, h):
        """Literal smooth point tally, independent of Walsh/symmetry loops."""
        assert h != 0
        q, mul, inv = self.q, self.mul, self.inverse
        n = 1 if c else 2  # above infinity
        finite_sum = 0
        for x in range(q):
            z = x ^ h
            if (x == 0 and a) or (z == 0 and b):
                n += 1  # actual simple pole
                continue
            value = mul[a][inv[x]] ^ mul[b][inv[z]] ^ mul[c][x]
            n += self.as_count[value]
            finite_sum += 1 - 2 * self.trace[value]
        return finite_sum, n - (q + 1)


def fwht(row):
    step = 1
    while step < len(row):
        for pos in range(0, len(row), 2 * step):
            for i in range(pos, pos + step):
                x, y = row[i], row[i + step]
                row[i], row[i + step] = x + y, x - y
        step *= 2


def sweep(m, samples=64):
    f = Field(m)
    q, mul, inv, tr = f.q, f.mul, f.inverse, f.trace
    # At x=0 or 1 an actual simple pole is represented by a zero weight.
    # If the respective coefficient is zero its contribution is kept.
    s0 = [
        [0 if a and x == 0 else 1 - 2 * tr[mul[a][inv[x]]] for x in range(q)]
        for a in range(q)
    ]
    s1 = [[row[x ^ 1] for x in range(q)] for row in s0]
    # Diagonal decomposition check using independent one-pole transforms.
    kl = [row.copy() for row in s0]
    for row in kl:
        row[0] = 0  # Kloosterman always excludes t=0
        fwht(row)
    first_as_root = {mul[d][d] ^ d: d for d in range(q)}
    count = [0] * 4
    peaks = [(-1, None)] * 4
    finite_peaks = [0] * 4
    g2_peaks = [(-1, None), (-1, None)]  # separate a=b and a!=b
    g2_distinct = (-1, None)
    eq_count = [0] * 4
    rng = Random(0x56A500 + m)
    checks = 0
    for a in range(q):
        for b in range(a, q):
            weights = [u * v for u, v in zip(s0[a], s1[b])]
            fwht(weights)
            for c, k in enumerate(f.dual):
                poles = bool(a) + bool(b) + bool(c)
                multiplicity = 1 + (a != b)
                s = weights[k]
                if a == b and a:
                    if tr[c]:
                        assert s == 0
                    else:
                        d = first_as_root[mul[c][c]]
                        assert s == kl[a][f.dual[d]] + kl[a][f.dual[d ^ 1]]
                # The swap x↦x+1 adds the constant c. When c=0 the
                # infinity correction is nonzero but the swap sign is +1.
                if c == 0:
                    e = s + 1
                else:
                    e = s
                count[poles] += multiplicity
                finite_peaks[poles] = max(finite_peaks[poles], abs(s))
                if abs(e) > peaks[poles][0]:
                    peaks[poles] = (abs(e), (a, b, c, s, e))
                if poles == 3:
                    diagonal = int(a == b)
                    if abs(e) > g2_peaks[diagonal][0]:
                        g2_peaks[diagonal] = (abs(e), (a, b, c, e))
                    if a != b and a != c and b != c and abs(e) > g2_distinct[0]:
                        g2_distinct = (abs(e), (a, b, c, e))
                if not poles:
                    assert e == q + 1  # disconnected y²+y=0
                else:
                    # g = sum(simple pole contributions)/2 - 1 = poles−1.
                    rhs = 4 * (poles - 1) ** 2 * q
                    assert e * e <= rhs, (m, a, b, c, s, e, rhs)
                    eq_count[poles] += multiplicity * (e * e == rhs)
                if m <= 4 or rng.randrange(max(1, q**3 // samples)) == 0:
                    assert f.direct(a, b, c, 1) == (s, e)
                    assert f.direct(b, a, c, 1) == ((-1 if tr[c] else 1)*s,
                                                      (-1 if tr[c] else 1)*e)
                    h = rng.randrange(1, q)
                    assert f.direct(mul[a][h], mul[b][h], mul[c][inv[h]], h) == (s, e)
                    checks += 3
    assert sum(count) == q**3
    print(f"q={q:3d} tuples={q**3:8d} checks={checks:6d} disconnected={count[0]}")
    print(f"  genus-two off-diagonal={g2_peaks[0]} diagonal={g2_peaks[1]} all-distinct={g2_distinct}")
    for p in range(1, 4):
        k, witness = peaks[p]
        ratio = f"{k*k}/{4*(p-1)**2*q}" if p > 1 else "0 (genus zero)"
        print(f"  g={p-1} n={count[p]:8d} max|finite S|={finite_peaks[p]:2d}"
              f" max|#E-(q+1)|={k:2d} squared/sharp^2={ratio}"
              f" equality-tuples={eq_count[p]} witness={witness}")


if __name__ == "__main__":
    args = ArgumentParser()
    args.add_argument("--max-m", type=int, choices=range(1, 9), default=7)
    a = args.parse_args()
    for m in range(1, a.max_m + 1):
        sweep(m)