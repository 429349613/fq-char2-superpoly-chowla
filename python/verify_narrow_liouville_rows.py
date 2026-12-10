"""Check the primitive Liouville-head transfer for two binary polynomial rows."""

from functools import cache
from itertools import combinations
from verify_affine_slope_masks import gcd
from verify_walsh_square_divisors import divmod2, lam, mult, mu


@cache
def head(f, j):
    if f == 0:
        return 0
    total = 0
    for d in range(1, 1 << (j + 1)):
        q, rem = divmod2(f, mult(d, d))
        if rem == 0:
            total += mu(q)
    assert total in (0, lam(f))
    return total


def check():
    samples = pairs = stripped = upper = 0
    for n, k in ((5, 1), (6, 2), (7, 2), (8, 2)):
        slopes = range(1 << k, 2 << k)
        shifts = (1, 2, 3, 6, (1 << (n + k + 1)) ^ 6)
        for p, q in combinations(slopes, 2):
            for h in shifts:
                primitive_rows = []
                for b in (p, q):
                    g = gcd(b, h)
                    e, br = divmod2(b, g)
                    z, zr = divmod2(h, g)
                    assert br == zr == 0 and gcd(e, z) == 1
                    primitive_rows.append((g, e, z))
                stripped += any(g != 1 for g, _, _ in primitive_rows)
                upper += h.bit_length() - 1 == n + k + 1
                for j in range(4):
                    full_mean = head_mean = genuine_tail = 0
                    for a in range(1 << n, 2 << n):
                        full = lam(mult(p, a) ^ h) * lam(mult(q, a) ^ h)
                        reduced = 1
                        for g, e, z in primitive_rows:
                            reduced *= lam(g) * head(mult(e, a) ^ z, j)
                        genuine_tail += abs(full - reduced)
                        full_mean += full
                        head_mean += reduced
                        samples += 1
                    assert abs(full_mean) <= abs(head_mean) + genuine_tail
                    max_half_degree = (n + k + 1) // 2
                    assert genuine_tail <= 8 * ((1 << (n - j)) + (1 << max_half_degree))
                    pairs += 1
    print(f"{samples} pointwise products, {pairs} full monic averages, "
          f"{stripped} nonprimitive slope/shift pairs and {upper} upper targets")


if __name__ == "__main__":
    check()
