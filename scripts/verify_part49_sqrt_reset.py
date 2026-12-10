"""Check the integer endpoints of the fast sieve against the square-root Type II gap."""

from decimal import Decimal, ROUND_CEILING, localcontext
from math import isqrt


def floor_log(base, value):
    degree = 0
    while value >= base:
        degree += 1
        value //= base
    return degree


def verify(n, q):
    root = isqrt(n)
    upper = (n - root - 3) // 3
    gap = n - 3 * upper
    assert root <= gap <= root + 5
    assert (gap + 1) ** 2 <= 4 * n
    short = floor_log(q, n**20)
    assert q**short <= n**20 < q ** (short + 1)
    for degree in (short, (short + upper) // 2, upper):
        if short <= degree <= upper:
            assert 3 * degree + root <= n
            assert degree + 1 >= short + 1




def verify_mark(n, q, shift_degree):
    cutoff = floor_log(q, n**20)
    exponent = floor_log(q, n**12)
    margin = exponent + int(q**exponent != n**12)
    with localcontext() as ctx:
        ctx.prec = 60
        logn = Decimal(n).ln()
        loglogn = logn.ln()
        depth = int((7*logn/loglogn).to_integral_value(rounding=ROUND_CEILING))
        rate = logn**2/loglogn/n
        constant = 172/Decimal(q).ln() + shift_degree + 2
        budget = cutoff * depth
        top = n//2 - (budget + margin + shift_degree + 1)
        rough = (n - isqrt(n) - 3)//3
        assert cutoff <= rough <= top
        assert 2*margin <= rough and 2*top < n < 3*(top+1)
        assert budget + margin + shift_degree + top <= n//2 and 200*budget <= n
        assert Decimal(n//2-top)/n <= constant*rate

def main():
    small = range(36, 400)
    large = [10**k + delta for k in (3, 4, 6, 8, 12, 20)
             for delta in (-1, 0, 1, 2)]
    sizes = list(small) + large
    for n in sizes:
        for q in (2, 4, 8, 16, 32, 256):
            verify(n, q)
    marks = [(n, q, degree) for n in large if n >= 10**8
             for q in (2, 4, 8, 16, 32, 256) for degree in (0, 1, 12)]
    for n, q, degree in marks:
        verify_mark(n, q, degree)
    print(f"Verified {len(sizes) * 6} cutoff schedules and {len(marks)} marked windows.")


if __name__ == "__main__":
    main()
