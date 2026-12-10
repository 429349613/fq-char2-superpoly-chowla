"""Enclose the proposed binary squarefree Euler factor for shift one.

This check evaluates the product, independently of the prime-progressions
estimate required to identify it with an asymptotic density.
"""

from fractions import Fraction


def enclose_binary_product(top, places):
    scale = 10**places

    def multiply(a, b):
        return (a[0] * b[0] // scale,
                (a[1] * b[1] + scale - 1) // scale)

    counts = [0]
    interval = scale, scale
    for degree in range(1, top + 1):
        norm = 2**degree
        remainder = norm - sum(k * counts[k] for k in range(1, degree)
                               if degree % k == 0)
        count, rem = divmod(remainder, degree)
        assert rem == 0
        counts.append(count)
        phi = norm * (norm - 1)
        numerator = scale * (phi - 1)
        factor = numerator // phi, (numerator + phi - 1) // phi
        while count:
            if count & 1:
                interval = multiply(interval, factor)
            factor = multiply(factor, factor)
            count //= 2

    # I_2(d) <= 2^d/d and 2^d-1 >= 2^(d-1). The union bound gives
    # 1 - product_{d>top} >= 0 and <= 2*2^(-top)/(top+1).
    missing = Fraction(2, (top+1) * 2**top)
    return Fraction(interval[0], scale) * (1-missing), Fraction(interval[1], scale)


if __name__ == "__main__":
    lower, upper = enclose_binary_product(64, 64)
    lo = Fraction("0.21607925088200704845")
    hi = Fraction("0.21607925088200704847")
    assert lo < lower <= upper < hi
    print("Euler product for q=2 and h=1 lies strictly between")
    print("0.21607925088200704845 and 0.21607925088200704847.")
