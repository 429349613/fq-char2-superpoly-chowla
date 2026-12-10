"""Binary polynomial Walsh and square-divisor transfer checks with exact integers."""

from functools import cache


def mult(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def divmod2(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length() - b.bit_length()
        a ^= b << j
        q ^= 1 << j
    return q, a


@cache
def factors(f):
    if f in (0, 1):
        return ()
    for p in range(2, 1 << ((f.bit_length() - 1) // 2 + 1)):
        q, r = divmod2(f, p)
        if not r:
            return (p, *factors(q))
    return (f,)


def mu(f):
    fs = factors(f)
    return (-1) ** len(fs) if f and len(fs) == len(set(fs)) else 0


def lam(f):
    return (-1) ** len(factors(f)) if f else 0


def fwht(xs):
    a = xs.copy()
    s = 1
    while s < len(a):
        for i in range(0, len(a), 2*s):
            for j in range(i, i+s):
                a[j], a[j+s] = a[j]+a[j+s], a[j]-a[j+s]
        s *= 2
    return a


def check(n):
    m = 1 << n
    rhs = [0]*m
    for d in range(1, 1 << (n//2+1)):
        d2 = mult(d,d)
        k = n-2*(d.bit_length()-1)
        for g in range(1 << k, 1 << (k+1)):
            rhs[mult(d2,g)^m] += mu(g)
    lhs = [lam(m ^ x) for x in range(m)]
    assert lhs == rhs
    assert fwht(lhs) == fwht(rhs)
    assert sum(lhs) == (-1)**(n%2) * (1 << ((n+1)//2))
    return len(lhs)


if __name__ == "__main__":
    count = sum(check(n) for n in range(13))
    print(f"{count} monic binary polynomials, {count} Walsh coefficients, 13 untwisted sums")
