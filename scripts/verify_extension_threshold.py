"""Check the field-independent cutoffs and both rounded degree schedules."""
from fractions import Fraction
from math import comb


def check(k: int, n: int) -> None:
    C = 1000 * (k+1)**2
    w = n // C
    r = 2*w + (n+1) % 2
    d = (n+r)//2
    m = n-d
    t = 10*(k+1)*w
    assert n+r == 2*d+1 and d+m == n and w < r < t
    assert r >= max(4, 2*(2*comb(k, 2)+2)) and t >= 4*k
    assert k*t <= min(d, m)
    assert n <= 2*C*w
    for B in (0, w//2, w):
        deg = [t+i for i in range(k)]
        R = 2+2*k*(w+2*B)
        assert sum(deg) <= m
        assert max(deg) <= n and min(deg) > max(2*r, w+2*B)
        assert 2*max(deg)+R <= m
        assert d+B+w+R <= m+min(deg)
        assert sum(deg)-min(deg)+w+R <= m
    for bins in {1 if k == 1 else k+1, k+1}:
        rate = Fraction(1, 4*C*8**bins)
        assert 2*rate*n*8**bins <= w
        for a in (1, 2, 3, 10, 100):
            assert (rate-rate/2)*n*a >= (rate-rate/2)*n
    N = 8*C*k
    J = n//N
    assert 2*N*J >= n
    assert (C+2)*k*J <= n and 4*k*J <= n


def main() -> None:
    total = 0
    for k in range(1, 65):
        C = 1000*(k+1)**2
        base = max(16*k, 4*(comb(k, 2)+k+2))
        for w in (base, base+1, 2*base+1, 10**8):
            for rem in (0, 1, C//2, C-2, C-1):
                check(k, w*C+rem)
                total += 1
        N = 64*C*8**(k+1)*k
        for a in (2, 3, 100, 999):
            for rem in (0, 1, N//2, N-1):
                n = a*N + rem
                J = n//N
                s = n-2*k*J
                assert n <= 2*N*J and 4*k*J <= n
                assert C*k*J <= s
                assert 2*k*J <= Fraction(s, 8*C*8**(k+1))
                assert Fraction(n, 2*N) <= J
                total += 1
    for k, denom in ((1, 74), (2, 4114)):
        bins = 1 if k == 1 else k+1
        assert 8*8**bins + 8*k + 2 == denom
        for n in range(200000, 200000+2*denom):
            w = (n-16)//denom
            assert Fraction(n, denom)-2 < w
            assert denom*w+4 <= n and (4*k+2)*w+2 <= 8**bins*w
            total += 1
    for i, (r, t, H, J, rate) in enumerate([
        (37000, 205000, 27000, 102000, 12500000),
        (22222, 111110, 6172, 54000, 97700),
        (15384, 76923, 2849, 37000, 8720),
        (11764, 58823, 1633, 28500, 848)
    ]):
        k = i+1
        bins = 1 if k == 1 else k+1
        achievable = min(Fraction(r, 2), Fraction(H, 2),
                         Fraction(t, 2*8**bins), Fraction(J, 8**bins))
        assert Fraction(rate, 1000) < achievable
        total += 1
    print("Uniform degree schedule checks passed:", total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
