"""Finite checks of the floor comparison, telescoping bound and paired counts."""
from math import isqrt, pi, sqrt

def verify():
    for n in range(1, 150):
        for m in (n, n + 1, 2*n, n*n + 5):
            for d in range(1, isqrt(m)+3):
                a = abs((n//(d*d))*m - (m//(d*d))*n)
                assert a <= m and a*d*d <= n*m
                r = sqrt(n)
                assert a*(r+d-1)*(r+d) <= 4*n*m
    stop = 200000
    good = bytearray([1]) * (stop+1)
    good[0] = 0
    for d in range(2, isqrt(stop)+1):
        good[d*d::d*d] = bytes(stop//(d*d))
    cnt = [0]
    hits = 0
    for n in range(1,stop+1):
        cnt.append(cnt[-1]+good[n])
        hits += int(n==4 or (n%4 in (1,2) and good[n//4]))
        assert abs(cnt[n]-(6/pi**2)*n) <= 4*sqrt(n)
        assert hits == int(n>=4)+cnt[(n-1)//4]+cnt[max(0,n-2)//4]
        assert abs(hits-(3/pi**2)*n) <= 12*sqrt(n)
    print("Verified the floor bounds and all paired counts through",stop)

if __name__ == "__main__":
    verify()
