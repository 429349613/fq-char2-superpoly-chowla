"""Enumerate actual prime-witness moments on binary monic slope boxes."""
from fractions import Fraction
from itertools import product

from verify_part42_large_sieve import axis, mul, primes, qr, sign


def check(A, B, t, moving):
    slopes = range(1 << B, 2 << B)
    weights = [(-1, 0, 1)[i % 3] for i, _ in enumerate(slopes)]
    axes, markers = primes(1), primes(t)
    q, L, P = 1 << t, 1 << B, len(markers)
    u = Fraction(P, q)
    d = (A + 1) // 2
    h = (1 << (A + B + 1)) + 7 if moving else 7
    assert (A + 1) % 2 == (0 if moving else 1)
    rows = [[[] for _ in slopes] for _ in axes]
    D = 0
    for b, c in product(slopes, repeat=2):
        if b != c:
            conductor = mul(mul(mul(b,c), b ^ c),h)
            D = max(D, *(max(0, axis(pi, conductor).bit_length()-1)//t for pi in axes))
    spectra = {}
    for pi, b, p in product(axes, slopes, markers):
        rhs = qr(axis(pi, mul(b, h)),p)[1]
        root = next(z for z in range(q) if qr(mul(b, z),p)[1] == rhs)
        spectra[pi,b,p] = [sign(p,v,root) for v in range(1,q)]
    max_z, l2_mixed, l2_pair, l1_pair = 0, Fraction(), Fraction(), Fraction()
    for a in range(1 << A, 2 << A):
        centered = []
        for j, pi in enumerate(axes):
            x = axis(pi,a)
            zlist = []
            for i,b in enumerate(slopes):
                w = mul(b,x) ^ axis(pi,mul(b,h))
                assert w == axis(pi,mul(b, mul(b,a) ^ h))
                assert w != 0
                z = sum(qr(w,p)[1] == 0 for p in markers)
                fourier = sum(spectra[pi,b,p][v-1]*sign(p,v,x)
                              for p in markers for v in range(1,q))
                assert q*z-P == fourier
                assert z <= 4
                rows[j][i].append(z)
                max_z = max(max_z,z)
                zlist.append(z-u)
            centered.append(zlist)
        x, y = centered
        mixed = sum(w*x[i]*y[i] for i,w in enumerate(weights))/L
        single = sum(w*(x[i]+y[i]) for i,w in enumerate(weights))/L
        pair_error = sum(w*((x[i]+u)*(y[i]+u)-u*u) for i,w in enumerate(weights))/L
        assert pair_error == mixed + u*single
        l2_mixed += mixed**2
        l2_pair += pair_error**2
        l1_pair += abs(pair_error)
    for j in range(len(axes)):
        for values in rows[j]:
            assert Fraction(sum(values),len(values)) == u
    M = Fraction(1 << (2*d+2*max(0,2*t-d)),1 << A)
    rhs = M*(Fraction(P**2,L)+P*D)/q**2
    l2_mixed /= 1 << A
    l2_pair /= 1 << A
    l1_pair /= 1 << A
    assert l2_mixed <= rhs
    assert l1_pair**2 <= l2_pair
    return (A,B,t,"moving" if moving else "fixed",max_z,u,l2_mixed,rhs,l1_pair,l2_pair)


if __name__ == "__main__":
    for params in ((6,2,3,False),(7,2,3,True),(8,3,4,False),(9,3,4,True)):
        print(*check(*params))
