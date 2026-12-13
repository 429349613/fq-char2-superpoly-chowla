"""Exact tests of a finite perturbation of Liouville over F2[T].

Run with py -3.14 -I -B verify_perturbation.py. All Gaussian coordinates
are integers. Visible cutoffs here test identities, not asymptotic decay.
"""
from collections import Counter
from fractions import Fraction as Fr
from functools import cache
from itertools import permutations
from math import comb, prod


def deg(f):
    return f.bit_length() - 1


def monics(n):
    return range(1 << n, 2 << n)


def mul(f, g):
    out = 0
    while f:
        if f & 1:
            out ^= g
        g <<= 1
        f >>= 1
    return out


def divide(f, g):
    q = 0
    assert g
    while deg(f) >= deg(g):
        bit = deg(f) - deg(g)
        q ^= 1 << bit
        f ^= g << bit
    return q, f


@cache
def factors(f):
    assert f > 0
    for d in range(1, deg(f) // 2 + 1):
        for p in monics(d):
            q, r = divide(f, p)
            if not r:
                return (p,) + factors(q)
    return () if f == 1 else (f,)


@cache
def primes(n):
    return tuple(p for p in monics(n) if factors(p) == (p,))


@cache
def profile(f):
    return tuple(Counter(factors(f)).items())


@cache
def divisors(f):
    divs = [1]
    for p, e in profile(f):
        block = divs[:]
        for _ in range(e):
            block = [mul(p, t) for t in block]
            divs += block
    return tuple(divs)


def tau(f):
    return prod(e + 1 for _, e in profile(f))


def lam(f):
    return (-1) ** len(factors(f))


def mu(f):
    return lam(f) if all(e == 1 for _, e in profile(f)) else 0


def square_degree(f):
    return sum(deg(p) * (e // 2) for p, e in profile(f))


ZERO, ONE = (0, 0), (1, 0)
ROOTS = (ONE, (0, 1), (-1, 0), (0, -1))


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1])


def scale(s, x):
    return (s * x[0], s * x[1])


def times(x, y):
    return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def conj(x):
    return (x[0], -x[1])


def norm2(x):
    return x[0]**2 + x[1]**2


def prime_power(p, j, b, kind):
    if j == 0:
        return ONE
    if j == 1 and deg(p) > b:
        return (-1, 0)
    if kind == 0:
        return ROOTS[(p + j*j + 2*j) % 4]
    if kind == 1:
        return ZERO if (j + p) % 3 == 0 else ROOTS[(p*j + 1) % 4]
    if kind == 2:
        return (-1, 0) if j == 1 else ZERO  # Mobius
    assert kind == 3
    return ((-1)**j, 0)  # Liouville


@cache
def nu(f, b, kind):
    out = ONE
    for p, j in profile(f):
        out = times(out, prime_power(p, j, b, kind))
    return out


def u(f, b, kind):
    return scale(lam(f), nu(f, b, kind))


@cache
def w(f, b, kind):
    out = ONE
    for p, j in profile(f):
        delta = scale((-1)**j, plus(prime_power(p, j, b, kind),
                                    prime_power(p, j-1, b, kind)))
        assert norm2(delta) <= 4
        if j == 1 and deg(p) > b:
            assert delta == ZERO
        out = times(out, delta)
    return out


@cache
def truncated(f, b, kind, D):
    main, tail_present = ZERO, False
    for e in divisors(f):
        coeff = w(e, b, kind)
        if deg(e) <= D:
            main = plus(main, coeff)
        elif coeff != ZERO:
            tail_present = True
    assert norm2(main) <= tau(f)**4
    if not tail_present:
        assert main == u(f, b, kind)
    return main, tail_present


def convolution_and_rankin():
    N = 11
    rows = powers = complex_values = failures_of_complete = 0
    tails = changed = cutoff_cases = 0
    for b in (1, 2, 3):
        for kind in range(4):
            support = [0]*(N+1)
            for f in range(1, 2 << N):
                rows += 1
                assert len(set(divisors(f))) == tau(f)
                if any(e >= 4 for _, e in profile(f)):
                    powers += 1
                expected, recovered = ZERO, ZERO
                for e in divisors(f):
                    q, r = divide(f, e)
                    assert not r
                    expected = plus(expected, scale(mu(e), u(q, b, kind)))
                    recovered = plus(recovered, w(e, b, kind))
                assert expected == w(f, b, kind)
                assert recovered == u(f, b, kind)
                assert norm2(w(f, b, kind)) <= 4**len(profile(f))
                if kind == 2:
                    assert nu(f, b, kind) == (mu(f), 0)
                if kind == 3:
                    assert nu(f, b, kind) == (lam(f), 0)
                support[deg(f)] += expected != ZERO
                complex_values += nu(f, b, kind)[1] != 0
                for p, j in profile(f):
                    if j >= 2:
                        failures_of_complete += nu(f, b, kind) != times(
                            nu(p, b, kind), nu(divide(f, p)[0], b, kind))

            # Multiply local support factors, truncated at total degree N.
            euler = [1] + [0]*N
            rankin = Fr(1)
            for r in range(1, N+1):
                for p in primes(r):
                    z = 1
                    nxt = euler[:]
                    local = Fr(1)
                    for j in range(1, N//r + 1):
                        z = mul(z, p)
                        if w(z, b, kind) == ZERO:
                            continue
                        a = r*j
                        for i in range(N+1-a):
                            nxt[i+a] += euler[i]
                        # Round 2^(a/(4b)) upwards to an integer power of 2.
                        local += Fr(1 << ((a+4*b-1)//(4*b)), 1 << a)
                    rankin *= local
                    euler = nxt
            assert support == euler
            for D in (1, 3, 5, 8, 10):
                cutoff_cases += 1
                bad = 0
                for f in monics(N):
                    t, event = truncated(f, b, kind, D)
                    bad += event
                    changed += t != u(f, b, kind)
                tails += bad
                union = sum(Fr(support[j], 1 << j) for j in range(D+1, N+1))
                assert Fr(bad, 1 << N) <= union
                # Check 2^(D/(4b)) * union <= rounded Euler product exactly.
                assert (1 << D) * union**(4*b) <= rankin**(4*b)
    assert powers and complex_values and failures_of_complete and changed
    print('Convolution rows, fourth/higher powers, non-real values, non-complete witnesses:',
          rows, powers, complex_values, failures_of_complete)
    print('Rankin cutoff cases, bad events, changed truncated values:', cutoff_cases, tails, changed)


def divisor_moments():
    tests = 0
    for n in range(12):
        for r in (1, 2, 4, 8, 12, 20, 36):
            J = 1 << r
            total = 0
            for f in monics(n):
                majorant = prod(comb(e+J-1, e) for _, e in profile(f))
                assert tau(f)**r <= majorant
                total += majorant
                tests += 1
            assert total == (1 << n)*comb(n+J-1, J-1)
    print('Divisor moment checks including tau^36:', tests)


@cache
def sieve_data(d, D):
    indices = []
    for ell in range(1, 2 << D):
        if mu(ell) and all(deg(p) > d for p in factors(ell)):
            indices.append((ell, prod((1 << deg(p))-1 for p in factors(ell))))
    return indices, sum(Fr(1, phi) for _, phi in indices)


@cache
def sieve(f, d, D):
    indices, G = sieve_data(d, D)
    a = Fr(0)
    for ell, phi in indices:
        vals = prod(1 - (1 << deg(p))*(divide(f,p)[1] == 0) for p in factors(ell))
        a += Fr(vals, phi)
    W = (a/G)**2
    assert W <= tau(f)**2
    return W


def walsh_inversion():
    cases = terms = 0
    for m, d, D in ((4,1,2), (5,1,3), (6,3,4), (7,3,4)):
        P = primes(d)[0]
        for h in (1, P, mul(P, P) if d < m else 1, (1 << (m+d))-1):
            for b, kind in ((1, 0), (2, 1)):
                def sign(r, x):
                    return 1-2*((r & x).bit_count() % 2)
                vals = [truncated(mul(P,A)^h, b, kind, D)[0] for A in monics(m)]
                hats = []
                for r in range(1 << m):
                    total = ZERO
                    for x, v in enumerate(vals):
                        total = plus(total, scale(sign(r,x), v))
                    hats.append(total)
                for x, v in enumerate(vals):
                    back = ZERO
                    for r, hat in enumerate(hats):
                        back = plus(back, scale(sign(r,x), hat))
                    assert back == scale(1 << m, v)
                    terms += 1
                # Gaussian l1 dominates the absolute value of each coefficient.
                bound = sum(4**j for j in range(D+1))
                assert sum(abs(a)+abs(bi) for a,bi in hats) <= (1 << m)*bound
                cases += 1
    print('Truncated Walsh inversion cases, recovered values:', cases, terms)


def simultaneous_replacement():
    rows = marginals = combined = bad_rows = large_squares = 0
    for D in range(1,6):
        for d in range(D+1):
            for f in monics(2*D):
                sieve(f,d,D)
                rows += 1
    for n, d, D in ((7,1,1), (8,3,3), (10,1,1), (11,1,2), (12,1,1)):
        shifts = (1,6)
        m = n-d
        ps = primes(d)
        # Marginal transfer over P, without postulating uniformity at fixed P.
        for h in shifts:
            hist = Counter(mul(P,A)^h for P in ps for A in monics(m))
            for y in monics(n):
                count = sum(deg(p)==d for p,_ in profile(y^h))
                assert hist[y] == count <= n
                marginals += 1
        for P,Q in permutations(ps,2):
            if any(mul(Q,h) == mul(P,j) for h in shifts for j in shifts):
                continue
            sqerr, count, errsum, upper = 0, 0, (0,0), 0
            for A in monics(m):
                W = sieve(A,d,D)
                true, approx = ONE, ONE
                bad = False
                B = tau(A)**2
                for U in (P,Q):
                    for i,h in enumerate(shifts):
                        Y = mul(U,A)^h
                        t,event = truncated(Y,1+i,i,D)
                        hu, rem = divide(h,U)
                        L = mul(U,Y) if rem else A^hu
                        assert square_degree(L) <= square_degree(Y)
                        removed = square_degree(L) > 4*D
                        large_squares += removed
                        bad |= event or square_degree(Y) > 4*D
                        short = 0 if removed else -lam(L)
                        assert short == 0 or short == lam(Y)
                        x, z = nu(Y,1+i,i), scale(short,t)
                        if U == Q:
                            x,z = conj(x),conj(z)
                        true,approx = times(true,x),times(approx,z)
                        B *= tau(Y)**2
                diff = plus(true,scale(-1,approx))
                assert bad or diff == ZERO
                count += bad
                sqerr += W*W*norm2(diff)
                errsum = plus(errsum,scale(W,diff))
                upper += 4*B**2
                combined += 1
            assert norm2(errsum) <= count*sqerr <= count*upper
            bad_rows += count
    assert large_squares and bad_rows
    print('Sieve W <= tau^2 rows, marginal identities:', rows, marginals)
    print('Two-shift off-diagonal rows, joint bad events, large squares:', combined,bad_rows,large_squares)


def constants():
    for k in range(1,101):
        r = 2*k
        sigma = Fr(1,4*2000*(r+1)**2*8**(r+1))
        delta = sigma/(128*(k+1))
        low = 1-delta*(1+8*r)
        assert low >= Fr(1,2)
        assert delta*(1+4*r)*1000*(r+1)**2 <= low
        assert sigma*low - (6*r+2)*delta >= 2*delta
        # The note separates the lambda and the multiplicative cutoff.
        delta = sigma/(256*(k+1)**2)
        B = 8*(k+1)*delta
        s = 1-delta-2*r*B
        assert s >= Fr(1,2)
        assert (delta+r*B)*1000*(r+1)**2 <= s
        assert (r+1)*B <= sigma/2
        assert (2+2*r)*delta-B <= -2*delta
        assert -(1-delta)/2 + delta <= -B
    print('Rational budgets (separate and simultaneous cutoffs), k = 1..100: passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    convolution_and_rankin()
    divisor_moments()
    walsh_inversion()
    simultaneous_replacement()
    constants()
    print('Finite F2 checks only. No asymptotic bound is tested here.')
