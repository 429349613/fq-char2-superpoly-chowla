#!/usr/bin/env python3
"""Exact binary rough shifted-prime diagnostics, not an asymptotic test.

Bit i is the coefficient of T^i. The quotient deletes all powers of the
binary linears; their exponents and original signs are recorded separately.
"""
import json
import math
from collections import Counter


def mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        b >>= 1
    return out


def divrem(x, d):
    out = 0
    while x.bit_length() >= d.bit_length():
        j = x.bit_length() - d.bit_length()
        out ^= 1 << j
        x ^= d << j
    return out, x


def setup(max_degree):
    L = 1 << (max_degree + 1)
    spf = [0] * L
    mu = [0] * L
    lam = [0] * L
    mu[1] = lam[1] = 1
    primes = []
    for f in range(2, L):
        if spf[f] == 0:
            spf[f] = f
            primes.append(f)
            mu[f] = lam[f] = -1
        for p in primes:
            if p > spf[f] or p.bit_length() + f.bit_length() - 2 > max_degree:
                break
            fp = mul(f, p)
            assert spf[fp] == 0
            spf[fp] = p
            lam[fp] = -lam[f]
            mu[fp] = 0 if p == spf[f] else -mu[f]
    return primes, spf, mu, lam


def factors(f, spf):
    while f != 1:
        p = spf[f]
        f, r = divrem(f, p)
        assert not r
        yield p


def fixed_trim(f):
    a = b = 0
    while f and not (f & 1):
        f >>= 1
        a += 1
    q, r = divrem(f, 3)
    while not r:
        f, b = q, b + 1
        q, r = divrem(f, 3)
    return a, b, f


def row(n, h, sp, P, mu, lam, cutoff):
    data = Counter()
    vals = Counter()
    for p in P:
        f = p ^ h
        ds = list(factors(f, sp))
        assert lam[f] == (-1) ** len(ds)
        assert mu[f] == (lam[f] if len(set(ds)) == len(ds) else 0)
        # Exclude precisely the forced binary linears. Their meanings are
        # independent of whether the mathematical shift is locally admissible.
        if any(q > 3 and q.bit_length() - 1 <= cutoff and divrem(h,q)[1] for q in ds):
            continue
        a, b, g = fixed_trim(f)
        data['selected'] += 1
        data['mu_original'] += mu[f]
        data['lambda_original'] += lam[f]
        data['mu_trimmed'] += mu[g]
        data['lambda_trimmed'] += lam[g]
        data['squarefree_original'] += int(mu[f] != 0)
        data['squarefree_trimmed'] += int(mu[g] != 0)
        data['trimmed_prime'] += int(g > 1 and sp[g] == g)
        data['trimmed_unit'] += int(g == 1)
        vals[(a,b)] += 1
        if cutoff >= n // 2:
            assert g == 1 or sp[g] == g
    keys=('selected','mu_original','lambda_original','mu_trimmed','lambda_trimmed','squarefree_original','squarefree_trimmed','trimmed_prime','trimmed_unit')
    return dict(n=n,h_bits=h,cutoff=cutoff,prime_inputs=len(P),
                **{k:data[k] for k in keys},
                linear_valuations={f"{a},{b}":v for (a,b),v in sorted(vals.items())})


def main():
    primes, sp, mu, lam = setup(18)
    checks = []
    for n in range(12, 19):
        P = [p for p in primes if p.bit_length() == n + 1]
        z = math.floor(n / math.log(math.log(n)) ** 2)
        for h in (1, 6):
            for cutoff in sorted({2, 3, n//3, z}):
                r = row(n,h,sp,P,mu,lam,cutoff)
                if cutoff == z:
                    r['planned_threshold'] = True
                if h == 6:
                    assert not any(k!='0,0' for k in r['linear_valuations'])
                    if cutoff >= n//2:
                        assert r['selected'] == r['trimmed_prime'] == -r['lambda_original']
                else:
                    assert all(int(k.split(',')[0])>=1 and int(k.split(',')[1])>=1 for k in r['linear_valuations'])
                checks.append(r)
    print(json.dumps(checks,indent=2))


if __name__ == "__main__":
    main()

