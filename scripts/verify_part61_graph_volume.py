"""Exact controls for the graph-volume reduction.

Run with the standard library. These checks cover arithmetic identities
and degree bounds. The geometric vanishing and the progression theorems
are external inputs to the Lean result.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import json
import runpy

if not __debug__:
    raise SystemExit("These checks require Python assertions.")

# Reuse the finite-field implementation only. All three sums below are
# computed from the unsplit list of divisors and again in their new orders.
gf = runpy.run_path(str(Path(__file__).with_name("verify_part60_marked_divisors.py")))
monic, degree, H, unit = (gf[k] for k in ("monic", "degree", "H", "unit"))
mul, exact, divide, progression = (gf[k] for k in ("mul", "exact", "divide", "progression"))
base, coprime = gf["base"], gf["coprime"]


def check_split(n, divisors, lam, mu, primes):
    J=17*n//25
    expected={}
    rows=Counter()
    totals=Counter()
    for F0 in monic(n):
        G=F0^H
        totals['twins']+=int(F0 in primes and G in primes)
        if not unit(F0):continue
        totals['U']+=lam[F0]*lam[G]
        for C in divisors[G]:
            j=degree(C)
            if j<=J:
                totals['short']-=j*mu[C]*lam[F0]
                continue
            for D in divisors[F0]:
                d=degree(D)
                weight=j*d*mu[C]*mu[D]
                if not weight:continue
                expected[F0,C,D]=weight
                if d<=J:
                    totals['induced']+=weight
                    rows[D,j]+=mu[C]
                else:totals['joint']+=weight
    totals['proper_powers']=totals['U']-n*n*totals['twins']
    assert totals['U']==sum(totals[k] for k in ('short','induced','joint'))
    assert totals['proper_powers']>=0
    opposite=Counter()
    for d in range(1,J+1):
        for D in monic(d):
            if not mu[D] or not unit(D):continue
            # {G == h mod D, (G,h)=1} in exactly 9 disjoint unit classes mod Dh.
            g=mul(D,H)
            reps={H^mul(D,t) for t in range(16) if unit(t)}
            assert len(reps)==9
            for s in reps:
                r=divide(s,g)[1]
                assert coprime(r,g)
                for G in progression(r,g,n):
                    F0=G^H
                    assert unit(F0) and exact(F0,D)
                    for C in divisors[G]:
                        j=degree(C)
                        if j<=J or not mu[C]:continue
                        opposite[D,j]+=mu[C]
                        assert expected.pop((F0,C,D))==j*d*mu[C]*mu[D]
                        totals['hook_triples']+=1
    assert rows==opposite
    for j in range(J+1,n+1):
        for d in range(J+1,n+1):
            L=j+d-n
            for B in monic(n-j):
                if not unit(B):continue
                for Q in monic(n-d):
                    if not unit(Q) or not coprime(B,Q):continue
                    C0=base(B,Q)
                    D0=exact(mul(B,C0)^H,Q)
                    for v in monic(L):
                        C=C0^mul(Q,v)
                        D=D0^mul(B,v)
                        F0=mul(Q,D)
                        assert F0^H==mul(B,C)
                        assert unit(C)==unit(D)==unit(F0)
                        if not unit(F0):continue
                        if not mu[C]*mu[D]:
                            totals['deep_zero']+=1
                            continue
                        assert expected.pop((F0,C,D))==j*d*mu[C]*mu[D]
                        totals['deep_triples']+=1
    assert not expected
    return dict(n=n,**totals)

def graph_coefficients():
    """Compare the positive convolution to the signed numerator identity."""
    def cost(r):
        if r == 0:
            return 1
        if r == 1:
            return 2
        return 3 << (r-2)

    limit = 84
    row = [1] * (limit+1)
    for n in range(76):
        for i in range(limit+1):
            # Multiply the row by (1-x)(1-2x)^n.
            result = sum((-2)**r*comb(n, r)*(row[i-r]-(row[i-r-1] if i>r else 0))
                         for r in range(min(n, i)+1))
            assert result == (0 if i%2 else (-1)**(i//2)*comb(n, i//2))
            assert 0 < row[i] and row[i]*440**n <= 22**i*483**n
            if n >= 2 and 89*(n-2) <= 1000*i:
                assert row[i] <= 2 * 63**i
        row = [sum(cost(k)*row[i-k] for k in range(i+1)) for i in range(limit+1)]
    return 76 * (limit+1)


def check_orders():
    """Enumerate local exponents in R^2 dividing M Y^2.

    A simple multiplier root cannot lie on a critical factor. The factor
    2 at the left counts twice the full repeated multiplicity of W.
    """
    trials = 0
    for w in range(81):
        for s in range(81):
            rho_w = w if w >= 2 else 0
            rho_m = s if s >= 2 else 0
            r = w//2
            y = max(0, r-s//2)
            assert 2*r <= s + 2*y
            assert y == 0 or 2*r > s + 2*(y-1)
            assert 2*rho_w <= 6*y + 3*rho_m
            if w and s != 1 and (w >= 2 or s):
                assert w <= rho_w + rho_m
            trials += 1
    return trials


def check_rounding():
    """Check a complete period of endpoint degrees and the exponential savings."""
    e = Q(27183, 10000)
    assert sum(Q(1, factorial(i)) for i in range(10)) + Q(11, 10*factorial(10)) < e
    assert (e*Q(21, 4))**8 * 2**17 < 63**8
    assert 22**89 * 483**1000 < 63**89 * 440**1000
    assert 63**600 < 4096**299
    assert Q(1, 60000)-Q(1, 240000) == Q(1, 80000)
    assert Q(1, 80000)-Q(1, 100000) == Q(1, 400000)
    for n in range(20000, 80000):
        j = 17*n//25 + 1
        L = 2*j-n
        odd, even = L//2, (L+1)//2
        assert 9*n < 25*L and odd + even == L and 6*odd >= n
        assert 2*(n//60000+1)+1 < odd and 80000*(n//10000) >= n
        e, r = n//10000, n//2500
        # Two rho(W) bounds and two multiplier contributions.
        assert 2500*(12*(n//60000)+5*(n//10000)) <= 2*n
        m = even-2*e-2*r
        assert m > 0 and 1000*((m+1)//2-1) >= 89*n
        assert 89*n <= 1000*(n-(j-1))
    return 60000


if __name__ == "__main__":
    tab = gf["truth_tables"](7)
    layers = [check_split(n, *tab) for n in range(3, 8)]
    assert sum(row["hook_triples"]+row["deep_triples"] for row in layers) == 67736
    assert sum(row["deep_zero"] for row in layers) == 10324
    print(json.dumps(dict(field=4, layers=layers, thresholds=check_rounding(),
                         coefficients=graph_coefficients(), orders=check_orders()), indent=2))
