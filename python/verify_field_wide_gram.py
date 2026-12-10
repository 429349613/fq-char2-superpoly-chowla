"""Exact first and mixed Gram identities for polynomial prime counts over F4."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product

from verify_marked_prime_moments import Ring


def check(A, h):
    field = Ring(2)
    B, r, t = 1, 1, 2
    q = field.q
    axes, marks = field.irreducibles(r), field.irreducibles(t)
    slopes, monics = list(field.monics(B)), list(field.monics(A))
    density = Fraction(len(marks), q**t)
    assert (A+r) % 2 == int(field.deg(h) < A+B)

    @cache
    def count_marks(x):
        return sum(field.rem(x, p) == 0 for p in marks)

    Z = []
    multiply = cache(field.mul)
    for pi in axes:
        offsets = [field.odd(multiply(pi,multiply(b,h))) for b in slopes]
        table = []
        for a in monics:
            x = field.odd(multiply(pi,a))
            table.append([count_marks(multiply(b,x)^v) for b,v in zip(slopes,offsets)])
        for b in range(len(slopes)):
            assert Fraction(sum(row[b] for row in table), len(monics)) == density
        assert max(max(row) for row in table) <= 4
        Z.append(table)

    worst_mixed = Fraction()
    for z, w in combinations(Z, 2):
        mixed = [sum(x*y for x,y in zip(u,v)) for u,v in zip(z,w)]
        actual = sum(s*s for s in mixed)
        transpose = 0
        for i,j in product(range(len(slopes)), repeat=2):
            transpose += sum(u[i]*u[j]*v[i]*v[j] for u,v in zip(z,w))
        assert actual == transpose
        err = sum((Fraction(s, len(slopes))-density**2)**2 for s in mixed)/len(monics)
        worst_mixed = max(worst_mixed, err)

    discrepancy = Fraction()
    for u in range(len(monics)):
        for i,j in product(range(len(slopes)), repeat=2):
            y = Fraction(sum(z[u][i]*z[u][j] for z in Z), len(axes))
            discrepancy += (y-density**2)**2
    discrepancy /= len(monics)*len(slopes)**2
    maxima = max(max(max(row) for row in z) for z in Z)
    # Square only after separating the nonnegative terms in the square-root estimate.
    surplus = discrepancy - Fraction(maxima**4,len(axes)) - worst_mixed
    assert surplus <= 0 or surplus**2 <= 4*density**4*worst_mixed
    print("F4", A, h, "density", density, "worst mixed variance", worst_mixed,
          "Gram discrepancy", discrepancy, "axis-slope evaluations", q**A*len(axes)*len(slopes))


def check_single_marker_budget():
    trials = 0
    for A in range(12, 86):
        for B in range(1, A+1):
            for r in range(1,5):
                d = (A+r)//2
                m = A-d
                for J in (1,2,3):
                    # Test every marker which satisfies the one-bin row budget.
                    for t in range(max(1,d+B+J-m), A+1):
                        largest_L = B - max(2*d-A, 0) - 2*max(2*t-d, 0)
                        if largest_L >= 0:
                            assert 4*B+4*J+4*r+largest_L <= A+B+4
                            assert 4*B < A+B
                            trials += 1
    print("Admissible integer single-marker budgets, with maximal sieve margin:", trials)


def check_marker_units():
    field = Ring(2)
    mul = cache(field.mul)
    rem = cache(field.rem)
    linear = field.irreducibles(1)
    quadratic = field.irreducibles(2)
    cases = hits = rejected = 0
    for p, s, pi in product(quadratic, linear, linear):
        core = mul(p,s)
        for g, root, offset in ((1,1,1), (s,1,pi), (1,s,pi)):
            if not rem(offset,s):
                continue
            b = mul(g,mul(core,mul(root,root)))
            h = mul(g,offset)
            for a in field.monics(2):
                raw = mul(b,field.odd(mul(pi,a))) ^ field.odd(mul(pi,mul(b,h)))
                assert rem(raw,p) != 0
                for mark in quadratic:
                    if not rem(raw,mark):
                        assert rem(b,mark) and rem(mul(pi,mul(core,root)),mark)
                        hits += 1
                    elif rem(b,mark)==0:
                        rejected += 1
                cases += 1
    assert hits > 0 and rejected > 0
    print("F4 retained rows with marker degree below the slope degree:", cases,
          "actual hits:", hits, "nonhits on slope factors:", rejected)


if __name__ == "__main__":
    check(4, 6)
    check(5, Ring(2).mul(6,4**6+2))
    check_single_marker_budget()
    check_marker_units()
