"""Exact degree-budget optima and a two-difference test on a binary local phase."""

from fractions import Fraction as Q
from itertools import combinations, product


def constraints(k, power):
    # Coordinates r,H,T,J,u, all scaled by the total degree n.
    return [
        ((1, 0, -1, 0, 0), 0), ((0, 1, -1, 0, 0), 0),
        ((-1, 0, 2*k, 0, 0), 1), ((1, 0, 2*k, 0, 0), 1),
        ((1, 4*k, 4, 0, 0), 1), ((1, 2*k, -1, 1, 0), 0),
        ((0, 0, -1, 1, 0), 0),
        ((-1, 0, 0, 0, 2), 0), ((0, -1, 0, 0, 2), 0),
        ((0, 0, -1, 0, 2*power), 0), ((0, 0, 0, -1, power), 0),
        ((0, 0, 0, 0, -1), 0),
    ]


def vertex(equalities):
    rows = [[Q(x) for x in (*a, b)] for a, b in equalities]
    for j in range(5):
        pivot = next((i for i in range(j, 5) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        denom = rows[j][j]
        rows[j] = [t/denom for t in rows[j]]
        for i in range(5):
            if i != j:
                c = rows[i][j]
                rows[i] = [p-c*q for p, q in zip(rows[i], rows[j])]
    return tuple(row[-1] for row in rows)


def check_schedule(k, power):
    terms = constraints(k, power)
    den = 8*power+8*k+2
    points = set()
    for edges in combinations(terms, 5):
        v = vertex(edges)
        if v and all(sum(p*q for p,q in zip(a,v)) <= b for a,b in terms):
            points.add(v)
    best = max(v[-1] for v in points)
    certificate = tuple(Q(x,den) for x in (2,2,2*power,power,1))
    assert best == Q(1,den) and certificate in points
    # Independent dual identity. Target width, cubic, two tails give D*u <=1.
    weights = [0]*len(terms)
    for i, weight in ((4,1),(7,1),(8,4*k),(9,4)):
        weights[i] = weight
    assert tuple(sum(m*a[j] for m,(a,b) in zip(weights,terms)) for j in range(5)) == (0,0,0,0,den)
    assert sum(m*b for m,(_,b) in zip(weights,terms)) == 1
    for w in (16,17,103,10**6):
        for s in (0,1,2,den-2,den-1):
            n=den*w+16+s
            r=2*w+(n+1)%2
            H,T,J=2*w,2*power*w,power*w
            d,m=(n+r)//2,n-(n+r)//2
            R=2+2*k*H
            assert n+r==2*d+1 and r<T and H<T and k*T<=min(d,m)
            assert 2*T+R<=m and d-T+J+R<=m and J<=T
            assert min(Q(r,2),Q(H,2),Q(T,2*power),Q(J,power))==w
    print(f"k={k} optimum {best}, exact vertex and dual certificate; {len(points)} vertices")


def mul(a,b):
    c=0
    for _ in range(2):
        if b&1:
            c^=a
        a<<=1
        if a&4:
            a^=0b111
        b>>=1
    return c


def phase(eta,b):
    # P=M=X²+X+1 gives d=1 and sigma=omega=2, eta=A+sigma² B.
    c=mul(mul(b^2,b^2),b^2)
    inv=mul(eta,eta)
    t=mul(c,inv)
    return (-1)**(t^mul(t,t))


def check_steps():
    corners=[phase(2,b) for b in (0,1,2,3)]
    assert corners[0]*corners[1]*corners[2]*corners[3]==-1
    for eta in (1,2,3):
        for b,u,v,w in product(range(4),repeat=4):
            term=1
            for i,j,k in product((0,1),repeat=3):
                term*=phase(eta,b^(u*i)^(v*j)^(w*k))
            assert term==1
    # Three generic indivisible chunks in the two-row degree model.
    for m in range(4,70):
        for d in (m,m+1,m+2):
            for T in range(1,m//2+1):
                cap=m-1
                sizes=(d-T,d-T,T)
                assert all(x+y>cap for x,y in combinations(sizes,2))
    print("F4 second-difference corners",corners,"and all third differences verified")


if __name__=="__main__":
    check_schedule(1,8)
    check_schedule(2,512)
    check_steps()
