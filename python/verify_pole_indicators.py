"""Independent zero-pole and signed cube checks in F4, without float rounding."""
from itertools import product
from fractions import Fraction


def mul(x,y):
    z=0
    while y:
        if y&1: z ^= x
        y >>= 1
        x <<= 1
        if x&4: x ^= 7
    return z


def trace(x):
    return x^mul(x,x)


def sign(x):
    eta,w=x>>2,x&3
    if not eta:
        return 1
    v=mul(w^1,mul(w^1,w^1))
    return (-1)**trace(mul(v,mul(eta,eta)))


def delta(f,ds,x):
    if not ds: return f(x)
    return delta(f,ds[1:],x)*delta(f,ds[1:],x^ds[0])


if __name__=='__main__':
    # Full (eta,w) field square. Shifts in H preserve eta. H' changes
    # both coordinates, so prefixes need not preserve the pole indicator.
    H=range(4)
    G=range(16)
    I=lambda x:int(x>>2!=0)
    cases=0
    for s in G:
        for h in H:
            for x in G:
                assert delta(I,[s],x^h)==delta(I,[s],x)
        for ds in product(H,repeat=3):
            for x in G:
                assert delta(sign,[s,*ds],x)==1
                cases+=1
    psi=lambda x: int(x not in (0,5,8)) * (-1 if x in (1,3,4,6,13) else 1)
    f=lambda x:I(x)*sign(x)*psi(x)
    lhs=Fraction(sum(map(f,G)),len(G))**8
    rhs=Fraction(sum(delta(psi,ds,x) for ds in product(H,repeat=3) for x in G),len(G)*len(H)**3)
    assert lhs <= rhs
    print(f'extended cubes after arbitrary prefixes: {cases}; signed inequality: {lhs} <= {rhs}')
