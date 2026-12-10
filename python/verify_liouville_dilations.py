"""Check the common square-divisor classes in the moving Liouville transfer over F2."""

from functools import reduce
from itertools import product
from math import prod
from verify_walsh_square_divisors import divmod2, lam, mult, mu


def gcd(a, b):
    while b:
        a, b = b, divmod2(a,b)[1]
    return a


def lcm(a, b):
    return mult(divmod2(a,gcd(a,b))[0], b)


def check(n, shifts, radius):
    ds = range(1, 1 << (radius+1))
    monics = range(1 << n, 1 << (n+1))
    f2 = lambda x: mult(x,x)
    left = 0
    for f in monics:
        heads = [sum(mu(q) for d in ds if (qr:=divmod2(f^h, f2(d)))[1]==0 for q in [qr[0]]) for h in shifts]
        left += prod(heads)
        if radius >= n//2:
            assert prod(heads) == prod(lam(f^h) for h in shifts)
    right = 0
    classes = unequal = 0
    for d in product(ds,repeat=len(shifts)):
        l = reduce(lcm,d,1)
        deg = l.bit_length()-1
        if 2*deg >= n:
            for f in monics:
                qr=[divmod2(f^h,f2(v)) for v,h in zip(d,shifts)]
                if all(r==0 for _,r in qr):right+=prod(mu(q) for q,_ in qr)
            continue
        residues=[r for r in range(1 << (2*deg)) if all(divmod2(r^h,f2(v))[1]==0 for v,h in zip(d,shifts))]
        assert len(residues)<=1
        for r in residues:
            n2=n-2*deg
            c=[divmod2(l,v)[0] for v in d]
            z=[divmod2(r^h,f2(v))[0] for v,h in zip(d,shifts)]
            assert all(max(0,a.bit_length()-1)<n2+2*(b.bit_length()-1) for a,b in zip(z,c))
            for j in range(len(c)):
                for i in range(j):
                    assert mult(f2(c[j]),z[i]) != mult(f2(c[i]),z[j])
            classes+=1
            unequal+=int(len(set(c))>1)
            for g in range(1 << n2, 1 << (n2+1)):
                f=mult(f2(l),g)^r
                vs=[mult(f2(s),g)^a for s,a in zip(c,z)]
                assert all(divmod2(f^h,f2(v))==(a,0) for h,v,a in zip(shifts,d,vs))
                right+=prod(mu(a) for a in vs)
    assert left==right
    return classes,unequal


if __name__=="__main__":
    results=[check(n,[0,1<<(n-1),3],1) for n in (5,6,7,8)]
    results += [check(n,[0,(1<<(n-1))^1],n//2) for n in (4,5,6)]
    print(f"{len(results)} exact class identities, {sum(r[0] for r in results)} compatible lower-height tuples, "
          f"{sum(r[1] for r in results)} unequal-slope tuples")
