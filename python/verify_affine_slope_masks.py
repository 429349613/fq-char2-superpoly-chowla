"""Enumerate the signed gcd and square-core identities on actual binary polynomial fibres."""

from functools import cache
from random import Random


def mul(a, b):
    answer = 0
    while b:
        if b & 1:
            answer ^= a
        a <<= 1
        b >>= 1
    return answer


def square(a):
    return mul(a, a)


def divmod_poly(a, b):
    quot = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length() - b.bit_length()
        quot ^= 1 << j
        a ^= b << j
    return quot, a


def gcd(a, b):
    while b:
        a, b = b, divmod_poly(a, b)[1]
    return a


def split(a, parity):
    return sum(((a>>i)&1) << ((i-parity)//2) for i in range(parity,a.bit_length(),2))


@cache
def factors(a):
    if a < 2:
        return ()
    p = 2
    while 2*(p.bit_length()-1)<=a.bit_length()-1:
        q,r = divmod_poly(a,p)
        if r==0:
            return (p,)+factors(q)
        p += 1
    return (a,)


def mu(a):
    ps = factors(a)
    return 0 if not a or len(ps)!=len(set(ps)) else (-1)**len(ps)


def main():
    rng=Random(4211)
    checks = nonzero = nonprimitive = shared = 0
    while checks<800:
        pi=rng.choice([2,3,7,11,13])
        G=rng.randrange(1<<7,1<<8)
        data=[]
        for i in range(2):
            S=rng.choice([1,2,3,6,7,11])
            r=rng.randint(1,5)
            g=rng.choice([1,2,3,4,6,7])
            e=mul(S,square(r))
            z=rng.randint(1,15)
            C=mul(S,r)
            A=mul(square(C),G)^mul(S,z)
            E,D=(split(mul(pi,A),j) for j in (0,1))
            if gcd(e,z)!=1 or gcd(pi,D)!=1:
                break
            data.append((S,r,g,z,e,C,E,D))
        if len(data)!=2:
            continue
        W=rng.randint(0,7)
        a=G^mul(pi,square(W))
        bprod=nprod=1
        for S,r,g,z,e,C,E,D in data:
            x=mul(g,mul(e,a)^z)
            A=E^mul(pi,mul(C,W))
            bprod *= mu(x)
            cop = int(gcd(g,mul(e,a)^z)==1)
            nprod *= -mu(g)*mu(S)*cop*mu(square(A)^mul(2,square(D)))
            T=rng.randint(1,15)
            v=rng.randint(0,7)
            assert gcd(g,mul(e,G^mul(pi,square(W^mul(mul(g,T),v))))^z)==gcd(g,mul(e,a)^z)
        assert bprod==nprod
        nonzero += bool(bprod)
        nonprimitive += any(g!=1 for _,_,g,*_ in data)
        shared += bool(set(factors(data[0][-1]))&set(factors(data[1][-1])))
        checks+=1
    assert nonzero and shared and nonprimitive
    print('checked',checks,'two-row identities;',nonzero,'nonzero products;',nonprimitive,'nonprimitive;',shared,'shared conductor prime')


if __name__=='__main__':
    main()
