"""Finite checks of inverse L-series for all binary moduli of degree 1..6.

The group enumeration includes imprimitive characters and repeated primes.
The root test is numerical. The progression counts use exact integers.
"""

from cmath import exp, pi
from collections import Counter


def rem(f, m):
    while f.bit_length() >= m.bit_length():
        f ^= m << (f.bit_length() - m.bit_length())
    return f


def coprime(f, m):
    while m:
        f, m = m, rem(f, m)
    return f == 1


def mul(f, g, m):
    out = 0
    while g:
        if g & 1:
            out ^= f
        f <<= 1
        g >>= 1
    return rem(out, m)


def characters(units, m, table):
    if len(table) == len(units):
        yield table
        return
    generator = next(i for i in units if i not in table)
    powers = [1]
    power = generator
    while power not in table:
        powers.append(power)
        power = mul(power, generator, m)
    for r in range(len(powers)):
        w = table[power] ** (1 / len(powers)) * exp(2j*pi*r/len(powers))
        nxt = {mul(p,u,m): v*w**i for i,p in enumerate(powers)
               for u,v in table.items()}
        yield from characters(units, m, nxt)


def prime_layer(n):
    return [f for f in range(2**n,2**(n+1))
            if all(rem(f,d) for d in range(2,2**(n//2 + 1)))]


def main():
    primes = [prime_layer(n) for n in range(13)]
    bound = 2**0.987
    count = roots = 0
    for m in range(2,128):
        degree = m.bit_length()-1
        units = [u for u in range(1,2**degree) if coprime(u,m)]
        chars = list(characters(units, m, {1:1+0j}))
        assert len(chars) == len(units)
        for n in range(degree+1,13):
            freq = Counter(rem(f,m) for f in primes[n])
            for a in units:
                assert n*abs(freq[a]*len(units)-len(primes[n])) <= (
                    len(units)*(degree+1)*bound**n)
        for chi in chars:
            if all(abs(v-1) < 1e-9 for v in chi.values()):
                continue
            count += 1
            L = [sum(chi.get(rem(f,m),0) for f in range(2**n,2**(n+1)))
                 for n in range(degree)]
            inverse = [1]
            for n in range(1,14):
                inverse.append(-sum(L[j]*inverse[n-j] for j in range(1,min(n+1,len(L)))))
            # Schur recursion on z^(degree-1) L(1/z), after scaling by
            # the test radius. A trailing zero allows extra roots at zero.
            scaled = [v / bound**j for j,v in enumerate(L)]
            while len(scaled) > 1:
                roots += 1
                last = scaled[-1]
                assert abs(last) < 1 - 1e-8
                scaled = [(c-last*scaled[-1-j].conjugate())/(1-abs(last)**2)
                          for j,c in enumerate(scaled[:-1])]
            # Check the geometric-series identity in the quotient by the
            # reciprocal polynomial, simultaneously at all its roots.
            d = len(L)-1
            if d == 0:
                continue
            powers = [[1]+[0]*(d-1)]
            for i in range(13):
                v = powers[-1]
                powers.append([a - v[-1]*L[d-j] for j,a in enumerate([0]+v[:-1])])
            factors = [[sum(L[j]*powers[k-j][i] for j in range(k+1))
                        for i in range(d)] for k in range(d)]
            for n,v in enumerate(powers):
                for i,x in enumerate(v):
                    y = sum(factors[k][i]*inverse[n-k] for k in range(min(d,n+1)))
                    assert abs(y-x) <= 1e-5 * max(1, abs(x))
    print(f"126 binary moduli, {count} nonprincipal characters, {roots} root checks")


if __name__ == "__main__":
    main()
