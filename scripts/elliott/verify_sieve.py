"""Exact finite checks for a square sieve and a Fourier lower-bound argument.

Run with py -3.14 -I -B verify_sieve.py.  No package or network access required.
Field elements use one or two bits.  In F4 the generator u satisfies u^2=u+1.
"""
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import comb, lcm, prod


class Ring:
    def __init__(self, q):
        assert q in (2, 4)
        self.q = q
        self.b = q.bit_length() - 1
        self.times = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

    def degree(self, f):
        return (f.bit_length()-1)//self.b

    def monic(self, d):
        return range(self.q**d, 2*self.q**d)

    def scale(self, f, a):
        if a <= 1:
            return a*f
        ans, j = 0, 0
        while f:
            ans |= self.times[a][f & 3] << j
            f >>= 2
            j += 2
        return ans

    def mul(self, f, g):
        ans = 0
        while g:
            ans ^= self.scale(f, g % self.q)
            f <<= self.b
            g >>= self.b
        return ans

    def divide(self, f, p):
        d, quotient = self.degree(p), 0
        assert p in self.monic(d)
        while (j := self.degree(f)-d) >= 0:
            a = f >> ((j+d)*self.b)
            quotient ^= a << (j*self.b)
            f ^= self.scale(p, a) << (j*self.b)
        return quotient, f

    @lru_cache(None)
    def primes(self, d):
        return tuple(f for f in self.monic(d) if self.factor(f) == (f,))

    @lru_cache(None)
    def factor(self, f):
        if f == 1:
            return ()
        for d in range(1, self.degree(f)//2+1):
            for p in self.primes(d):
                a, r = self.divide(f, p)
                if not r:
                    return (p,) + self.factor(a)
        return (f,)

    def sign(self, f, mobius):
        factors = self.factor(f)
        if mobius and len(factors) != len(set(factors)):
            return 0
        return (-1)**len(factors)


def walsh(values):
    """Unnormalised Walsh transform on the free binary coefficients."""
    a = list(values)
    step = 1
    while step < len(a):
        for j in range(0, len(a), 2*step):
            for k in range(j, j+step):
                x, y = a[k], a[k+step]
                a[k], a[k+step] = x+y, x-y
        step *= 2
    return a


def test_square(R, max_D):
    q = R.q
    totals = Counter()
    for D in range(1, max_D+1):
        for m in (2*D, 2*D+1):
            size = q**m
            atoms = {}
            for j in range(1, D+1):
                for p in R.primes(j):
                    row = [1-q**j*(R.divide(a, p)[1] == 0) for a in R.monic(m)]
                    atoms[p] = row
                    assert sum(row) == 0 and sum(x*x for x in row) == size*(q**j-1)
                    assert sum(map(abs, walsh(row))) == size*(q**j-1)
                    totals['atoms'] += 1
            for d in range(D+1):
                # Enumerate squarefree ell by factorisation, independently of Euler products.
                terms = []
                for j in range(D+1):
                    for f in R.monic(j):
                        fs = R.factor(f)
                        if len(fs) == len(set(fs)) and all(R.degree(p) > d for p in fs):
                            terms.append((fs, prod(q**R.degree(p)-1 for p in fs)))
                den = lcm(*(phi for _,phi in terms))
                mass = sum(den//phi for _,phi in terms)  # den * G
                numer = [0]*size
                for fs,phi in terms:
                    local = [atoms[p] for p in fs]
                    coeff = den//phi
                    if not local:
                        numer = [x+coeff for x in numer]
                    else:
                        for i,row in enumerate(zip(*local)):
                            numer[i] += coeff*prod(row)
                squares = [x*x for x in numer]
                assert sum(squares) == size*den*mass
                assert mass*(8*d+2) >= den*(D+1)
                for i in range(size):
                    survives = all(row[i] == 1 for p,row in atoms.items() if R.degree(p)>d)
                    assert int(survives)*mass**2 <= squares[i]
                    if survives:
                        assert numer[i] == mass
                        totals['surviving_rows'] += 1
                limit = min(q**D*mass, len(terms)*den)
                spec = walsh(squares)
                assert spec[0] == size*den*mass
                assert sum(map(abs, walsh(numer))) <= size*limit
                assert sum(map(abs, spec)) <= size*limit**2
                assert walsh(spec) == [size*x for x in squares]
                totals.update(cases=1, rows=size, square_walsh_coefficients=size)
    print(f'Square sieve F{q}, D=1..{max_D}, m=2D or 2D+1, d=0..D:',dict(totals))


def test_radical_bound(q, D):
    """Exact generating polynomials through D. Track smooth and rough parts."""
    I = [0]
    for j in range(1,D+1):
        x = q**j-sum(i*I[i] for i in range(1,j) if j%i==0)
        assert x % j == 0 and 0 < x <= q**j
        I.append(x//j)

    def multiply(a, terms, j):
        return [sum(c*a[r-k*j] for k,c in enumerate(terms) if k*j <= r)
                for r in range(D+1)]

    smooth = [1]+[0]*D
    for d in range(D+1):
        if d:
            smooth = multiply(smooth, [comb(I[d]+k-1,k) for k in range(D//d+1)],d)
        rough = [1]+[0]*D
        squarefree = [Fr(1)]+[Fr(0)]*D
        for j in range(d+1,D+1):
            rough = multiply(rough, [comb(I[j]+k-1,k) for k in range(D//j+1)], j)
            squarefree = multiply(squarefree, [Fr(comb(I[j],k),(q**j-1)**k)
                                  for k in range(D//j+1)], j)
        assert all(sum(smooth[i]*rough[t-i] for i in range(t+1)) == q**t
                   for t in range(D+1))
        smooth_prefix = [Fr(0)]
        for j,v in enumerate(smooth):
            smooth_prefix.append(smooth_prefix[-1]+Fr(v,q**j))
        smooth_mass = smooth_prefix[-1]
        rough_mass = sum(Fr(v,q**j) for j,v in enumerate(rough))
        moment = sum(Fr(j*v,q**j) for j,v in enumerate(smooth))
        via_powers = sum(Fr(j*I[j],q**(j*e))*smooth_prefix[1+D-j*e]
                         for j in range(1,d+1) for e in range(1,D//j+1))
        large = smooth_mass-smooth_prefix[min(D,4*d)+1]
        G = sum(squarefree)
        assert moment == via_powers <= 2*d*smooth_mass
        assert 2*large <= smooth_mass and smooth_mass-large <= 4*d+1
        assert smooth_mass <= 8*d+2 and rough_mass <= G
        assert D+1 <= smooth_mass*rough_mass <= (8*d+2)*G
    print(f'Radical grouping and smooth moment q={q}, D={D}: {D+1} cutoffs')


def check_lower(R, L, m, shifts, lambdas, obstruction, no_prime=False):
    """Check local covers, exact CRT frequencies, and projection with |g|=1."""
    q = R.q
    n = L+m
    assert L < m and 0 not in shifts+lambdas and len(set(shifts+lambdas)) == len(shifts+lambdas)
    assert all(R.degree(h)<n for h in shifts+lambdas)
    # A cover is possible only when q^(2 deg R) <= number of Mobius shifts.
    def bad(p):
        return {R.divide(h,R.mul(p,p))[1] for h in shifts}
    covered = any(len(bad(p))==q**(2*j) for j in range(1,n//2+1)
                  if q**(2*j)<=len(shifts) for p in R.primes(j))
    assert covered == obstruction
    mask = (q**n-1)//3+1
    def signal(f):
        return ((-1)**((f & mask).bit_count()) * prod(R.sign(f^h,True) for h in shifts)
                * prod(R.sign(f^h,False) for h in lambdas))
    values = [signal(f) for f in R.monic(n)]
    if covered:
        assert not any(values)
        print(f'Local square cover F{q}, n={n}, h_mu={shifts}: all {len(values)} products vanish')
        return
    if no_prime:
        assert all(signal(p)==0 for p in R.primes(n))

    candidates = list(R.monic(L))
    if L == 2*q:
        # Q is the product of all monic linear prime squares.
        squares = [R.mul(p,p) for p in R.primes(1)]
        Q = 1
        for sq in squares:
            Q = R.mul(Q,sq)
        assert R.degree(Q)==L
        count = prod(q*q-len(bad(p)) for p in R.primes(1))
        for p in R.primes(m):
            images = [R.divide(R.mul(a,p),Q)[1] for a in candidates]
            assert sorted(images)==list(range(q**L))
            assert sum(all(R.divide(f^h,sq)[1] for h in shifts for sq in squares)
                       for f in images)==count
    A = max(candidates,key=lambda a: sum(bool(signal(R.mul(a,p))) for p in R.primes(m)))
    target = sum(bool(signal(R.mul(A,p))) for p in R.primes(m))
    assert target > 0
    # Low prime phases are independent. All other non-large primes share one
    # extra phase. Extracting exponent zero there excludes every unwanted factor.
    fac = Counter(R.factor(A))
    desired = (*fac.values(),0)
    base = {p:(signal(R.mul(A,p)) or 1) for p in R.primes(m)}
    hist = Counter()
    for f,y in zip(R.monic(n),values):
        fs = R.factor(f)
        freq = (*(fs.count(p) for p in fac), sum(p not in fac and p not in base for p in fs))
        hist[freq] += y*prod(base.get(p,1) for p in fs)
    assert hist[desired] == target
    # Work in the integral cyclotomic ring Z[X]/(X^(M/2)+1), M a power of two.
    M = 1 << n.bit_length()
    half = M//2
    total = [0]*half
    for phases in product(range(M),repeat=len(desired)):
        for freq,c in hist.items():
            power = sum(t*(f-v) for t,f,v in zip(phases,freq,desired))%M
            total[power%half] += c if power < half else -c
    grid = M**len(desired)
    assert total == [target*grid]+[0]*(half-1)
    print(f'Fourier extraction F{q}, n={n}, h_mu={shifts}, h_lambda={lambdas}, '
          f'A={A}, m={m}: {target}/{len(base)} good A*P, {grid} phase tuples, '
          f'good degree-n primes={sum(bool(signal(p)) for p in R.primes(n))}')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    F2,F4 = Ring(2),Ring(4)
    test_square(F2,6)
    test_square(F4,3)
    for q in (2,4,8,16,256):
        test_radical_bound(q,32)
    check_lower(F2,4,7,(4,5,6,7),(9,),True)
    check_lower(F2,4,7,(1,3),(8,16),False,True)
    check_lower(F2,4,7,(1,2,3),(1025,),False,True)
    check_lower(F2,4,7,(6,),(1,2),False)
    check_lower(F2,4,7,(),(1,6,9),False)
    check_lower(F4,2,5,tuple(range(16,32)),(),True)
    check_lower(F4,2,5,(1,2,4),(3,5),False)
    print('All finite identities passed. No test of asymptotic cancellation.')


if __name__ == '__main__':
    main()
