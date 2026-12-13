"""Mixed Elliott identities over actual F2 and F4 polynomial rings.

Run with py -3.14 -I -B verify_mixed.py. Visible cutoffs exercise algebra
and bookkeeping only. They do not test an exponential or asymptotic bound.
"""
from collections import Counter
from functools import cache, reduce
from itertools import combinations, permutations, product
from math import lcm, prod

# Low coefficients first. The generator 2 of F4 satisfies x^2 = x+1.
TABLE = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
ONE, T = (1,), (0, 1)

def norm_square(z):
    """Use integer arithmetic for comparisons of Gaussian integer norms."""
    x, y = z.real, z.imag
    assert abs(x) < 2**53 and abs(y) < 2**53
    assert x == int(x) and y == int(y)
    return int(x)**2 + int(y)**2


def trim(v):
    while v and not v[-1]:
        v.pop()
    return tuple(v)

def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    return trim([x ^ y for x, y in zip(a, b)] + list(a[len(b):]))

@cache
def mul(a, b):
    c = [0] * (len(a) + len(b))
    for j, x in enumerate(a):
        if x:
            for i, y in enumerate(b):
                c[i+j] ^= TABLE[x][y]
    return trim(c)

def div(a, b):
    assert b[-1] == 1
    r, v = list(a), [0] * (len(a)-len(b)+1)
    for j in reversed(range(len(v))):
        x = v[j] = r[j+len(b)-1]
        if x:
            for i, y in enumerate(b):
                r[j+i] ^= TABLE[x][y]
    return trim(v), trim(r)

def exact(a, b):
    v, r = div(a, b)
    assert not r
    return v

def deg(f):
    return len(f)-1

def sq(f):
    return mul(f, f)

def run(q, n, D):
    checks = Counter()
    for a,b,c in product(range(q),repeat=3):
        assert TABLE[a][b^c] == TABLE[a][b]^TABLE[a][c]
        assert TABLE[TABLE[a][b]][c] == TABLE[a][TABLE[b][c]]
        assert (TABLE[a][b]==0) == (a==0 or b==0)
    @cache
    def layer(d):
        return tuple(v+ONE for v in product(range(q), repeat=d))

    @cache
    def factors(a):
        assert a[-1] == 1
        if a == ONE:
            return ()
        for j in range(1, deg(a)//2+1):
            for p in primes(j):
                v, r = div(a, p)
                if not r:
                    return (p,)+factors(v)
        return (a,)

    @cache
    def primes(d):
        return tuple(a for a in layer(d) if factors(a) == (a,))

    def lam(a):
        return (-1)**len(factors(a))

    def mu(a):
        return lam(a) if len(set(factors(a))) == len(factors(a)) else 0

    @cache
    def g(a):
        # Unit complex values. Each prime has g(P^2) = -g(P)^2.
        index = sum(e*(deg(p)+2*p[0])+2*(e//2)
                    for p, e in Counter(factors(a)).items()) % 4
        return (1, 1j, -1, -1j)[index]

    def psi(a):
        return (-1)**(sum(x & 1 for x in a) % 2)

    @cache
    def nu(a, hs):
        return mu(add(a, hs[-1]))*prod(lam(add(a, h)) for h in hs[:-1])

    def rows(a, p, hs):
        result = []
        for i, h in enumerate(hs):
            t, r = div(h, p)
            c, z = (p, mul(p,h)) if r else (ONE,t)
            f, y = add(mul(sq(c),a),z), add(mul(p,a),h)
            if i == len(hs)-1:
                mask = bool(r or div(f,p)[1])
                assert mu(y) == -mu(f)*mask
                checks['mu_mask_needed'] += not mask and mu(f) != 0
                e = ONE
            else:
                # The truncated square expansion uses degrees 0 and 1.
                e = reduce(mul, (u for u,v in Counter(factors(f)).items()
                                 for _ in range(v//2)), ONE)
                assert lam(y) == -mu(exact(f,sq(e)))
                assert not set(factors(c)).intersection(factors(e))
                assert mu(f)+sum(mu(v) for t in primes(1)
                                 for v,r0 in [div(f,sq(t))] if not r0) == lam(f)*(deg(e)<=1)
                checks['large_square_tail'] += deg(e)>1
            result.append((c,z,e))
        return result

    def crt(a, p, b, rows2):
        es = [e for _,_,e in rows2 if e != ONE]
        if not es or any(deg(e)>1 for e in es):
            return
        M = reduce(mul, sorted(set(es)), ONE)
        if deg(a) <= 2*deg(M):
            return
        v, r = div(a, sq(M))
        w = add(p,b)
        assert psi(mul(w,a)) == psi(mul(w,r))*psi(mul(mul(w,sq(M)),v))
        new = []
        for c,z,e in rows2:
            u = exact(mul(c,M),e)
            t = exact(add(mul(sq(c),r),z),sq(e))
            assert deg(t) < deg(v)+2*deg(u)
            assert add(mul(sq(u),v),t) == exact(add(mul(sq(c),a),z),sq(e))
            new.append((u,t))
        assert all(mul(sq(i),l) != mul(sq(j),k) for (i,k),(j,l) in combinations(new,2))
        checks['crt'] += 1
        checks['crt_shared'] += len(es)>len(set(es))

    # The two requirements T^2 | A+1 and T^2 | (T+1)A+T conflict.
    assert not any(not div(add(a,ONE),sq(T))[1] and
                   not div(add(mul(add(T,ONE),a),T),sq(T))[1]
                   for a in map(lambda x: trim(list(x)), product(range(q),repeat=2)))
    assert g(sq(T)) == -g(T)**2
    top = (1,)+(0,)*(n-2)+(q-1,)
    t3, u = mul(sq(T),T), add(T,ONE)
    x,y = primes(D)[:2]
    scale = lcm(*range(1,n+2))
    for hs in ((T,u), (t3,top), (x,y,top), (t3,T,top)):
        assert len(set(hs)) == len(hs) and all(hs) and max(map(deg,hs))<n
        collisions = 0
        for d in range(1,D+1):
            ps, m = primes(d), n-d
            bad = {(p,b) for p,b in permutations(ps,2)
                   if any(mul(h,b)==mul(j,p) for h,j in permutations(hs,2))}
            collisions += len(bad)
            # Square sieve majorant, scaled to Gaussian integers.
            ls = [factors(f) for j in range(D+1) for f in layer(j)
                  if mu(f) and all(deg(r)>d for r in factors(f))]
            phi = [prod(q**deg(r)-1 for r in l) for l in ls]
            L = lcm(*phi)
            G = sum(L//v for v in phi)
            mass = bad_sum = second = first = correction = repeats = 0
            for a in layer(m):
                fs = set(factors(a))
                H = not any(d<deg(r)<=D for r in fs)
                W = sum((L//v)*prod(1-q**deg(r)*(r in fs) for r in l)
                        for l,v in zip(ls,phi))**2
                assert not H or W==G*G
                mass += W
                den = 1+len(fs.intersection(ps))
                values, data = {}, {}
                for p in ps:
                    f = mul(p,a)
                    z = nu(f,hs)*psi(f)
                    values[p] = g(p)*z
                    data[p] = rows(a,p,hs)
                    if H and p in fs:
                        correction += z*(g(f)*(scale//(den-1))-g(p)*g(a)*(scale//den))
                        repeats += 1
                        checks['noncomplete'] += g(f) != g(p)*g(a)
                total = sum(values.values())
                first += H*(scale//den)*g(a)*total
                diag = sum(v*v.conjugate() for v in values.values())
                good = loss = 0
                for p,b in permutations(ps,2):
                    v = values[p]*values[b].conjugate()
                    if (p,b) in bad:
                        loss += v
                    else:
                        good += v
                        crt(a,p,b,data[p]+data[b])
                assert diag+good+loss == total*total.conjugate()
                second += W*total*total.conjugate()
                bad_sum += W*loss
            assert mass == q**m*G*L
            assert norm_square(bad_sum) <= (len(bad)*mass)**2
            checks['nonzero_bad_layers'] += bad_sum != 0
            checks['nonzero_corrections'] += correction != 0
            assert second.imag == 0 and second.real == int(second.real) and second.real < 2**53
            assert norm_square(first)*G**4 <= scale**2*mass*int(second.real)
            assert norm_square(correction) <= (2*scale*repeats)**2
            target = sum(g(f)*psi(f)*nu(f,hs) for f in layer(n)
                         if max((deg(p) for p in factors(f) if deg(p)<=D), default=0)==d)
            assert first+correction == scale*target
            checks['layers'] += 1
        assert collisions <= len(hs)*(len(hs)-1)
        checks['ordered_collisions'] += collisions
    assert all(checks[k] for k in ('ordered_collisions','noncomplete','mu_mask_needed',
                                    'large_square_tail','crt_shared','nonzero_bad_layers',
                                    'nonzero_corrections'))
    print(f'q={q} n={n} D={D} k=2,3 incompatible_CRT=pass',dict(checks))
    mul.cache_clear()

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    run(2,9,3)
    run(4,6,2)
    print('Finite mixed identities passed. No asymptotic claim is tested.')
