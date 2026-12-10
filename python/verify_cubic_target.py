"""Independent exact enumeration of the polynomial-box target bound in characteristic two."""

from collections import Counter


def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c


def rem(a, p):
    while a.bit_length() >= p.bit_length():
        a ^= p << (a.bit_length() - p.bit_length())
    return a


def split1(a):
    return sum(((a >> i) & 1) << (i//2) for i in range(1,a.bit_length(),2))


def check_prime(P):
    t = P.bit_length()-1
    q = 1 << t
    m = mul(P, 3)
    d_poly = mul(P, 2)
    table = [[rem(mul(x,y),P) for y in range(q)] for x in range(q)]
    inv = dict((x,table[x].index(1)) for x in range(1,q))
    sqrt = [next(y for y in range(q) if table[y][y]==x) for x in range(q)]
    sigma = sqrt[sqrt[rem(2,P)]]
    d = rem(split1(d_poly),P)
    d2 = table[d][d]
    assert d and rem(split1(m),P)
    def sign(z):
        x, trace = z, 0
        for _ in range(t):
            trace ^= x
            x = table[x][x]
        assert trace in (0,1)
        return 1-2*trace
    def phase(U):
        den = sqrt[rem(U,P)]
        if den==0:
            return 0
        b = rem(split1(U),P)^table[sigma][d]
        return sign(table[table[table[b][b]][b]][inv[table[d2][den]]])
    count = 0
    for length in [t-1,t,t+1]:
        coords = Counter(rem(split1(mul(m,u)),P) for u in range(1<<length))
        assert len(coords)==1<<min(t,length)
        assert set(coords.values())=={1<<max(0,length-t)}
        if length<t:
            continue
        for rank in range(1,min(3,t)+1):
            for eta in range(q):
                corners = [table[eta^v][eta^v]^mul(P,(5*v+3)%q) for v in range(1<<rank)]
                total = 0
                for u in range(1<<length):
                    val = 1
                    for c in corners:
                        val *= phase(c^mul(m,u))
                    total += val
                assert total**2 <= (1 << (2*(length-t))) * 4*q
                if eta < (1<<rank):
                    assert total==0
                count += 1
    assert inv[1] == 1  # V={0,1}: totalized reciprocal sum at eta=0 is 1.
    # Sum on the whole coefficient box, directly and by Euclidean remainders.
    for width in (2*t,2*t+1):
        # The following three-step derivative uses independent pole shifts for t>=3.
        rank = min(3,t)
        corners = [table[v][v] for v in range(1<<rank)]
        signs = []
        for x in range(1<<width):
            val = 1
            for c in corners:
                val *= phase(c^mul(3,x))
            signs.append(val)
        quotient_size = 1 << (width-t)
        class_sums = [sum(signs[r^mul(P,u)] for u in range(quotient_size)) for r in range(q)]
        assert sum(class_sums) == sum(signs)
        assert sum(signs)**2*q <= 4*(1<<(2*width))
        assert all(x*x <= 4*q*quotient_size**2 for x in class_sums)
    return count


if __name__ == '__main__':
    cases = [(p,check_prime(p)) for p in [7,11,19,37,67]]
    print('prime and number of complete translated-corner sums:',cases)
    print('PASS',sum(c for _,c in cases))
