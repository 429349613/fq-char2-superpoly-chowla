"""Exact finite character sums for the Kornblum boundary argument over F2 and F4."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from verify_marked_prime_moments import Ring


def check(width, exponent, final_degree):
    ring = Ring(width)
    q = ring.q
    if q == 2:
        modulus_degree = 3
        # X+1 generates the four invertible residues modulo X^3.
        unit_log = {1: 0, 3: 1, 5: 2, 7: 3}

        def chi(f):
            v = f % 8
            return (1j)**(exponent*unit_log[v]) if v in unit_log else 0
    else:
        modulus_degree = 2

        def chi(f):
            a, b = f % q, (f // q) % q
            if not a:
                return 0
            inverse = next(c for c in range(1, q) if ring.scalar(a, c) == 1)
            v = ring.scalar(b, inverse)
            trace = v ^ ring.scalar(v, v)
            assert trace in (0, 1)
            return (-1)**trace

    for a in range(q**modulus_degree):
        for b in range(q**modulus_degree):
            assert chi(ring.mul(a,b)) == chi(a)*chi(b)
    primes = [()] + [ring.irreducibles(n) for n in range(1, final_degree+1)]
    coeffs = [sum(chi(f) for f in ring.monics(n)) for n in range(final_degree+1)]
    assert coeffs[0] == 1
    assert not any(coeffs[modulus_degree:])
    trace = [0]
    for n in range(1, final_degree+1):
        trace.append(sum(d*chi(p)**(n//d) for d in range(1,n+1) if n%d==0 for p in primes[d]))
        second = sum(d*chi(p)**(2*(n//d)) for d in range(1,n+1) if n%d==0 for p in primes[d])
        assert n*coeffs[n] == sum(trace[j]*coeffs[n-j] for j in range(1,n+1))
        for w in (1,1j,-1,-1j):
            scalar = (w**n*trace[n]).real
            assert 3*q**n + 4*scalar + (w**(2*n)*second).real >= 0
        omitted = trace[n] - n*sum(chi(p) for p in primes[n])
        assert int(omitted.real)**2 + int(omitted.imag)**2 <= n*n*q**n
    if all(chi(p) in (0,1,-1) for layer in primes for p in layer):
        for sign in (-1,1):
            evaluation = sum(Fraction(int(c.real)*sign**j,q**j) for j,c in enumerate(coeffs))
            assert evaluation > 0
            for n in range(modulus_degree, final_degree+1):
                coefficient = sum(q**(n-j)*sign**j*int(coeffs[j].real) for j in range(n+1))
                assert coefficient == q**n*evaluation and coefficient > 0
    return 4*final_degree


if __name__=="__main__":
    tests = check(1,1,9)+check(1,2,9)+check(2,1,5)
    print(f"{tests} rotated 3-4-1 checks; complete character sums, Newton traces and real edges verified.")
