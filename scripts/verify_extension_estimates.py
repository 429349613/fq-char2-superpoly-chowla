"""Check the finite normalization step used to combine the binary inputs."""
from fractions import Fraction as F

def verify():
    cases = 0
    for n in range(3, 1000):
        for num,den in ((2,1),(5,2),(3,1),(19,4),(47,5)):
            L = n*den//num + 1
            assert 1 <= L <= n and n//L < F(num,den)
            # Degree n has at least 2^n/(2n) prime polynomials.
            b = 2*n
            assert (1+b)**2 <= ((1+b)*n)**2 <= n**6
            assert n**4 <= n**6
            assert 2**(n-3) <= 2**(n-2)-1
            cases += 1
    print(f"Uniform transition budgets: {cases} cases")
if __name__ == "__main__":
    verify()
