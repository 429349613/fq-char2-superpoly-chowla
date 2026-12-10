"""Check the parity and both ends of every width block’s linear constraints exactly."""
from fractions import Fraction


CASES = (
    (1, 1, 37000, 205000, 27000, 102000, 12550000, 12500000),
    (2, 3, 22222, 111110, 6172, 54000, 100000, 97700),
    (3, 4, 15384, 76923, 2849, 37000, 8800, 8720),
    (4, 5, 11764, 58823, 1633, 28500, 855, 848),
)
BLOCK = 10**6
DENOMINATOR = 10**9


def slacks(case, w, remainder):
    k, bins, a, b, c, e, inner, requested = case
    n = BLOCK*w+remainder
    radius = a*w+(n+1)%2
    marker, squarefull, rank = b*w, c*w, e*w
    degree = (n+radius)//2
    width = n-degree
    modulus_budget = 2+2*k*squarefull
    assert n+radius == 2*degree+1
    assert width+degree == n
    assert inner > requested
    return (
        marker-radius-1, marker-squarefull-1, degree-k*marker,
        width-k*marker, width-2*marker-modulus_budget,
        width-modulus_budget-degree+marker-rank, marker-rank,
        DENOMINATOR*radius-2*inner*n,
        DENOMINATOR*squarefull-2*inner*n,
        DENOMINATOR*marker-2*inner*(8**bins)*n,
        DENOMINATOR*rank-inner*(8**bins)*n,
    )


if __name__ == "__main__":
    # At fixed parity every displayed slack is affine in the quotient and
    # remainder, since the block and all axis slopes are even.
    for case in CASES:
        for remainder in (0, 1, BLOCK-2, BLOCK-1):
            base = slacks(case, BLOCK, remainder)
            following = slacks(case, BLOCK+1, remainder)
            assert all(s >= 0 for s in base)
            assert all(t >= s for s, t in zip(base, following))
        print(f"k={case[0]} rate={Fraction(case[-1], DENOMINATOR)} verified for n >= {BLOCK**2}")
