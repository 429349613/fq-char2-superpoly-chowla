"""Check centred replacement, masks and signed local averages with exact fractions."""
from fractions import Fraction
from itertools import product


def mean(xs):
    xs = list(xs)
    return sum(xs, Fraction()) / len(xs)


def check(p):
    # Three axes, five rows and four slopes. The fourth column has a
    # nonzero external weight but is discarded by the axis-independent mask.
    axes, rows, slopes = range(3), range(5), range(4)
    masks = [1, 1, 1, 0]

    def kernel(a, b):
        return masks[b] * ((a*a + a*b + b) % 3 - 1)

    def witness(i, a, b):
        return p if (b + 2*i) % 4 == 0 else (2*a + b*i + i) % 3

    def error(i, a, b, c):
        return witness(i, a, b)*witness(i, a, c)-p*p

    samples = list(product(rows, slopes, slopes))
    gram = [[mean(error(i, *z)*error(j, *z) for z in samples) for j in axes] for i in axes]
    variance = mean(mean(error(i, *z) for i in axes)**2 for z in samples)
    assert variance == mean(gram[i][j] for i in axes for j in axes)
    D = max(gram[i][i] for i in axes)
    E = max([Fraction()] + [gram[i][j] for i in axes for j in axes if i != j])
    assert variance <= D / len(axes) + E
    assert D <= 16
    signed = mean(abs(mean(witness(i,a,b)*witness(i,a,c)*kernel(a,b)*kernel(a,c)
                           for a in rows)) for i,b,c in product(axes,slopes,slopes))
    exact_gram = mean(abs(mean(kernel(a,b)*kernel(a,c) for a in rows))
                      for b,c in product(slopes, repeat=2))
    excess = max(Fraction(), p**2*exact_gram-signed)
    assert excess**2 <= variance
    # The means need not coincide with p. No first-moment assumption was used.
    assert any(mean(witness(i,a,b) for a,b in product(rows,slopes)) != p for i in axes)
    return len(samples)


if __name__ == "__main__":
    count = sum(check(p) for p in (Fraction(1,7), Fraction(1,2), Fraction(1)))
    print(f"{count} exact masked row/slope-pair inputs; all variance and signed replacement bounds hold.")
