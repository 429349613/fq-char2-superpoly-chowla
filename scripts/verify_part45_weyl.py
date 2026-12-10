"""Independent finite checks for incomplete trace-cubic sums in characteristic two."""

from collections import Counter


class BinaryField:
    def __init__(self, modulus):
        self.modulus = modulus
        self.order = 1 << (modulus.bit_length() - 1)
        self.elements = range(self.order)
        self.product = [
            [self._multiply(x, y) for y in self.elements] for x in self.elements
        ]
        self.square = [self.product[x][x] for x in self.elements]
        self.cube = [self.product[x][self.square[x]] for x in self.elements]
        self.root = [self.square.index(x) for x in self.elements]
        self.inverse = [0] + [self.product[x].index(1) for x in self.elements if x]
        self.trace = [self._trace(x) for x in self.elements]

    def _multiply(self, x, y):
        value = 0
        while y:
            if y & 1:
                value ^= x
            x <<= 1
            if x & self.order:
                x ^= self.modulus
            y >>= 1
        return value

    def _trace(self, x):
        value = 0
        for _ in range(self.order.bit_length() - 1):
            value ^= x
            x = self.square[x]
        assert value in (0, 1)
        return value


def span(generators):
    values = {0}
    for g in generators:
        values |= {g ^ x for x in values}
    return sorted(values)


def check_field(modulus):
    field = BinaryField(modulus)
    mul, tr = field.product, field.trace
    count = 0
    nontrivial = 0
    for v in range(1, field.order):
        fibres = Counter(
            mul[a][field.square[v]] ^ field.root[mul[a][v]] for a in field.elements
        )
        assert set(fibres.values()) == {2}

    for basis in ([1, 2], [1, 2, 4], [1, 3, 6, 8]):
        box = span(basis)
        for poles in (span([]), span([7]), span([1, 3])):
            for d in (1, 3, 7):
                leading = {}
                for eta in field.elements:
                    if eta in poles:
                        continue
                    a = 0
                    for h in poles:
                        a ^= field.inverse[eta ^ h]
                    leading[eta] = mul[a][field.inverse[field.square[d]]]
                assert max(Counter(leading.values()).values()) <= len(poles)

                energy = 0
                for eta, a in leading.items():
                    b, c, e = field.inverse[eta], field.square[eta], mul[eta][d]
                    total = sum(
                        (-1) ** tr[mul[a][field.cube[w]] ^ mul[b][field.square[w]]
                                   ^ mul[c][w] ^ e]
                        for w in box
                    )
                    energy += total**2
                bound = len(box) * (1 + 2 * len(poles)) * field.order
                assert energy <= bound
                nontrivial += bound < len(leading) * len(box)**2
                count += 1
    assert nontrivial > 0
    return count, nontrivial


if __name__ == "__main__":
    for modulus in (0b10011, 0b100101, 0b1000011):
        cases, nontrivial = check_field(modulus)
        print(f"degree {modulus.bit_length() - 1}: {cases} averages, "
              f"{nontrivial} below the trivial bound")
