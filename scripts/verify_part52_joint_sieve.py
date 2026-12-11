#!/usr/bin/env python3
"""Exact checks for the joint sieve model and the numerical 3-4-1 gap.

These checks do not prove the quantitative prime progression estimate.
Binary polynomial arithmetic uses bit i for the coefficient of T^i.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod

from verify_part52_rough_probe import divrem, mul


INPUT_BINS = ((2, 3, 7), (11, 13))
INPUT = tuple(p for bin_ in INPUT_BINS for p in bin_)


def weight(bits, bins):
    upper, gap = [], []
    for bin_ in bins:
        hits = sum(bits.get(p, 0) for p in bin_)
        upper.append(1 - hits + comb(hits, 2))
        gap.append(comb(hits, 2))
    w_plus = prod(upper)
    delta = sum(g * prod(upper[:i] + upper[i + 1:]) for i, g in enumerate(gap))
    indicator = int(not any(bits.values()))
    assert w_plus - delta <= indicator <= w_plus
    return w_plus, delta


def degree(p):
    return p.bit_length() - 1


def divides(p, f):
    return int(divrem(f, p)[1] == 0)


def check_models(a, h):
    output = tuple(p for p in INPUT if degree(p) >= 2 and not divides(p, h))
    output_bins = tuple(tuple(p for p in bin_ if p in output) for bin_ in INPUT_BINS)
    assert all(not divides(p, a) for p in output)
    n = sum(map(degree, INPUT))
    observed = Counter()
    for f in range(1 << n, 2 << n):
        bits = tuple(divides(p, f) for p in INPUT)
        out = tuple(divides(p, mul(a, f) ^ h) for p in output)
        observed[bits, out] += 1

    model = {}
    for ei in product((0, 1), repeat=len(INPUT)):
        e = dict(zip(INPUT, ei))
        p_e = prod(Fraction(1, 1 << degree(p)) if e[p] else
                   1 - Fraction(1, 1 << degree(p)) for p in INPUT)
        for oi in product((0, 1), repeat=len(output)):
            o = dict(zip(output, oi))
            probs = {p: Fraction(0) if e[p] else Fraction(1, (1 << degree(p)) - 1)
                     for p in output}
            p_o = prod(probs[p] if o[p] else 1 - probs[p] for p in output)
            if p_o:
                model[ei, oi] = p_e * p_o
    assert {x: Fraction(m, 1 << n) for x, m in observed.items()} == model

    exact_gap = sum(prob * weight(dict(zip(INPUT, ei)), INPUT_BINS)[1]
                    * weight(dict(zip(output, oi)), output_bins)[0]
                    for (ei, oi), prob in model.items())
    v_out = prod(1 - Fraction(1, (1 << degree(p)) - 1) for p in output)
    tilt = {p: 1 / (1 - Fraction(1, (1 << degree(p)) - 1)) if p in output
            else Fraction(1) for p in INPUT}
    p_in = {p: Fraction(1, 1 << degree(p)) for p in INPUT}
    normalizer = prod(1 + p_in[p] * (tilt[p] - 1) for p in INPUT)
    p_tilt = {p: p_in[p] * tilt[p] / (1 + p_in[p] * (tilt[p] - 1)) for p in INPUT}
    tilted_gap = sum(weight(dict(zip(INPUT, ei)), INPUT_BINS)[1]
                     * prod(p_tilt[p] if b else 1 - p_tilt[p]
                            for p, b in zip(INPUT, ei))
                     for ei in product((0, 1), repeat=len(INPUT)))
    assert exact_gap <= 2 * v_out * normalizer * tilted_gap
    print(f"multiplier={a}, shift={h}: {len(model)} exact CRT profiles; gap={exact_gap}")


def check_gap_constants():
    for d in range(1, 1001):
        denominator = 48 * d + Fraction(5 * d, 2) + 4
        assert 4 / denominator > Fraction(1, 14 * d)
        assert Fraction(1, 14 * d) - Fraction(1, 16 * d) == Fraction(1, 112 * d)
    print("3-4-1 numerical margin: 1000 exact rational checks.")


if __name__ == "__main__":
    for a, h in product((1, 19), (1, 6, 7, 11)):
        check_models(a, h)
    check_gap_constants()
