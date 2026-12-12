from fractions import Fraction as F
from itertools import product

lower_f = F(5610375, 10_000_000)
upper_middle = F(4949294, 10_000_000)
upper_switch = F(660262, 10_000_000)
tol = F(1, 100_000)
numerical_surplus = lower_f - upper_middle - upper_switch
fixed_cost = tol/2 + tol + tol
available = numerical_surplus - fixed_cost
budget = F(55, 1_000_000)
transition = F(1, 1_000_000)
assert numerical_surplus == F(819, 10_000_000)
assert available == F(569, 10_000_000)
assert (available - budget - transition)/2 == F(9, 20_000_000)
count = 0
# Check direction and constants with both-sided signed values, different
# normalized scales, and adversarially tight model, switch and repeat bounds.
for s, ordinary_residual, signed_model, e, model_slack in product(
        (F(1,17), F(1), F(97)), range(-6, 7), range(-6, 7),
        (F(-1), F(0), F(1)), (F(0), F(1,100_000))):
    M = (lower_f-upper_middle-tol/2+model_slack)*s
    U = M - ordinary_residual*s/100_000
    scheduled = signed_model*s/100_000
    L = scheduled + e*transition*s
    sw = (upper_switch+tol)*s
    rep = tol*s
    debit = M-U+scheduled
    lower = (U-L-sw-rep)/2
    assert lower == (M-sw-rep-debit-e*transition*s)/2
    if debit <= budget*s:
        assert lower >= s*F(9,20_000_000)
        count += 1
assert count > 0
assert F(5,100_000) > tol/2 and F(5,100_000) <= budget
print(f"Exact rational checks passed: {count} admissible tuples; "
      f"debit budget={budget}; transition allowance={transition}; twin lower coefficient={F(9,20_000_000)}")

# The two old arithmetic premises imply the 16 ppm debit (not conversely
# as free scalar inequalities). Test saturated endpoints, including the
# adverse sign of the transition for this implication.
ppm = F(1, 1_000_000)
old_budget = 16 * ppm
strong_constant = F(1, 50_000)
new_transition = available - old_budget - 2 * strong_constant
assert new_transition == 9 * ppm / 10 > 0
assert tol / 2 + tol + transition == old_budget
old_count = 0
for s, deficit_ppm, signed_ppm, delta_ppm in product(
        (F(1, 17), F(1), F(97)), range(-5, 6), range(-10, 11),
        (F(-1), F(0), F(1))):
    M = (lower_f - upper_middle - tol / 2) * s
    U = M - deficit_ppm * ppm * s
    L = signed_ppm * ppm * s
    B = L + delta_ppm * transition * s
    assert abs(M - U) <= tol / 2 * s and L <= tol * s
    assert abs(B - L) <= transition * s
    assert M - U + B <= old_budget * s
    old_count += 1

# Independently allow any fixed debit at most 16 ppm. The sharper eventual
# transition allowance is used only for this subsequent implication.
strong_count = 0
for s, Dppm, delta in product(
        (F(1, 17), F(1), F(97)), range(-10, 17),
        (-new_transition, F(0), new_transition)):
    assert ((available - Dppm * ppm - delta) * s / 2) >= strong_constant * s
    strong_count += 1
assert 6 * ppm > tol / 2 and 6 * ppm + tol == old_budget
print(f"Separate-to-joint cases={old_count}; 16 ppm lower-bound cases={strong_count}; "
      f"twin lower coefficient={strong_constant}")
