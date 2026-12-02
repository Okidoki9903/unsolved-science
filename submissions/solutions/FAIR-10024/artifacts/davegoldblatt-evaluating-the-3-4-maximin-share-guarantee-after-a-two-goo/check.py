from fractions import Fraction
from itertools import combinations, product

values = (2, 2, 2, 1, 1, 1)
goods = tuple(range(len(values)))
factor = Fraction(3, 4)

def bundle_totals(items, agents):
    for owners in product(range(agents), repeat=len(items)):
        totals = [0] * agents
        for item, owner in zip(items, owners):
            totals[owner] += values[item]
        yield tuple(totals)

full_mms = max(min(totals) for totals in bundle_totals(goods, 3))
original_target = factor * full_mms
assert full_mms == 3 and original_target == Fraction(9, 4)

valid_allocations = 0
for pair in combinations(goods, 2):
    first_value = sum(values[item] for item in pair)
    remaining = tuple(item for item in goods if item not in pair)
    completions = list(bundle_totals(remaining, 2))
    residual_mms = max(min(totals) for totals in completions)
    residual_passes = sum(min(totals) >= factor * residual_mms for totals in completions)
    original_passes = sum(min(first_value, *totals) >= original_target for totals in completions)
    if first_value == 4:
        assert (residual_mms, residual_passes, original_passes) == (2, 8, 0)
    elif first_value == 3:
        assert (residual_mms, original_passes) == (3, 4)
    else:
        assert first_value == 2 and original_passes == 0
    valid_allocations += original_passes

assert valid_allocations == 36
