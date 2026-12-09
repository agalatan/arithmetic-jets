"""Finite semigroup checks and exact elimination on a genus-one example."""

from fractions import Fraction
from itertools import combinations

from verify_pole_gaps import sum_closed


def generated(orders, stop):
    reachable = {0}
    for k in range(1, stop):
        if any(k - d in reachable for d in orders):
            reachable.add(k)
    return reachable


def verify_pole_generators():
    checked = 0
    for g in range(14):
        for subset in combinations(range(1, 14), g):
            gaps = set(subset)
            if not sum_closed(gaps):
                continue
            orders = set(range(1, 2*g + 2)) - gaps
            assert len(orders) == g + 1
            # One full block beyond the gaps suffices. Adding the smallest
            # generator repeatedly covers every later block.
            stop = max(gaps, default=-1) + 1 + min(orders)
            assert generated(orders, stop) == set(range(stop)) - gaps
            checked += 1
    assert checked == 277

    for g in range(1, 33):
        gaps = set(range(1, 2*g, 2))
        smaller = set(range(1, 2*g + 1)) - gaps
        assert sum_closed(gaps) and 2*g + 1 not in generated(smaller, 2*g + 2)

    # On y² = x³ - x, the normal basis is 1, x, y, x², xy, ... . Index
    # coefficients by pole order (x has order 2, y has order 3). Start with
    # 1 + 2x and -1 + 2x + 3y, then multiply by 1 + 2x at each two-order step.
    products = {0: [1], 2: [1, 0, 2], 3: [-1, 0, 2, 3]}
    for k in range(4, 21):
        f = products[k - 2]
        products[k] = [a + 2*b for a, b in zip(f + [0, 0], [0, 0] + f)]

    # Recover each basis monomial by successively cancelling its leading term.
    for k in products:
        remainder = [0] * k + [1]
        while remainder:
            f = products[len(remainder) - 1]
            scale = Fraction(remainder[-1], f[-1])
            remainder = [a - scale*b for a, b in zip(remainder, f)]
            assert remainder.pop() == 0
            while remainder and not remainder[-1]:
                remainder.pop()


if __name__ == "__main__":
    verify_pole_generators()
