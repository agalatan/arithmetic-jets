"""Finite checks for the conductor bound on additive sets of pole orders."""

from collections import Counter
from itertools import combinations


def sum_closed(gaps):
    # Larger summands cannot land in a gap, so this finite test is exact.
    orders = set(range(max(gaps, default=0) + 1)) - gaps
    return all(a + b not in gaps for a in orders for b in orders)


def verify_pole_gaps():
    # Exhaust every subset of {1, ..., 13}, without assuming a genus-dependent cutoff.
    counts = Counter()
    for genus in range(14):
        for subset in combinations(range(1, 14), genus):
            gaps = set(subset)
            if sum_closed(gaps):
                counts[genus] += 1
                conductor = max(gaps, default=-1) + 1
                assert conductor <= 2 * genus
    assert [counts[g] for g in range(8)] == [1, 1, 2, 4, 7, 12, 23, 39]

    for g in range(1, 33):
        # Both families attain the largest possible gap.
        for gaps in (set(range(1, 2*g, 2)), set(range(1, g)) | {2*g - 1}):
            assert sum_closed(gaps) and len(gaps) == g and max(gaps) == 2*g - 1

        # Moving the last gap up by one keeps the genus but loses g + g.
        broken = set(range(1, g)) | {2*g}
        assert len(broken) == g and g not in broken and max(broken) == 2*g
        assert not sum_closed(broken)


if __name__ == "__main__":
    verify_pole_gaps()
