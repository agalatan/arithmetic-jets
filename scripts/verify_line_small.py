"""Exact rational checks for the small-degree line reduction."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import gcd, lcm


def difference_height(roots):
    """Multiplicative height of all ordered differences, including zero diagonals."""
    diffs = [x - y for x in roots for y in roots]
    denominator = lcm(*(x.denominator for x in diffs))
    coords = [abs(int(x * denominator)) for x in diffs]
    common = gcd(*coords)
    return max(coords) // common if common else 1


def verify_line_small():
    grid = tuple(map(Fraction, ("-5/3", "-1", "0", "1/2", "1", "7/4")))
    for n in range(4):
        for roots in combinations_with_replacement(grid, n):
            h = difference_height(roots)
            assert (h == 1) == (len(set(roots)) <= 2)
            for order in set(permutations(roots)):
                assert difference_height(order) == h
                if n != 3 or order[0] == order[1]:
                    continue
                a, b, c = order
                z = (c - a) / (b - a)
                # For z = u/v in lowest terms, (v, u, v-u) is already primitive.
                u, v = z.as_integer_ratio()
                assert max(v, abs(u), abs(v - u)) == h

    # Over Q the discriminant term vanishes. For X³ - X the difference height
    # attains the example bound with S = {2}, prime coefficient 1 and B = 0.
    assert difference_height(tuple(map(Fraction, (-1, 0, 1)))) == 2


if __name__ == "__main__":
    verify_line_small()
