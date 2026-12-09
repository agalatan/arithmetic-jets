"""Exact factorization and root-difference checks over Q and Q(i)."""

from fractions import Fraction as Q
from itertools import permutations

from verify_height_field import gaussian_height, rational_height


def expand(roots):
    """Multiply X - (u + iv) in ascending coefficient order over Q(i)."""
    coeffs = [(1, 0)]
    for u, v in roots:
        coeffs = [(c - a*u + b*v, d - a*v - b*u)
                  for (a, b), (c, d) in zip(coeffs + [(0, 0)], [(0, 0)] + coeffs)]
    return coeffs


def check(roots, polynomial):
    """Return exp(2 times normalized log height), keeping both fields exact."""
    values = set()
    for order in set(permutations(roots)):
        assert expand(order) == [(c, 0) for c in polynomial]
        diffs = [(x - u, y - v) for x, y in order for u, v in order]
        values.add(gaussian_height(diffs))
        if all(y == 0 for _, y in order):
            xs = [Q(x) for x, _ in reversed(order)]
            values.add(rational_height([x - u for x in xs for u in xs]) ** 2)
    height, = values
    return height


def verify_root_height():
    assert check((), [1]) == 1
    assert check(((2, 0),) * 3, [-8, 12, -6, 1]) == 1

    # Repeating the first root multiplies the cubic by X + 1/2.
    roots = ((Q(-1, 2), 0), (Q(1, 3), 0), (2, 0))
    h = check(roots, [Q(1, 3), Q(-1, 2), Q(-11, 6), 1])
    repeated = check(roots + roots[:1], [Q(1, 6), Q(1, 12), Q(-17, 12), Q(-4, 3), 1])
    assert h == repeated == 9

    # (X - 2)(X² + 1) and (X - 2)(X² + 1)² split only after adjoining i.
    roots = ((0, 1), (0, -1), (2, 0))
    h = check(roots, [-2, 1, -2, 1])
    repeated = check(roots + roots[:2], [-2, 1, -4, 2, -2, 1])
    assert h == repeated == 5


if __name__ == "__main__":
    verify_root_height()
