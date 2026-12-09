"""Check unnormalized multiplicative projective heights for Q ⊂ Q(i) exactly."""

from fractions import Fraction
from functools import reduce
from itertools import product
from math import lcm


def rational_height(xs):
    # In a chart with one coordinate 1, the least common denominator gives
    # primitive integral coordinates.
    pivot = next((x for x in xs if x), None)
    if pivot is None:
        return 1
    chart = [x / pivot for x in xs]
    return max(map(abs, chart)) * lcm(*(x.denominator for x in chart))


def norm(z):
    a, b = z
    return a*a + b*b


def gaussian_gcd(x, y):
    while norm(y):
        a, b = x
        c, d = y
        # Round the real and imaginary parts of x/y to the nearest integers.
        u = round(Fraction(a*c + b*d, norm(y)))
        v = round(Fraction(b*c - a*d, norm(y)))
        r = (a - u*c + v*d, b - u*d - v*c)
        assert norm(r) < norm(y)
        x, y = y, r
    return x


def gaussian_height(zs):
    denominator = lcm(*(t.denominator for z in zs for t in z))
    ints = [(int(a * denominator), int(b * denominator)) for a, b in zs]
    common = norm(reduce(gaussian_gcd, ints, (0, 0)))
    # The complex place has weight two. Finite places remove the common ideal norm.
    return Fraction(max(map(norm, ints)), common) if common else 1


def verify_height_field():
    # Equal norms need not mean a common prime. The next pair does share 2+i.
    assert gaussian_height([(2, 1), (2, -1)]) == 5
    assert gaussian_height([(2, 1), (3, -1)]) == 2
    grid = (Fraction(0), Fraction(-3, 2), Fraction(2, 3), Fraction(1, 5), Fraction(4))
    scales = [(1, 0), (1, 1), (2, -1), (Fraction(-3, 4), Fraction(1, 6))]
    for xs in product(grid, repeat=3):
        h = rational_height(xs)
        dh = rational_height([x - y for x in xs for y in xs])
        for a, b in scales:
            zs = [(a*x, b*x) for x in xs]
            assert gaussian_height(zs) == h**2
            diffs = [(x - u, y - v) for x, y in zs for u, v in zs]
            assert gaussian_height(diffs) == dh**2


if __name__ == "__main__":
    verify_height_field()
