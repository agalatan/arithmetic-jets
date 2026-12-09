"""Finite-field models for counting geometric points above closed marks."""

from itertools import combinations


def square(a: int) -> int:
    """Frobenius in F₂[T]/(T⁶ + T + 1), with binary polynomial coefficients."""
    value = sum(((a >> i) & 1) << (2 * i) for i in range(6))
    while value.bit_length() > 6:
        value ^= 0b1000011 << (value.bit_length() - 7)
    return value


def verify_split_degree() -> None:
    orbits = set()
    for a in range(64):
        x = a
        orbit = set()
        for _ in range(6):
            orbit.add(x)
            x = square(x)
        assert x == a
        orbits.add(frozenset(orbit))
    assert sorted(map(len, orbits)) == [1, 1, 2, 3, 3] + [6] * 9

    # Count rational points independently by fixed points of each Frobenius power.
    for degree in (1, 2, 3, 6):
        fixed = set()
        for a in range(64):
            x = a
            for _ in range(degree):
                x = square(x)
            if x == a:
                fixed.add(a)
        assert len(fixed) == 2**degree
        for size in range(len(orbits) + 1):
            for support in combinations(orbits, size):
                geometric = set().union(*support)
                total_degree = sum(map(len, support))
                assert len(geometric) == total_degree
                rational = geometric & fixed
                split = all(degree % len(o) == 0 for o in support)
                assert (len(rational) == total_degree) == split
                assert len(rational) == sum(len(o) for o in support if degree % len(o) == 0)


if __name__ == "__main__":
    verify_split_degree()
