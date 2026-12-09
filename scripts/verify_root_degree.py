"""Finite permutation models of the factorial bound on splitting-field degree."""

from itertools import permutations
from math import factorial, isqrt


def compose(p, q):
    return tuple(p[i] for i in q)


def generated(*generators):
    identity = tuple(range(len(generators[0])))
    assert all(tuple(sorted(g)) == identity for g in generators)
    group = {identity}
    pending = [identity]
    while pending:
        p = pending.pop()
        for g in generators:
            q = compose(p, g)
            if q not in group:
                group.add(q)
                pending.append(q)
    return group


def action_sizes(group, roots):
    """Restrict to a stable root set and enumerate cosets of its permutation image."""
    image = {tuple(roots.index(g[i]) for i in roots) for g in group}
    kernel = {g for g in group if all(g[i] == i for i in roots)}
    assert len(group) == len(image) * len(kernel)
    n = len(roots)
    cosets = {frozenset(compose(p, g) for g in image) for p in permutations(range(n))}
    assert len(cosets) * len(image) == factorial(n)
    return len(image), len(kernel)


def verify_root_degree():
    # The independent square classes of 2 and 3 give two sign changes in
    # Q(√2, √3). Label the points 1, √2, -√2, √3, -√3 in this order.
    assert all(isqrt(d)**2 != d for d in (2, 3, 6))
    flips = generated((0, 2, 1, 3, 4), (0, 1, 2, 4, 3))
    assert action_sizes(flips, ()) == (1, 4)             # 1
    assert action_sizes(flips, (0,)) == (1, 4)           # X - 1
    assert action_sizes(flips, (1, 2, 3, 4)) == (4, 1)   # (X² - 2)(X² - 3)

    # For X² - 2 the extra sign change of √3 fixes both roots. The ambient
    # extension degree exceeds 2!, while the faithful image has order two.
    assert action_sizes(flips, (1, 2)) == (2, 2)
    assert len(flips) > factorial(2)

    # A noncommuting permutation model attaining the bound on three letters.
    symmetric = generated((1, 0, 2), (1, 2, 0))
    assert action_sizes(symmetric, (0, 1, 2)) == (6, 1)


if __name__ == "__main__":
    verify_root_degree()
