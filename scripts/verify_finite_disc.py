"""Exact finite Laurent-polynomial models of the finite-place disc product step."""

from fractions import Fraction


def multiply(f, h):
    coefficients = {}
    for i, a in f.items():
        for j, b in h.items():
            coefficients[i + j] = coefficients.get(i + j, 0) + a*b
    return {i: a for i, a in coefficients.items() if a}


def witness(f, k, p):
    # A reduced rational has p-adic absolute value at most one iff p misses its denominator.
    return (min(f) == -k and f[-k] == 1
            and all(a.denominator % p for a in f.values()))


def verify_finite_disc():
    for p in (2, 3, 5, 7):
        assert witness({0: 1}, 0, p)  # The entire genus-zero interval.
        assert not witness({-1: 1, 0: Fraction(1, p)}, 1, p)
        t = Fraction(1, p + 1)
        f, h = {-3: 1, -2: t}, {-2: 1, -1: -t}
        assert witness(f, 3, p) and witness(h, 2, p)
        assert multiply(f, h) == {-5: 1, -3: -t*t}  # The X⁻⁴ terms cancel.

        for g in range(1, 7):
            m = 2*g
            seeds = range(m, 2*m)
            # Every residue class has a seed. Multiplication by the order-m
            # witness advances each class by one block, starting at 4g.
            assert {k % m for k in seeds} == set(range(m))
            forms = {k: {-k: 1, 1-k: (-1)**k * t, 1: p*t} for k in seeds}
            for k in range(m, 8*m + 1):
                if k >= 2*m:
                    forms[k] = multiply(forms[m], forms[k - m])
                assert witness(forms[k], k, p)

    # The ordinary absolute value fails the same coefficient bound.
    unit = {0: 1, 1: 1}
    assert max(map(abs, unit.values())) == 1
    assert multiply(unit, unit)[1] == 2


if __name__ == "__main__":
    verify_finite_disc()
