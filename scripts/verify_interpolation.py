# scripts/verify_interpolation.py
"""Cross-check finite jet quotients using exact integer lattices and determinantal divisors."""

from functools import cache
from itertools import combinations
from math import factorial, gcd, lcm, prod
from pathlib import Path

from check_tex_sync import collect_lean_declarations, collect_tex_citations


@cache
def factors(n: int) -> dict[int, int]:
    """Prime exponents of a positive integer in the small test configurations."""
    assert n > 0
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def core(d, m):
    return prod(p ** max(0, v - m) for p, v in factors(abs(d)).items())


def check_jet(sites, values, m):
    for i, j in combinations(range(len(sites)), 2):
        assert (values[i] - values[j]) % core(sites[i] - sites[j], m) == 0


def jet_basis(sites, m):
    """Triangular basis by generalized CRT in the supplied, arbitrary site order."""
    basis = []
    for j, x in enumerate(sites):
        # The least positive value after j initial zeros is the LCM of the moduli.
        col = [0] * j + [lcm(*(core(x - y, m) for y in sites[:j]))]
        for z in sites[j + 1:]:
            r, modulus = 0, 1
            for y, value in zip(sites, col):
                d = core(z - y, m)
                g = gcd(modulus, d)
                assert (value - r) % g == 0
                t = (value - r) // g * pow(modulus // g, -1, d // g)
                r += modulus * (t % (d // g))
                modulus *= d // g
            col.append(r)
        check_jet(sites, col, m)
        basis.append(col)
    return basis


def determinant(rows):
    if not rows:
        return 1
    return sum((-1) ** j * x * determinant([r[:j] + r[j + 1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def lattice_factors(sites, m):
    """Write monomials in the jet basis, then take gcds of all k-rowed minors."""
    n = len(sites)
    basis = jet_basis(sites, m)
    matrix = []
    for degree in range(n):
        row = []
        for i, x in enumerate(sites):
            residual = x ** degree - sum(a * b[i] for a, b in zip(row, basis))
            a, rem = divmod(residual, basis[i][i])
            assert rem == 0
            row.append(a)
        matrix.append(row)
    result = []
    prev = 1
    for k in range(1, n + 1):
        choices = list(combinations(range(n), k))
        divisor = gcd(*(determinant([[matrix[i][j] for j in cols] for i in rows])
                        for rows in choices for cols in choices))
        assert divisor and divisor % prev == 0
        result.append(divisor // prev)
        prev = divisor
    return tuple(result)


def greedy_factors(sites, m):
    """Compute factors and check each normalized column on *all* pairs."""
    primes = {p for x, y in combinations(sites, 2) for p in factors(abs(x - y))}
    result = [1] * len(sites)
    for p in primes:
        def cost(x, selected):
            vals = [factors(abs(x - y)).get(p, 0) for y in selected]
            return sum(vals) - max(max(vals, default=0) - m, 0)

        selected = []
        remaining = list(sites)
        last = 0
        while remaining:
            x = min(remaining, key=lambda x: cost(x, selected))
            e = cost(x, selected)
            assert last <= e
            last = e
            scale = p ** e
            result[len(selected)] *= scale
            col = [prod(z - y for y in selected) for z in sites]
            assert all(v % scale == 0 for v in col)
            check_jet(sites, [v // scale for v in col], m)
            remaining.remove(x)
            selected.append(x)
        assert last == max(cost(x, set(sites) - {x}) for x in sites)
    return tuple(result)


def grid_factors(n, m):
    return tuple(factorial(j) // lcm(*(core(k, m) for k in range(1, j + 1)))
                 for j in range(n))


def verify_interpolation():
    supplement = Path(__file__).resolve().parents[1] / "docs" / "Interpolation.tex"
    citations = collect_tex_citations(supplement)
    decls = collect_lean_declarations()
    missing = [name for name in citations if f"ArithmeticJets.Interpolation.{name}" not in decls]
    if not citations or missing:
        raise RuntimeError(f"Check Lean citations in {supplement.name}: {missing}")

    # Compare against a calculation independent of greedy ordering and Newton products.
    cases = [s for n in range(6) for s in combinations(range(-3, 5), n)]
    cases += [(-72, -8, -2, 7, 16, 112), (81, 3, 0, -27, -9),
              (17, -47, 33, 1, 49), (0, 6, 18), (2, 5, 25, -10, 125)]
    for m in range(4):
        for sites in cases:
            expected = lattice_factors(sites, m)
            assert greedy_factors(sites, m) == expected, (sites, m, expected)
            assert greedy_factors(sites[::-1], m) == expected, (sites, m, expected)
            # For finite abelian groups of equal presentation length, an embedding
            # is equivalent to termwise divisibility of the sorted Smith factors.
            assert all(y % x == 0 for x, y in zip(grid_factors(len(sites), m), expected))
            if sites:
                small = greedy_factors(sites[1:], m)
                assert expected[-1] % (small[-1] if small else 1) == 0
    for a in range(1, 41):
        for b in range(1, 41):
            c, g = a + b, gcd(a, b)
            sites = (0, a, c)
            r = prod(factors(a * b * c))
            assert lattice_factors(sites, 1) == (1, prod(factors(g)), g * r)
            if g == 1:
                d = a * b * c // r
                w = [c * (u - t) - a * (v - t) for t, u, v in jet_basis(sites, 1)]
                assert all(x % d == 0 for x in w)
                assert gcd(r, *(x // d for x in w)) == 1
    for m in range(5):
        for n in range(16):
            assert greedy_factors(tuple(range(n)), m) == grid_factors(n, m)
    first = lattice_factors((0, 1, 2, 8, 18), 1)
    second = lattice_factors((0, 1, 2, 9, 17), 1)
    assert first == (1, 1, 2, 12, 14280) and second == (1, 1, 2, 6, 28560)
    assert prod(first) == prod(second) == 342720
    assert lattice_factors((0, 1, 2, 4, 8, 16), 1) == (1, 1, 2, 12, 336, 40320)
    print(f"Finite interpolation verified on {4 * len(cases)} lattice cases, "
          "1600 triples and 80 grids.")


if __name__ == "__main__":
    verify_interpolation()
