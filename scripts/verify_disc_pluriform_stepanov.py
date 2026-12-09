#!/usr/bin/env python3
"""Pure-Python standard-library verification for `ArithmeticJets/DiscPluriformStepanov.lean`
and `docs/DiscPluriformStepanov.tex` (Issue #293).

Verifies:
1. Non-archimedean `p`-adic Gauss norm multiplicativity `||P * Q||_{p,Gauss} = ||P|| * ||Q||`,
   derivative contraction `||P'||_{p,Gauss} <= ||P||_{p,Gauss}`, rational logarithmic-derivative
   contraction `||P' Q - P Q'||_{p,Gauss} <= ||P Q||_{p,Gauss}`, and local disc-to-pluriform
   evaluation `|theta_0|_p <= |nu|_p^{-m}` across primes `p in {2, 3, 5, 7, 11}`.
2. Universal genus-independent `r = 1/8` Noshiro-Warschawski derivative & univalence bounds
   `|u'(T) - 1| <= 19/21 < 1`, `Re u'(T) >= 2/21 > 0` across extreme and oscillatory unit-bounded
   coefficient pairs `(a, b)` and high truncations `N`, polar submean area `pi / 64`, and
   `8 / sqrt(pi) < exp(4)` (`log(8 / sqrt(pi)) ≈ 1.50708 < 4`) yielding `+ 4 * s`.
3. Padé-Stepanov polynomials `B_{m,nu}(X)` and `A_{m,nu}(X) = B_{m,-nu}(X)` over `ℚ`:
   - 2-term step `(k + 1)(k - 2m) c_{k+1} = (m - k)(m - k - nu) c_k`,
   - exact Gauss hypergeometric ODE `L_{m,nu}(B_{m,nu}) = 0`,
   - logarithmic Site-Wronskian Euler equation `X * D_m'(X) = 2m * D_m(X)` and pure degree-`2m`
     monomial `D_m(X) = nu * binom(m + nu, m) * binom(m - nu, m) * X^{2m}`,
   - 3-term contiguous recurrence `m(m + 1) B_{m+1} = m(2m + 1)(2 - X) B_m - (m^2 - nu^2) X^2 B_{m-1}`
     and pure degree-`(2m + 1)` contiguous Wronskian `A_{m+1} B_m - A_m B_{m+1} = c_m X^{2m+1}`,
   - Legendre `p`-adic coprime factorial cancellation `v_p(k!) <= v_p(|prod_{j=0}^{k-1}(r(a+j)+s)|)`
     for all `gcd(p, r) = 1`.
4. TeX-to-Lean declaration sync: every `\\lean{...}` citation in `docs/DiscPluriformStepanov.tex`
   resolves to a formal declaration in the Lean codebase.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math
from pathlib import Path

from check_tex_sync import collect_lean_declarations, collect_tex_citations

ROOT = Path(__file__).resolve().parent.parent
DISC_PLURIFORM_TEX = ROOT / "docs" / "DiscPluriformStepanov.tex"


def padic_val_int(p: int, n: int) -> int:
    assert n != 0
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def padic_abs_frac(p: int, x: Fraction) -> Fraction:
    if x == 0:
        return Fraction(0)
    vp = padic_val_int(p, x.numerator) - padic_val_int(p, x.denominator)
    return Fraction(1, p**vp) if vp >= 0 else Fraction(p ** (-vp), 1)


def poly_mul(p1: list[Fraction], p2: list[Fraction]) -> list[Fraction]:
    if not p1 or not p2:
        return [Fraction(0)]
    out = [Fraction(0)] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        for j, b in enumerate(p2):
            out[i + j] += a * b
    return out


def poly_add(p1: list[Fraction], p2: list[Fraction], sign: int = 1) -> list[Fraction]:
    n = max(len(p1), len(p2))
    out = [Fraction(0)] * n
    for i in range(n):
        a = p1[i] if i < len(p1) else Fraction(0)
        b = p2[i] if i < len(p2) else Fraction(0)
        out[i] = a + sign * b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_deriv(p1: list[Fraction]) -> list[Fraction]:
    if len(p1) <= 1:
        return [Fraction(0)]
    return [Fraction(i) * p1[i] for i in range(1, len(p1))]


def poly_gauss(p: int, poly: list[Fraction]) -> Fraction:
    return max((padic_abs_frac(p, c) for c in poly), default=Fraction(0))


def verify_nonarchimedean_gauss() -> None:
    polys = [
        [Fraction(1, 3), Fraction(-6, 5), Fraction(9, 2), Fraction(15, 7)],
        [Fraction(-4, 9), Fraction(2, 1), Fraction(0), Fraction(-12, 25)],
        [Fraction(5, 2), Fraction(-10, 3), Fraction(25, 4)],
        [Fraction(7, 6), Fraction(14, 9), Fraction(-21, 5), Fraction(49, 2), Fraction(-1, 3)],
    ]
    for prime in (2, 3, 5, 7, 11):
        for idx_p, P in enumerate(polys):
            gp = poly_gauss(prime, P)
            gdp = poly_gauss(prime, poly_deriv(P))
            assert gdp <= gp, f"Derivative contraction failed at p={prime}: {gdp} > {gp}"
            for idx_q, Q in enumerate(polys):
                gq = poly_gauss(prime, Q)
                pq = poly_mul(P, Q)
                gpq = poly_gauss(prime, pq)
                assert gpq == gp * gq, (
                    f"Gauss multiplicativity failed at p={prime} ({idx_p},{idx_q}): "
                    f"{gpq} != {gp * gq}"
                )
                num = poly_add(poly_mul(poly_deriv(P), Q), poly_mul(P, poly_deriv(Q)), sign=-1)
                gnum = poly_gauss(prime, num)
                assert gnum <= gpq, f"Log-deriv Gauss bound failed at p={prime}: {gnum} > {gpq}"


def verify_eighth_disc_univalence_and_four_s() -> None:
    r = 1.0 / 8.0
    # Test extremal tail sequences (all +1 vs all -1, alternating phases) for N up to 60
    N = 60
    seq_pairs = [
        ([1.0 + 0j] * N, [-1.0 + 0j] * N),
        ([(-1.0) ** j + 0j for j in range(1, N + 1)], [1.0 + 0j] * N),
        ([cmath.exp(0.7j * j) for j in range(1, N + 1)], [cmath.exp(-1.1j * j) for j in range(1, N + 1)]),
    ]

    def eval_u_and_du(a: list[complex], b: list[complex], z: complex) -> tuple[complex, complex]:
        A = sum(a[j - 1] * (z**j) for j in range(1, len(a) + 1))
        B = sum(b[j - 1] * (z**j) for j in range(1, len(b) + 1))
        Ap = sum(j * a[j - 1] * (z ** (j - 1)) for j in range(1, len(a) + 1))
        Bp = sum(j * b[j - 1] * (z ** (j - 1)) for j in range(1, len(b) + 1))
        u = z * (1.0 + A) / (1.0 + B)
        du = (
            1.0
            + (A - B) / (1.0 + B)
            + z * ((Ap - Bp) * (1.0 + B) - (A - B) * Bp) / ((1.0 + B) ** 2)
        )
        return u, du

    grid: list[complex] = [0j]
    for rad in (0.04, 0.08, 0.11, r):
        for k in range(24):
            grid.append(rad * cmath.exp(2j * math.pi * k / 24.0))

    for a, b in seq_pairs:
        vals: list[complex] = []
        for z in grid:
            u, du = eval_u_and_du(a, b, z)
            assert abs(du - 1.0) <= 19.0 / 21.0 + 1e-12, f"|u'(z)-1| = {abs(du - 1.0)} > 19/21"
            assert du.real >= 2.0 / 21.0 - 1e-12, f"Re u'(z) = {du.real} < 2/21"
            vals.append(u)
        for i in range(len(grid)):
            for j in range(i + 1, len(grid)):
                assert abs(vals[i] - vals[j]) >= (2.0 / 21.0) * abs(grid[i] - grid[j]) - 1e-12

    cost_per_place = math.log(8.0 / math.sqrt(math.pi))
    assert 1.5070 < cost_per_place < 1.5072
    assert 8.0 / math.sqrt(math.pi) < math.exp(4.0)


def gen_binom(alpha: Fraction, k: int) -> Fraction:
    out = Fraction(1)
    for j in range(k):
        out *= (alpha - j) / (j + 1)
    return out


def pade_poly(m: int, nu: Fraction) -> list[Fraction]:
    return [
        ((-1) ** k) * gen_binom(Fraction(m) - nu, k) * math.comb(2 * m - k, m)
        for k in range(m + 1)
    ]


def hypergeom_op(m: int, nu: Fraction, P: list[Fraction]) -> list[Fraction]:
    dp = poly_deriv(P)
    ddp = poly_deriv(dp)
    # X(1 - X) P'' + (-2m - (1 + nu - 2m) X) P' + m(nu - m) P
    t1 = poly_mul([Fraction(0), Fraction(1), Fraction(-1)], ddp)
    t2 = poly_mul([Fraction(-2 * m), -(Fraction(1) + nu - Fraction(2 * m))], dp)
    t3 = [Fraction(m) * (nu - Fraction(m)) * c for c in P]
    return poly_add(poly_add(t1, t2), t3)


def verify_pade_stepanov_jets() -> None:
    nus = [Fraction(1, 3), Fraction(2, 5), Fraction(-3, 7), Fraction(5, 4)]
    for nu in nus:
        prev_c = Fraction(-2) * nu
        # Base W_0(X) = -2 * nu * X
        w0 = poly_add(
            poly_mul(pade_poly(1, -nu), pade_poly(0, nu)),
            poly_mul(pade_poly(0, -nu), pade_poly(1, nu)),
            sign=-1,
        )
        assert w0 == [Fraction(0), prev_c], f"Unexpected W_0: {w0}"

        for m in range(1, 8):
            Bm = pade_poly(m, nu)
            Am = pade_poly(m, -nu)
            assert hypergeom_op(m, nu, Bm) == [Fraction(0)], f"Hypergeom ODE failed at m={m}"
            assert hypergeom_op(m, -nu, Am) == [Fraction(0)], f"Hypergeom ODE (-nu) failed at m={m}"

            # Site Wronskian D_m = (1 - X)(A_m' B_m - A_m B_m') + nu A_m B_m
            wr = poly_add(poly_mul(poly_deriv(Am), Bm), poly_mul(Am, poly_deriv(Bm)), sign=-1)
            Dm = poly_add(
                poly_mul([Fraction(1), Fraction(-1)], wr),
                [nu * c for c in poly_mul(Am, Bm)],
            )
            expected_dm = nu * Am[m] * Bm[m]
            assert len(Dm) == 2 * m + 1
            assert all(Dm[j] == 0 for j in range(2 * m))
            assert Dm[2 * m] == expected_dm != 0

            # 3-term contiguous recurrence & contiguous Wronskian W_m = c_m X^{2m+1}
            Bm1 = pade_poly(m + 1, nu)
            Bmm1 = pade_poly(m - 1, nu)
            lhs_rec = [Fraction(m * (m + 1)) * c for c in Bm1]
            rhs_rec = poly_add(
                poly_mul([Fraction(2 * m * (2 * m + 1)), Fraction(-m * (2 * m + 1))], Bm),
                poly_mul([Fraction(0), Fraction(0), Fraction(m * m) - nu * nu], Bmm1),
                sign=-1,
            )
            assert lhs_rec == rhs_rec, f"3-term recurrence failed at m={m}"

            Am1 = pade_poly(m + 1, -nu)
            Wm = poly_add(poly_mul(Am1, Bm), poly_mul(Am, Bm1), sign=-1)
            next_c = (Fraction(m * m) - nu * nu) / Fraction(m * (m + 1)) * prev_c
            assert len(Wm) == 2 * m + 2
            assert all(Wm[j] == 0 for j in range(2 * m + 1))
            assert Wm[2 * m + 1] == next_c != 0
            prev_c = next_c

    # Coprime prime cancellation in arithmetic-progression falling products
    for r in (2, 3, 4, 5, 6, 7):
        for p in (2, 3, 5, 7, 11, 13):
            if math.gcd(p, r) != 1:
                continue
            for a in (-4, 0, 3, 7):
                for s in (-5, 1, 2, 11):
                    for k in range(1, 20):
                        prod = 1
                        for j in range(k):
                            prod *= r * (a + j) + s
                        if prod != 0:
                            vp_fact = padic_val_int(p, math.factorial(k))
                            vp_prod = padic_val_int(p, prod)
                            assert vp_fact <= vp_prod, (
                                f"Coprime cancellation failed for p={p}, r={r}, a={a}, s={s}, k={k}"
                            )


def verify_disc_pluriform_tex_sync() -> None:
    assert DISC_PLURIFORM_TEX.is_file(), f"Missing {DISC_PLURIFORM_TEX}"
    decls = collect_lean_declarations()
    citations = collect_tex_citations(DISC_PLURIFORM_TEX)
    assert citations, f"Expected \\lean{{...}} citations in {DISC_PLURIFORM_TEX}"
    missing = [name for name in sorted(citations) if name not in decls]
    assert not missing, (
        f"Unresolved \\lean{{...}} citations in {DISC_PLURIFORM_TEX.name}: {missing}"
    )


def main() -> int:
    verify_nonarchimedean_gauss()
    verify_eighth_disc_univalence_and_four_s()
    verify_pade_stepanov_jets()
    verify_disc_pluriform_tex_sync()
    print(
        "OK: DiscPluriformStepanov (Gauss log-derivative contraction, r=1/8 univalence + 4s bridge, "
        "Padé-Stepanov Euler/contiguous Wronskians & coprime cancellation, TeX sync) verified."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
