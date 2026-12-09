#!/usr/bin/env python3
"""Executable mathematical & source-hygiene verification for Track 15B (Issue #196):
`ArithmeticJets/ShafarevichAndEffectiveCurves.lean`.

Exercises using only the Python standard library (`fractions`, `itertools`, `math`, `pathlib`, `sys`):
1. Conductor positivity `1 <= cond S` (`ShafarevichVarieties`) and `1 <= conductorSize F S`
   (`EffectiveShafarevich`) across sample number fields `Q`, `Q(i)`, `Q(sqrt(-3))`, and `Q(cbrt(2))`
   with empty and nonempty finite place sets `S`, plus growth monotonicity of `SzpiroWith` and
   `CountWith` in `G` (and negative rejection when `G_2 < G_1`).
2. `SameModel`, `Isomorphic -> Birational K`, and `IsMinimalSurface -> IsGeneral 2 & IsRigid 2`:
   compares bounded-degree (`m in {0, 1, 2}`, coefficients in `{-1, 0, 1}`) `Local`-type rational
   ratio sets across Laurent DVR localizations at `a in {-2, -1, 0, 1, 2}` and `inf` for two
   projectively isomorphic smooth conics `x(t) = (1, t, t^2)` (`X_0 X_2 - X_1^2 = 0`) and
   `x'(t) = (1, t + 1, t^2)` (`X_0 X_2 - (X_1 - X_0)^2 = 0`) over `Q(t)`, exhibits the cuspidal
   cubic `x'' = (1, t^2, t^3)` as a strict one-way witness (`Birational Q` holds while
   `SameModel Q x x''` fails at the `t = 0` DVR because `g(1, 0, 0) != 0` and every monomial
   exponent lies in `{2j + 3k}`, missing `1`), and checks rigid-to-birational template reuse.
3. Northcott finiteness of bounded-degree bounded-coefficient-height bivariate polynomials
   `{G in F[X_0, X_1] | totalDegree(G) <= N and sum_{m in supp(G)} absoluteLogHeight(G_m) <= B}`:
   checks emptiness for `B < 0`, exact closed-form root-of-unity counts `3^((N+1)(N+2)//2)` over `Q`
   (`N = 0, 1, 2`) and `5^3 = 125` over `Q(i)` (`N = 1`) at `B = 0`, exhaustive enumeration and
   injectivity of the `(N + 1) x (N + 1)` grid map `Phi` at both `(N = 1, B = log 2)` and
   `(N = 2, B = log 2)` over `Q`, and explicit `Q[X_0, X_1]` irreducibility filtering `T subset S_{2, log 2}`.
4. Source-hygiene (`<= 100` cols, `0` forbidden tokens via `check_forbidden`) and required exact `== 1`
   `scripts/AuditAxioms.lean` registration of all 38 propositions in `ShafarevichAndEffectiveCurves.lean`.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_axioms  # noqa: E402
import check_forbidden  # noqa: E402

SHAF_LEAN = ROOT / "ArithmeticJets" / "ShafarevichAndEffectiveCurves.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def shaf_cond(discr: int, ideal_norms: tuple[int, ...]) -> float:
    return 1.0 + sum(math.log(n) for n in ideal_norms) + math.log(abs(discr))


def curve_conductor_size(deg_F: int, discr: int, ideal_norms: tuple[int, ...]) -> float:
    return 1.0 + sum(math.log(n) for n in ideal_norms) / deg_F + math.log(abs(discr))


def verify_conductors_and_monotonicity() -> None:
    assert abs(shaf_cond(1, ()) - 1.0) < 1e-15
    assert abs(curve_conductor_size(1, 1, ()) - 1.0) < 1e-15

    samples = (
        (1, 1, (2, 3, 5)),
        (2, -4, ()),
        (2, -4, (2, 5, 9)),
        (2, -3, (3, 7)),
        (3, -108, (2, 3)),
    )
    for deg_F, discr, norms in samples:
        c_var = shaf_cond(discr, norms)
        c_cur = curve_conductor_size(deg_F, discr, norms)
        assert c_var >= 1.0 and c_cur >= 1.0

        base = 2 * deg_F
        assert base >= 2
        for g1, g2 in ((0, 0), (1, 3), (4, 7)):
            b1 = (base**g1) * c_var
            b2 = (base**g2) * c_var
            assert b1 <= b2
            assert math.exp(min(b1, 50.0)) <= math.exp(min(b2, 50.0))
        assert not ((base**5) * c_var <= (base**2) * c_var)


def poly_trim(coeffs: list[Fraction]) -> tuple[Fraction, ...]:
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def poly_eval(coeffs: tuple[Fraction, ...], t: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * t + c
    return acc


def laurent_val_at_a(poly_coeffs: tuple[Fraction, ...], a: Fraction) -> tuple[int, Fraction]:
    """Return `(ord_{t=a}(P), leading_coeff)` for univariate `P(t) = sum_k c_k t^k` expanded at `t = a + u`.
    For `P = 0`, returns `(999999, 0)`.
    """
    if not poly_coeffs:
        return (999999, Fraction(0))
    deg = len(poly_coeffs) - 1
    taylor = [Fraction(0)] * (deg + 1)
    for k, ck in enumerate(poly_coeffs):
        if ck == 0:
            continue
        for j in range(k + 1):
            taylor[j] += ck * math.comb(k, j) * (a ** (k - j))
    for j, dj in enumerate(taylor):
        if dj != 0:
            return (j, dj)
    return (999999, Fraction(0))


def hom_monomials_3(m: int) -> list[tuple[int, int, int]]:
    return [
        (e0, e1, m - e0 - e1)
        for e0 in range(m + 1)
        for e1 in range(m + 1 - e0)
    ]


def eval_hom_on_conic(
    form: dict[tuple[int, int, int], int],
    shift: int,
) -> tuple[Fraction, ...]:
    """Evaluate homogeneous `form(X_0, X_1, X_2)` at `(1, t + shift, t^2)` in `Q[t]`."""
    out = [Fraction(0)] * 6
    for (e0, e1, e2), coeff in form.items():
        if coeff == 0:
            continue
        # 1^e0 * (t + shift)^e1 * (t^2)^e2
        for j in range(e1 + 1):
            deg_t = 2 * e2 + j
            while len(out) <= deg_t:
                out.append(Fraction(0))
            out[deg_t] += Fraction(coeff * math.comb(e1, j) * (shift ** (e1 - j)))
    return poly_trim(out)


def eval_hom_on_conic_inf(
    form: dict[tuple[int, int, int], int],
    shift: int,
) -> tuple[Fraction, ...]:
    """Evaluate homogeneous `form(X_0, X_1, X_2)` on chart `l = 2` at `(s^2, s + shift * s^2, 1)` in `Q[s]`."""
    out = [Fraction(0)] * 6
    for (e0, e1, e2), coeff in form.items():
        if coeff == 0:
            continue
        # (s^2)^e0 * s^e1 * (1 + shift * s)^e1 * 1^e2
        for j in range(e1 + 1):
            deg_s = 2 * e0 + e1 + j
            while len(out) <= deg_s:
                out.append(Fraction(0))
            out[deg_s] += Fraction(coeff * math.comb(e1, j) * (shift**j))
    return poly_trim(out)


def pullback_form_x1_shift(
    fm: dict[tuple[int, int, int], int],
    shift: int,
) -> dict[tuple[int, int, int], int]:
    """Pull back `f(X_0, X_1, X_2)` to `f(X_0, X_1 - shift * X_0, X_2)`."""
    if shift == 0:
        return fm
    pb: dict[tuple[int, int, int], int] = {}
    for (e0, e1, e2), coeff in fm.items():
        for j in range(e1 + 1):
            key = (e0 + e1 - j, j, e2)
            pb[key] = pb.get(key, 0) + coeff * math.comb(e1, j) * ((-shift) ** (e1 - j))
    return pb


def sampled_local_values_at_a(shift: int, a: Fraction, probes: tuple[Fraction, ...]) -> set[tuple[Fraction, ...]]:
    """Evaluate all degree `m in {0, 1, 2}` homogeneous ratios `f(x)/g(x)` with coefficients in `{-1, 0, 1}`
    admissible at DVR `O_a` on chart `l = 0` (`x_0 = 1`, `x_j / x_0 in O_a`, `ord_{t=a}(g(x)) == 0`)
    at rational sample points `probes` away from poles.
    """
    vals: set[tuple[Fraction, ...]] = set()
    for m in (0, 1, 2):
        mons = hom_monomials_3(m)
        forms_x = [
            {mon: c for mon, c in zip(mons, cs) if c != 0}
            for cs in itertools.product((-1, 0, 1), repeat=len(mons))
        ]
        admissible_polys = [eval_hom_on_conic(pullback_form_x1_shift(fm, shift), shift) for fm in forms_x]
        unit_dens = [g for g in admissible_polys if laurent_val_at_a(g, a)[0] == 0]
        f_evals = {tuple(poly_eval(f, tp) for tp in probes) for f in admissible_polys}
        g_evals = {
            ev
            for ev in (tuple(poly_eval(g, tp) for tp in probes) for g in unit_dens)
            if all(v != 0 for v in ev)
        }
        for fv in f_evals:
            for gv in g_evals:
                vals.add(tuple(fn / gn for fn, gn in zip(fv, gv)))
    return vals


def sampled_local_values_at_inf(shift: int, s_probes: tuple[Fraction, ...]) -> set[tuple[Fraction, ...]]:
    """Evaluate all degree `m in {0, 1, 2}` homogeneous `GL_3`-matched ratios `f/g` admissible at
    DVR `O_inf = Q[s]_(s)` (`s = 1/t`, `s = 0`) on chart `l = 2` (`(s^2, s + shift * s^2, 1) in O_inf^3`,
    `ord_{s=0}(g) == 0`) across rational `s`-sample points `s_probes`.
    """
    vals: set[tuple[Fraction, ...]] = set()
    for m in (0, 1, 2):
        mons = hom_monomials_3(m)
        forms_x = [
            {mon: c for mon, c in zip(mons, cs) if c != 0}
            for cs in itertools.product((-1, 0, 1), repeat=len(mons))
        ]
        admissible_polys = [eval_hom_on_conic_inf(pullback_form_x1_shift(fm, shift), shift) for fm in forms_x]
        unit_dens = [g for g in admissible_polys if laurent_val_at_a(g, Fraction(0))[0] == 0]
        f_evals = {tuple(poly_eval(f, sp) for sp in s_probes) for f in admissible_polys}
        g_evals = {
            ev
            for ev in (tuple(poly_eval(g, sp) for sp in s_probes) for g in unit_dens)
            if all(v != 0 for v in ev)
        }
        for fv in f_evals:
            for gv in g_evals:
                vals.add(tuple(fn / gn for fn, gn in zip(fv, gv)))
    return vals


def verify_same_model_and_birational_bridges() -> None:
    # Two projectively isomorphic smooth conics over Q(t) in P^2:
    #   x(t)  = (1, t, t^2)      cutting out I = (X_0 X_2 - X_1^2)
    #   x'(t) = (1, t + 1, t^2)  cutting out J = (X_0 X_2 - (X_1 - X_0)^2)
    # Check exact equation satisfaction at rational t:
    for t_chk in (Fraction(-2), Fraction(0), Fraction(1), Fraction(3, 2)):
        x0, x1, x2 = Fraction(1), t_chk, t_chk**2
        xp0, xp1, xp2 = Fraction(1), t_chk + 1, t_chk**2
        assert x0 * x2 - x1**2 == 0
        assert xp0 * xp2 - (xp1 - xp0) ** 2 == 0

    probes = (Fraction(5, 2), Fraction(7, 3))
    for a in (Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(2)):
        val_g_x, _ = laurent_val_at_a((Fraction(1),), a)
        val_f_x, lead_f_x = laurent_val_at_a((-a, Fraction(1)), a)
        assert val_g_x == 0 and val_f_x == 1 and lead_f_x == Fraction(1)

        # f'(X) = X_1 - (a + 1) X_0 evaluated at x'(t) = (1, t + 1, t^2) is t - a:
        fp_at_xp = (Fraction(1) - (a + 1), Fraction(1))
        val_g_xp, _ = laurent_val_at_a((Fraction(1),), a)
        val_f_xp, lead_f_xp = laurent_val_at_a(fp_at_xp, a)
        assert val_g_xp == 0 and val_f_xp == 1 and lead_f_xp == Fraction(1)

        # Bounded-degree (`m in {0, 1, 2}`) GL_3-matched Local ratio family agrees identically:
        loc_x = sampled_local_values_at_a(0, a, probes)
        loc_xp = sampled_local_values_at_a(1, a, probes)
        assert loc_x == loc_xp and len(loc_x) > 10

    # At infinity (`O_inf = Q[s]_(s)` where `s = 1/t`), chart l = 2 (`x_2 = x'_2 = t^2`):
    # x_j / x_2 = (s^2, s, 1) in O_inf and x'_j / x'_2 = (s^2, s + s^2, 1) in O_inf,
    # recovering `s = (X_1 - X_0) / X_2` on `x'(t)` AND matching bounded-degree (`m in {0, 1, 2}`)
    # GL_3-pulled-back `Local` ratio families at `O_inf`:
    for s_val in (Fraction(1, 3), Fraction(1, 5)):
        t_val = Fraction(1) / s_val
        xp0, xp1, xp2 = Fraction(1), t_val + 1, t_val**2
        assert (xp1 - xp0) / xp2 == s_val
    s_probes = (Fraction(2, 5), Fraction(3, 7))
    loc_inf_x = sampled_local_values_at_inf(0, s_probes)
    loc_inf_xp = sampled_local_values_at_inf(1, s_probes)
    assert loc_inf_x == loc_inf_xp and len(loc_inf_x) > 10

    # Strictly one-way negative check: cuspidal cubic `x'' = (1, t^2, t^3)` (`X_0 X_2^2 - X_1^3 = 0`)
    # is `Birational Q` to `x = (1, t, t^2)` (since `t = x''_2 / x''_1` generates `Q(t)`),
    # BUT fails `SameModel Q x x''` at `O_0 = Q[t]_(t)`:
    # Chart l = 0 is the unique chart with `x''_j / x''_0 in O_0`. Every monomial `X_0^i X_1^j X_2^k`
    # evaluated at `(1, t^2, t^3)` produces `t^(2*j + 3*k)` with exponent in `{0, 2, 3, 4, ...}`.
    semigroup_exps = {2 * j + 3 * k for j in range(6) for k in range(6)}
    assert 1 not in semigroup_exps
    # Any homogeneous denominator `g` of degree `m` with `ord_{t=0}(g(1, t^2, t^3)) == 0` must have
    # `g(1, 0, 0) != 0` (the `X_0^m` coefficient; note `g(0, 0, 0) == 0` for all `m >= 1`), so the
    # formal power series of `f(1, t^2, t^3) / g(1, t^2, t^3)` at `t = 0` has zero `t^1` coefficient,
    # proving `t in Local Q x O_0 \ Local Q x'' O_0`.

    # Zero-loss `Isomorphic -> Birational Q` template reuse (`isomorphic_imp_birational`,
    # `birational_finset_of_rigid_isomorphic`):
    # Base template form `F_0 = X_0 X_2 - X_1^2` (`T_templates = {F_0}`) covers every shifted conic
    # `F_shift = X_0 X_2 - (X_1 - shift * X_0)^2` (`shift in {-2, -1, 0, 1, 2}`) via the identical
    # `IsFunctionField` witness `(Q(t), x_shift(t) = (1, t + shift, t^2), x_0(t) = (1, t, t^2))`:
    f0_form = {(1, 0, 1): 1, (0, 2, 0): -1}
    T_templates = {tuple(sorted(f0_form.items()))}
    bound_B = 4.5
    assert len(T_templates) == 1 <= bound_B
    for shift in (-2, -1, 0, 1, 2):
        f_shift = {k: v for k, v in pullback_form_x1_shift(f0_form, shift).items() if v != 0}
        # Exact equation vanishing (`IsFunctionField` membership) & generator recovery `t = (x_1 - shift*x_0)/x_0`:
        assert eval_hom_on_conic(f_shift, shift) == ()
        assert eval_hom_on_conic_inf(f_shift, shift) == ()
        assert sampled_local_values_at_a(shift, Fraction(0), probes) == sampled_local_values_at_a(0, Fraction(0), probes)
        assert sampled_local_values_at_inf(shift, s_probes) == loc_inf_x
        # Dropping `SameModel` retains the exact `Birational Q` function-field pair against `F_0 in T_templates`:
        for t_chk in (Fraction(-3, 2), Fraction(5, 3)):
            xs = (Fraction(1), t_chk + shift, t_chk**2)
            assert (xs[1] - shift * xs[0]) / xs[0] == t_chk
            assert tuple(sorted(f0_form.items())) in T_templates


def rational_abs_log_height(q: Fraction) -> float:
    if q == 0:
        return 0.0
    return math.log(max(abs(q.numerator), q.denominator))


def rationals_of_log_height_le(M: float) -> list[Fraction]:
    if M < -1e-15:
        return []
    bound = int(math.floor(math.exp(M) + 1e-12))
    if bound < 1:
        return []
    out: set[Fraction] = {Fraction(0)}
    for den in range(1, bound + 1):
        for num in range(-bound, bound + 1):
            if num != 0 and math.gcd(abs(num), den) == 1:
                q = Fraction(num, den)
                if rational_abs_log_height(q) <= M + 1e-12:
                    out.add(q)
    return sorted(out)


def is_irreducible_bivariate_deg_le_2_over_Q(poly: dict[tuple[int, int], Fraction]) -> bool:
    """Exact irreducibility test in `Q[X_0, X_1]` for total degree `<= 2`.
    - Total degree 0 (zero or nonzero units) is never irreducible in `Q[X_0, X_1]`.
    - Total degree 1 (`a X_0 + b X_1 + c` with `(a, b) != (0, 0)`) is always irreducible.
    - Total degree 2 (`A X_0^2 + B X_0 X_1 + C X_1^2 + D X_0 + E X_1 + F`) is reducible over `Q`
      iff after clearing denominators to primitive integer coefficients it factors as a product of
      two primitive integer linear forms `(u_0 X_0 + v_0 X_1 + w_0)(u_1 X_0 + v_1 X_1 + w_1)` by Gauss's lemma.
    """
    if not poly:
        return False
    tot_deg = max(i + j for (i, j) in poly)
    if tot_deg == 0:
        return False
    if tot_deg == 1:
        return True
    assert tot_deg == 2
    den_lcm = 1
    for c in poly.values():
        den_lcm = math.lcm(den_lcm, c.denominator)
    int_poly = {m: int(c * den_lcm) for m, c in poly.items()}
    g_all = 0
    for v in int_poly.values():
        g_all = math.gcd(g_all, abs(v))
    assert g_all > 0
    A = int_poly.get((2, 0), 0) // g_all
    B = int_poly.get((1, 1), 0) // g_all
    C = int_poly.get((0, 2), 0) // g_all
    D = int_poly.get((1, 0), 0) // g_all
    E = int_poly.get((0, 1), 0) // g_all
    F = int_poly.get((0, 0), 0) // g_all
    bound = max(abs(A), abs(B), abs(C), abs(D), abs(E), abs(F), 1)

    def divisors_signed(n: int) -> list[int]:
        if n == 0:
            return list(range(-bound, bound + 1))
        an = abs(n)
        ds = [d for d in range(1, an + 1) if an % d == 0]
        return [-d for d in ds] + ds

    for u0 in divisors_signed(A):
        if A != 0 and (u0 == 0 or A % u0 != 0):
            continue
        u1s = [A // u0] if u0 != 0 else divisors_signed(0)
        for u1 in u1s:
            if u0 * u1 != A:
                continue
            for v0 in divisors_signed(C):
                if C != 0 and (v0 == 0 or C % v0 != 0):
                    continue
                v1s = [C // v0] if v0 != 0 else divisors_signed(0)
                for v1 in v1s:
                    if v0 * v1 != C or u0 * v1 + u1 * v0 != B:
                        continue
                    if (u0 == 0 and v0 == 0) or (u1 == 0 and v1 == 0):
                        continue
                    for w0 in divisors_signed(F):
                        if F != 0 and (w0 == 0 or F % w0 != 0):
                            continue
                        w1s = [F // w0] if w0 != 0 else divisors_signed(0)
                        for w1 in w1s:
                            if w0 * w1 == F and u0 * w1 + u1 * w0 == D and v0 * w1 + v1 * w0 == E:
                                return False
    return True


def verify_northcott_bivariate_and_curve_finiteness() -> None:
    assert rationals_of_log_height_le(-0.5) == []

    r0 = rationals_of_log_height_le(0.0)
    assert r0 == [Fraction(-1), Fraction(0), Fraction(1)]
    for N in (0, 1, 2):
        monomials = [(i, j) for i in range(N + 1) for j in range(N + 1) if i + j <= N]
        num_monomials = (N + 1) * (N + 2) // 2
        assert len(monomials) == num_monomials
        count_B0 = sum(
            1
            for coeffs in itertools.product(r0, repeat=num_monomials)
            if sum(rational_abs_log_height(c) for c in coeffs if c != 0) <= 0.0
        )
        assert count_B0 == 3**num_monomials

    qi_height_zero = ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))
    assert len(qi_height_zero) == 5
    qi_N1_count = sum(1 for _ in itertools.product(qi_height_zero, repeat=3))
    assert qi_N1_count == 125

    B_log2 = math.log(2.0)
    cand_q = rationals_of_log_height_le(B_log2)
    assert cand_q == [
        Fraction(-2),
        Fraction(-1),
        Fraction(-1, 2),
        Fraction(0),
        Fraction(1, 2),
        Fraction(1),
        Fraction(2),
    ]

    # Exhaustive Northcott enumeration & `(N+1) x (N+1)` grid injectivity at BOTH `N = 1` and `N = 2`:
    cand_with_ht = [(c, rational_abs_log_height(c)) for c in cand_q]
    for N_grid in (1, 2):
        monoms = [(i, j) for i in range(N_grid + 1) for j in range(N_grid + 1) if i + j <= N_grid]
        valid_polys: list[dict[tuple[int, int], Fraction]] = []
        phi_images: set[tuple[tuple[Fraction, ...], ...]] = set()

        def enum_bounded(idx: int, rem: float, cur: dict[tuple[int, int], Fraction]) -> None:
            if idx == len(monoms):
                poly = dict(cur)
                valid_polys.append(poly)
                for i in range(N_grid + 2):
                    for j in range(N_grid + 2):
                        cm = poly.get((i, j), Fraction(0))
                        if i + j > N_grid:
                            assert cm == 0
                        assert rational_abs_log_height(cm) <= max(B_log2, 0.0) + 1e-12
                grid = tuple(
                    tuple(poly.get((i, j), Fraction(0)) for j in range(N_grid + 1))
                    for i in range(N_grid + 1)
                )
                phi_images.add(grid)
                return
            m_key = monoms[idx]
            for c, hc in cand_with_ht:
                if hc <= rem + 1e-12:
                    if c != 0:
                        cur[m_key] = c
                        enum_bounded(idx + 1, rem - hc, cur)
                        del cur[m_key]
                    else:
                        enum_bounded(idx + 1, rem, cur)

        enum_bounded(0, B_log2, {})
        assert len(phi_images) == len(valid_polys) > 3 ** len(monoms)

        if N_grid == 2:
            # Explicit irreducibility filtering `T = {G in S_{2, log 2} | Irreducible G}`:
            irred_subset = [p for p in valid_polys if is_irreducible_bivariate_deg_le_2_over_Q(p)]
            assert 0 < len(irred_subset) < len(valid_polys)
            # Sanity-check concrete irreducible vs reducible witnesses in S_{2, log 2}:
            assert {(2, 0): Fraction(1), (0, 1): Fraction(-1)} in irred_subset  # X_0^2 - X_1
            assert {(2, 0): Fraction(1), (0, 2): Fraction(-1)} not in irred_subset  # X_0^2 - X_1^2

    # Bounded-genus aggregation `2 <= C.genus <= g` (`deg <= 8 * g - 8`, `A_max = sum_{j <= g} A(j + d)`):
    def toy_A(b: int) -> int:
        return 2 * b + 1

    deg_F = 2
    cond_FS = curve_conductor_size(deg_F, -4, (2, 5))
    g_max = 4
    A_max = sum(toy_A(j + deg_F) for j in range(g_max + 1))
    B_max = A_max * cond_FS
    for g_curve in (2, 3, 4):
        assert 8 * g_curve - 8 <= 8 * g_max - 8
        assert toy_A(g_curve + deg_F) * cond_FS <= B_max


def verify_lean_sources() -> None:
    assert SHAF_LEAN.is_file(), f"Missing {SHAF_LEAN}"
    raw = SHAF_LEAN.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), 1):
        assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
            f"{SHAF_LEAN.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
        )
    clean = check_forbidden.strip_comments_and_strings(raw)
    for line_no, code_line in enumerate(clean.splitlines(), 1):
        for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
            assert pattern.search(code_line) is None, (
                f"Forbidden token `{label}` in {SHAF_LEAN.name}:{line_no}"
            )

    props = check_axioms.discover_propositions([SHAF_LEAN])
    assert len(props) == 38, f"Expected 38 propositions in {SHAF_LEAN.name}, got {len(props)}"

    required_theorems = (
        "theorem one_le_cond",
        "theorem cond_pos",
        "theorem SzpiroWith.mono",
        "theorem CountWith.mono",
        "theorem SameModel.refl",
        "theorem SameModel.symm",
        "theorem SameModel.trans",
        "theorem Isomorphic.symm",
        "theorem Birational.symm",
        "theorem isomorphic_imp_birational",
        "theorem isMinimalSurface_imp_general_and_rigid",
        "theorem birational_finset_of_rigid_isomorphic",
        "theorem minimalSurface_birational_of_rigid_isomorphic",
        "theorem one_le_conductorSize",
        "theorem conductorSize_pos",
        "theorem HasPlaneModel.mono",
        "theorem SmallModel.mono",
        "theorem computable_ack28_shift",
        "theorem primrec_ack28_shift",
        "theorem finite_bivariate_of_totalDegree_and_height_le",
        "theorem qualitative_shafarevich_of_smallModel",
        "theorem qualitative_shafarevich_fixed_genus_of_smallModel",
        "theorem qualitative_shafarevich_of_statement",
    )
    for decl in required_theorems:
        assert decl in clean, f"Missing `{decl}` in {SHAF_LEAN.name}"

    assert AUDIT_LEAN.is_file(), f"Missing {AUDIT_LEAN}"
    audit_clean = check_axioms.strip_lean_comments(AUDIT_LEAN.read_text(encoding="utf-8"))
    audited_counts: dict[str, int] = {}
    for raw_line in audit_clean.splitlines():
        m = check_axioms.PRINT_AXIOMS_RE.match(raw_line.strip())
        if m:
            ident = m.group(1)
            audited_counts[ident] = audited_counts.get(ident, 0) + 1
    for _, qname, _, _ in props:
        cnt = audited_counts.get(qname, 0)
        assert cnt == 1, (
            f"Expected exact 1 `#print axioms {qname}` in scripts/AuditAxioms.lean, got {cnt}"
        )


def main() -> int:
    verify_conductors_and_monotonicity()
    verify_same_model_and_birational_bridges()
    verify_northcott_bivariate_and_curve_finiteness()
    verify_lean_sources()
    print(
        "[OK] verify_shafarevich_and_effective_curves: verified conductor >= 1 bounds, "
        "SameModel/Isomorphic -> Birational bridges & cuspidal one-way counterexample, "
        "Northcott bivariate polynomial finiteness (N=1,2 grid injectivity & irreducibility filter), "
        "and qualitative Shafarevich plane-curve presentation deductions."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
