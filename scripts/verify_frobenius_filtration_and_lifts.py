#!/usr/bin/env python3
"""Pure-Python standard-library verification suite for
`ArithmeticJets/FrobeniusFiltrationAndLifts.lean`.

Exercises and verifies:
1. Pillar 1A — Binomial-GCD Frobenius Flow Filtration (`binomGcd_eq_div_gcd`):
   - `gcd_{1 <= j <= d} comb(n, j) == n // gcd(n, lcm(1..d))` across `1 <= d, n <= 75`,
     antitone divisibility in `d`, and `v_p(comb(n, p^k)) == v_p(n) - k`.
2. Pillar 1B — Scholze Period-`log p` Step Jumps & Exact von Mangoldt Terminal Jump:
   - `binomGcd(p^k - 1, n) // binomGcd(p^k, n) == (p if k <= v_p(n) else 1)` across primes
     `p in {2, 3, 5, 7, 11, 13}` and `1 <= n <= 150`.
   - `binomGcd(n, n) == 1`, `binomGcd(n - 1, n) == (minFac(n) if is_prime_power(n) else 1)`,
     and `log(binomGcd(n - 1, n) / binomGcd(n, n)) == Lambda(n)` for `2 <= n <= 200`.
3. Pillar 1C — Three-Point Integer-Valued Polynomial Wronskian Image & Radical Thresholds:
   - `2 * W_2(a, c) == -(a * b * c)`, Vandermonde decomposition of `W_j(a, a + b)`, and
     `gcd_{2 <= j <= d} |c * comb(a, j) - a * comb(c, j)| == abc // gcd(abc, lcm(1..d))`
     for all coprime `1 <= a, b <= 28` (`c = a + b`) and `2 <= d <= 36`.
   - All three degree characterizations (`G(d) | abc / rad(abc)` + constructive Bezout linear
     combinations, `G(d) == abc / rad(abc)`, and `G(d) == 1`), plus negative non-coprime test
     `a = 4, b = 4, c = 8, d = 4` (`G(4) = 16 != 32`).
4. Pillar 2 — Function-Field Lift Admissible Tangent Multiplier & Extremal Family:
   - Minimality (`IsLeast` + divisibility) of `liftMultiplier(a, b, c, u, v)` and the
     universal Archimedean-radical bridge `c / rad(abc) <= (K * |W_0|) / (a * b)`.
   - Extremal even family `(2m - 1)^2 + 8m = (2m + 1)^2` (`1 <= m <= 80`) along
     `(u, v) = (2(2m - 1), 2(2m + 1))`: pairwise coprimality, `W_0 = 4((2m)^2 - 1)`,
     exact divisibility `W_0 | (abc / rad(abc))`, closed form `(2m((2m)^2 - 1)) / rad(abc)`,
     minimal admissible Wronskian attainment `K * W_0 == abc / rad(abc)`, and exact equality
     in the Archimedean-radical bridge, plus odd-`n` non-primitivity contrast.
5. Exact `== 1` whole-identifier `#print axioms` audit verification across all 51 propositions
   in `ArithmeticJets/FrobeniusFiltrationAndLifts.lean` and `scripts/AuditAxioms.lean`.
"""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
MODULE_LEAN = ROOT / "ArithmeticJets" / "FrobeniusFiltrationAndLifts.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"

NAMESPACE = "ArithmeticJets.FrobeniusFiltrationAndLifts"

EXPECTED_PROPOSITIONS: tuple[str, ...] = (
    "lcmUpTo_eq_nat_lcmUpto",
    "lcmUpTo_pos",
    "factorization_lcmUpTo",
    "binomGcd_ne_zero",
    "binomGcd_pos",
    "binomGcd_dvd_self",
    "binomGcd_anti",
    "div_gcd_dvd_binomGcd",
    "factorization_sub_of_lt_prime_pow",
    "factorization_descFactorial_eq_factorial",
    "factorization_choose_prime_pow",
    "binomGcd_eq_div_gcd",
    "nat_log_prime_pow_pred",
    "nat_log_prime_pow_pred_of_ne",
    "binomGcd_step_prime_pow",
    "binomGcd_step_prime_pow_eq_iff",
    "binomGcd_step_prime_pow_eq_iff_dvd",
    "binomGcd_step_prime_pow_eq_one_iff",
    "binomGcd_self",
    "binomGcd_pred_self",
    "log_binomGcd_terminal_jump",
    "two_mul_choose_two_int",
    "threePointBinomWronskian_two",
    "two_mul_natAbs_wronskian_two",
    "threePointBinomWronskianGcd_dvd_abc",
    "threePointBinomWronskianGcd_ne_zero",
    "threePointBinomWronskian_vandermonde",
    "threePointBinomWronskianGcd_eq",
    "naturalRadical_pos",
    "factorization_naturalRadical",
    "naturalRadical_dvd",
    "finset_gcd_natAbs_eq_sum",
    "threePointBinomWronskianGcd_dvd_abc_div_rad_iff",
    "exists_intValued_wronskian_eq_abc_div_rad_iff",
    "threePointBinomWronskianGcd_eq_abc_div_rad_iff",
    "threePointBinomWronskianGcd_eq_one_iff",
    "liftMultiplier_pos",
    "abc_div_rad_dvd_liftMultiplier_mul_wronskian",
    "liftMultiplier_dvd_of_abc_div_rad_dvd",
    "isLeast_liftMultiplier",
    "archimedean_radical_bridge",
    "extremal_triple_add",
    "extremal_even_coprime_a_b",
    "extremal_even_coprime_a_c",
    "extremal_even_coprime_b_c",
    "extremal_wronskian_eq",
    "extremal_even_wronskian_dvd_abc_div_rad",
    "extremal_even_liftMultiplier_eq",
    "extremal_even_liftMultiplier_closed_form",
    "extremal_even_attains_minimal_wronskian",
    "extremal_even_archimedean_radical_eq",
)


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        out.append(src[i])
        i += 1
    if depth != 0:
        raise ValueError("unclosed block comment")
    return "".join(out)


def prime_factorization(m: int) -> dict[int, int]:
    assert m >= 1
    fac: dict[int, int] = {}
    x = m
    p = 2
    while p * p <= x:
        if x % p == 0:
            cnt = 0
            while x % p == 0:
                x //= p
                cnt += 1
            fac[p] = cnt
        p += 1
    if x > 1:
        fac[x] = 1
    return fac


def natural_radical(m: int) -> int:
    if m == 0:
        return 1
    r = 1
    for p in prime_factorization(m):
        r *= p
    return r


def lcm_up_to(d: int) -> int:
    r = 1
    for i in range(1, d + 1):
        r = math.lcm(r, i)
    return r


def binom_gcd(d: int, n: int) -> int:
    g = 0
    for j in range(1, d + 1):
        g = math.gcd(g, math.comb(n, j))
    return g


def ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def bezout_list(vals: list[int]) -> tuple[int, list[int]]:
    assert len(vals) >= 1
    g = abs(vals[0])
    coeffs = [1 if vals[0] >= 0 else -1]
    for v in vals[1:]:
        av = abs(v)
        sv = 1 if v >= 0 else -1
        g_new, x, y = ext_gcd(g, av)
        coeffs = [x * c for c in coeffs] + [y * sv]
        g = g_new
    assert sum(c * v for c, v in zip(coeffs, vals)) == g
    return g, coeffs


def verify_binom_gcd_and_jumps() -> None:
    lcms = [lcm_up_to(d) for d in range(76)]
    for d in range(1, 76):
        for n in range(1, 76):
            bg = binom_gcd(d, n)
            expected = n // math.gcd(n, lcms[d])
            assert bg == expected > 0
            assert n % bg == 0
            if d >= 2:
                assert binom_gcd(d - 1, n) % bg == 0

    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    for p in primes:
        for k in range(1, 6):
            pk = p**k
            if pk > 150:
                continue
            for n in range(1, 151):
                vpn = prime_factorization(n).get(p, 0)
                if k <= vpn:
                    c_val = math.comb(n, pk)
                    assert c_val > 0
                    vp_c = prime_factorization(c_val).get(p, 0)
                    assert vp_c == vpn - k
                step = binom_gcd(pk - 1, n) // binom_gcd(pk, n)
                assert step == (p if k <= vpn else 1)

    for n in range(2, 201):
        assert binom_gcd(n, n) == 1
        fac = prime_factorization(n)
        is_pp = len(fac) == 1
        min_fac = min(fac)
        pred_bg = binom_gcd(n - 1, n)
        assert pred_bg == (min_fac if is_pp else 1)
        von_mangoldt = math.log(min_fac) if is_pp else 0.0
        jump_log = math.log(pred_bg / 1.0)
        assert abs(jump_log - von_mangoldt) < 1e-14

    print(
        "[Frobenius 1/4] binomGcd identity (5,625 pairs), Scholze prime-power jumps, "
        "& von Mangoldt terminal jump (n <= 200) verified."
    )


def verify_three_point_wronskian_and_thresholds() -> None:
    lcms = [lcm_up_to(d) for d in range(38)]
    coprime_triples = 0
    bezout_checked = 0
    no_exact_eq_witness = False

    for a in range(1, 29):
        for b in range(1, 29):
            if math.gcd(a, b) != 1:
                continue
            coprime_triples += 1
            c = a + b
            abc = a * b * c
            fac_abc = prime_factorization(abc)
            rad_abc = natural_radical(abc)
            abc_div_rad = abc // rad_abc

            w2 = c * math.comb(a, 2) - a * math.comb(c, 2)
            assert 2 * w2 == -abc

            ws: list[int] = []
            g_running = 0
            for d in range(2, 37):
                wd = c * math.comb(a, d) - a * math.comb(c, d)
                # Vandermonde decomposition check for d <= 10
                if d <= 10:
                    mid = sum(
                        math.comb(a, k + 1) * math.comb(b, d - 1 - k)
                        for k in range(d - 1)
                    )
                    van_rhs = (b * math.comb(a, d) - a * mid) - a * math.comb(b, d)
                    assert wd == van_rhs
                ws.append(wd)
                g_running = math.gcd(g_running, abs(wd))
                expected = abc // math.gcd(abc, lcms[d])
                assert g_running == expected

                cond_dvd = all(p <= d for p in fac_abc)
                assert (abc_div_rad % g_running == 0) == cond_dvd

                cond_eq = cond_dvd and all(
                    d < p * p for p, e in fac_abc.items() if e >= 2
                )
                assert (g_running == abc_div_rad) == cond_eq

                cond_one = all(p**e <= d for p, e in fac_abc.items())
                assert (g_running == 1) == cond_one

                if cond_dvd and bezout_checked < 40:
                    g_b, coeffs = bezout_list(ws)
                    assert g_b == g_running
                    q_mult = abc_div_rad // g_b
                    assert sum((q_mult * u) * w for u, w in zip(coeffs, ws)) == abc_div_rad
                    bezout_checked += 1

            # Check whether 1 + 16 = 17 (abc = 272 = 2^4 * 17) appears as no-exact-eq witness
            if a == 1 and b == 16:
                assert all(
                    (abc // math.gcd(abc, lcms[d])) != abc_div_rad
                    for d in range(2, 37)
                )
                no_exact_eq_witness = True

    assert coprime_triples > 400 and bezout_checked == 40 and no_exact_eq_witness

    # Negative test: non-coprime triple a = 4, b = 4, c = 8 at d = 4 violates the formula!
    a_nc, b_nc, c_nc, d_nc = 4, 4, 8, 4
    g_nc = 0
    for j in range(2, d_nc + 1):
        g_nc = math.gcd(g_nc, abs(c_nc * math.comb(a_nc, j) - a_nc * math.comb(c_nc, j)))
    rhs_nc = (a_nc * b_nc * c_nc) // math.gcd(a_nc * b_nc * c_nc, lcm_up_to(d_nc))
    assert g_nc == 16 and rhs_nc == 32 and g_nc != rhs_nc

    print(
        f"[Frobenius 2/4] Three-point binomial Wronskian GCD ({coprime_triples} coprime triples "
        "x 35 degrees), Bezout witnesses, & non-coprime negative test verified."
    )


def verify_lift_multiplier_and_extremal_family() -> None:
    sample_cases = [
        (1, 8, 9, 1, 5),
        (2, 25, 27, 3, 19),
        (5, 27, 32, -2, 7),
        (2, 6436341, 6436343, 1, 0),
        (9, 16, 25, 6, 10),  # m = 2 extremal instance!
    ]
    strict_gap_seen = False
    for a, b, c, u, v in sample_cases:
        assert a + b == c and math.gcd(a, b) == 1
        w0 = c * u - a * v
        assert w0 != 0
        abc = a * b * c
        r = natural_radical(abc)
        m_rad = abc // r
        k_mult = m_rad // math.gcd(m_rad, abs(w0))
        assert k_mult >= 1
        assert (k_mult * w0) % m_rad == 0

        # Brute-force check that k_mult divides every admissible K' in 1..3*k_mult
        for k_cand in range(1, 3 * k_mult + 1):
            is_adm = (k_cand * w0) % m_rad == 0
            assert is_adm == (k_cand % k_mult == 0)

        lhs_bridge = Fraction(c, r)
        rhs_bridge = Fraction(k_mult * abs(w0), a * b)
        assert lhs_bridge <= rhs_bridge
        if lhs_bridge < rhs_bridge:
            strict_gap_seen = True
    assert strict_gap_seen

    # Extremal even family n = 2 * m (1 <= m <= 80):
    for m in range(1, 81):
        n = 2 * m
        a = (n - 1) ** 2
        b = 4 * n
        c = (n + 1) ** 2
        assert a + b == c
        assert math.gcd(a, b) == 1
        assert math.gcd(a, c) == 1
        assert math.gcd(b, c) == 1
        u = 2 * (n - 1)
        v = 2 * (n + 1)
        w0 = c * u - a * v
        assert w0 == 4 * (n * n - 1) > 0
        abc = a * b * c
        r = natural_radical(abc)
        m_rad = abc // r
        assert m_rad % w0 == 0
        k_mult = m_rad // math.gcd(m_rad, abs(w0))
        assert k_mult == m_rad // w0
        assert k_mult == (n * (n * n - 1)) // r
        assert k_mult * w0 == m_rad
        assert Fraction(c, r) == Fraction(k_mult * abs(w0), a * b)

    # Odd n = 3 contrast: (3 - 1)^2 + 4*3 = (3 + 1)^2 => 4 + 12 = 16 is NOT coprime (gcd = 4)!
    assert math.gcd((3 - 1) ** 2, 4 * 3) == 4 != 1

    print(
        "[Frobenius 3/4] liftMultiplier minimality, Archimedean-radical bridge, & extremal "
        "even family (1 <= m <= 80) exact Wronskian attainment verified."
    )


def verify_lean_and_audit_axioms_sync() -> None:
    assert len(EXPECTED_PROPOSITIONS) == 51
    assert len(set(EXPECTED_PROPOSITIONS)) == 51

    mod_src = strip_lean_comments(MODULE_LEAN.read_text(encoding="utf-8"))
    audit_src = strip_lean_comments(AUDIT_LEAN.read_text(encoding="utf-8"))

    discovered = re.findall(
        r"^(?:theorem|lemma)\s+([^\s:({⦃\[\]]+)",
        mod_src,
        flags=re.MULTILINE,
    )
    assert tuple(discovered) == EXPECTED_PROPOSITIONS, (
        f"Proposition list mismatch: discovered={discovered}"
    )

    for short_name in EXPECTED_PROPOSITIONS:
        fq = f"{NAMESPACE}.{short_name}"
        pat = re.compile(
            rf"^#print\s+axioms\s+{re.escape(fq)}\s*$",
            flags=re.MULTILINE,
        )
        matches = pat.findall(audit_src)
        assert len(matches) == 1, (
            f"Expected exact count == 1 for `#print axioms {fq}` in AuditAxioms.lean, "
            f"found {len(matches)}"
        )

    print(
        f"[Frobenius 4/4] Lean declaration discovery & exact == 1 AuditAxioms.lean coverage "
        f"verified for all {len(EXPECTED_PROPOSITIONS)} propositions."
    )


def main() -> int:
    verify_binom_gcd_and_jumps()
    verify_three_point_wronskian_and_thresholds()
    verify_lift_multiplier_and_extremal_family()
    verify_lean_and_audit_axioms_sync()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
