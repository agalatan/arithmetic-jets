#!/usr/bin/env python3
"""Executable mathematical & source-hygiene verification for Track 19C (Issue #292):
`ArithmeticJets/TwoPrimeExactMinima.lean` (`Jet-extensions.tex` Section 5).

Exercises using only the Python standard library (`fractions`, `math`, `pathlib`, `sys`):
1. General `r`-bin Dirichlet circle pigeonhole (`exists_mul_sub_round_le_inv`), Lemma 5.2
   (`lemma52_slope_forces_period` on a concrete non-linear `{7, 5}`-capped jet on `[0, 80]`), and
   Proposition 5.3 (`prop53_exact_minimax`) across:
   - `(p, r, e, f, a, B) = (3, 2, 2, 6, 1, 7)` (`1 + 7 * 9 = 64`),
   - the infinite 3-adic cubing family `1 + B_e * 3^e = 2^(2 * 3^(e - 1))` (witness and minimax
     error `3^(e - 1) / 4` verified on `e = 2, 3`; exact Lifting-the-Exponent valuation
     `v_3(4^(3^(e - 1)) - 1) == e` verified on `e = 1..5`, size hypothesis on `e = 2..5`),
   - `(p, r, e, f, a, B) = (7, 2, 2, 8, 11, 5)` (`11 + 5 * 49 = 256`, minimax error `7 / 4`),
   - de Weger's triple `(3, 23, 10, 5, 2, 109)` (`2 + 109 * 3^10 = 23^5`, minimax `216513 / 23`).
2. Lemma 5.4 (`lemma54_periodic_separation`) two-mixed-differences periodic separation algorithm
   on `{3, 2}`-jets on `[0, 185]` (`(h, Q, l, L) = (27, 81, 8, 64)`), plus a non-separated example
   above the threshold on `(h, Q, l, L) = (3, 3, 2, 2)` (`thresh = 1`, `2 * w = 2 > 1`).
3. Theorem 5.1(2) (`theorem51_deWeger_two_prime_exact_minima`):
   - `deWegerTwoPrimeJet` exact Wronskian `3^9 * 23^4`, extreme attainments `+334748833 / 138` at
     `x = 48` and `-334748833 / 138` at `x = 23`,
   - explicit ultrametric nearest-neighbor + CRT extension beyond `[0, 23^5]` to `x = 3^15` and
     `x = 23^6` (where the unextended cap-(14, 5) formula fails level `k = 15` at `p = 3`),
   - Diophantine solutions `(u', v) = (-26 + 81*k, 35 - 109*k)` of `109 * u' + 81 * v = 1` and
     the affine-invariant 3-site chord certificate at `(505197, 2965574, 3975966)`.
4. Source hygiene (`<= 100` cols, `0` forbidden tokens) and exact `== 1` `scripts/AuditAxioms.lean`
   `#print axioms` coverage for every proposition in `TwoPrimeExactMinima.lean`.
"""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_axioms  # noqa: E402
import check_forbidden  # noqa: E402

TPEM_LEAN = ROOT / "ArithmeticJets" / "TwoPrimeExactMinima.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def vp(p: int, n: int) -> int:
    """Exact p-adic valuation of nonzero integer n (returns 10**9 for n == 0)."""
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def extended_gcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x1, y1 = extended_gcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def mod_inv(a: int, m: int) -> int:
    g, x, _ = extended_gcd(a % m, m)
    assert g == 1, f"{a} not invertible mod {m}"
    return x % m


def verify_circle_pigeonhole_and_prop53() -> None:
    # 1. General r-bin Dirichlet circle pigeonhole
    test_alphas = [
        Fraction(1, 7),
        Fraction(13, 23),
        Fraction(355, 113),
        Fraction(0, 1),
        Fraction(-19, 29),
    ] + [Fraction(int(round(k * math.sqrt(2) * 10000)), 10000) for k in range(1, 12)]
    for r in (2, 3, 5, 7, 23, 29):
        bound = Fraction(1, r)
        for alpha in test_alphas:
            ok = False
            for n in range(1, r):
                k_near = round(n * alpha)
                for k_cand in (k_near - 1, k_near, k_near + 1):
                    if abs(n * alpha - k_cand) <= bound:
                        ok = True
                        break
                if ok:
                    break
            assert ok, f"Circle pigeonhole failed for r={r}, alpha={alpha}"
        # Negative check: strict `< 1 / r` fails at alpha = 1 / r
        alpha_sharp = Fraction(1, r)
        strict_ok = any(
            abs(n * alpha_sharp - round(n * alpha_sharp)) < bound for n in range(1, r)
        )
        assert not strict_ok, f"Strict `< 1 / r` unexpectedly held at alpha = 1/{r}"

    # 1b. Concrete Lemma 5.2 (`lemma52_slope_forces_period`) check on a non-linear {7, 5}-capped jet
    p52, r52, e52, d52, n52, c52 = 7, 5, 2, 2, 1, 80
    assert math.gcd(n52, r52) == 1 and n52 * (p52**e52) + r52**d52 <= c52
    d52_fn = lambda x: 2 * x + (5 if x % 7 == 1 else 0)
    for x in range(0, c52 + 1):
        for y in range(0, x):
            kp = min(e52, vp(p52, x - y))
            if kp >= 1:
                assert vp(p52, d52_fn(x) - d52_fn(y)) >= kp - 1
            kr = min(d52, vp(r52, x - y))
            if kr >= 1:
                assert vp(r52, d52_fn(x) - d52_fn(y)) >= kr - 1
    s52, k52 = Fraction(2), p52 * n52 * 2
    res52 = [Fraction(d52_fn(x)) - s52 * x for x in range(0, c52 + 1)]
    w52 = max(res52) - min(res52)
    assert w52 / (p52 ** (e52 - 1)) + abs(p52 * n52 * s52 - k52) < 1
    tilted_mod = {(p52 * n52 * d52_fn(x) - k52 * x) % (r52 ** (d52 - 1)) for x in range(0, c52 + 1)}
    assert len(tilted_mod) == 1

    # 2. Proposition 5.3 across diverse admissible triples + cubing family (e = 2, 3)
    cases = [
        # (p, r, e, f, a, B)
        (3, 2, 2, 6, 1, 7),
        (3, 2, 3, 18, 1, (2**18 - 1) // 27),
        (7, 2, 2, 8, 11, 5),
        (3, 23, 10, 5, 2, 109),
    ]
    for p, r, e, f, a, b_cof in cases:
        q = p**e
        a_step = p ** (e - 1)
        c = r**f
        l_step = r ** (f - 1)
        assert a + b_cof * q == c
        assert b_cof >= r
        assert math.gcd(a, p * r) == 1
        assert a * r * (2 * c + (r - 1) ** 2 * q) < c * q

        inv_a = mod_inv(a, r)
        inv_astep = mod_inv(a_step, r)
        v = (-a_step * inv_a) % r
        if p == 3 and r == 23 and e == 10:
            v = -9  # matches manuscript choice v = -9 (14 - 23)
        assert (a * v + a_step) % r == 0

        def witness(x: int) -> int:
            u = (-v * inv_astep * x) % r
            num = v * x + a_step * u
            assert num % r == 0
            return num // r

        assert witness(0) == 0
        wron = c * witness(a) - a * witness(c)
        assert wron == a_step * l_step
        if (p, r, e, f) == (3, 23, 10, 5):
            assert witness(2) == 855
            assert witness(c) == -9 * (23**4)

        s_opt = Fraction(v, r)
        t_opt = Fraction((r - 1) * a_step, 2 * r)
        e_opt = Fraction((r - 1) * a_step, 2 * r)
        assert abs(Fraction(witness(0)) - (s_opt * 0 + t_opt)) == e_opt

        sample_sites = list(range(0, min(c + 1, 90))) + [a, c]
        for x in sample_sites:
            err = abs(Fraction(witness(x)) - (s_opt * x + t_opt))
            assert err <= e_opt
        # Pairwise capped / full congruences on sample_sites
        if c <= 256:
            full_box = list(range(0, c + 1))
            for i, x in enumerate(full_box):
                for y in full_box[:i]:
                    vp_diff = min(e, vp(p, x - y))
                    if vp_diff >= 1:
                        assert vp(p, witness(x) - witness(y)) >= vp_diff - 1
                    vr_diff = vp(r, x - y)
                    if vr_diff >= 1:
                        assert vp(r, witness(x) - witness(y)) >= vr_diff - 1

    # 3. Repeated-cubing Lifting-the-Exponent valuation v_3(2^(2 * 3^(e - 1)) - 1) == e
    for e in range(1, 6):
        f_exp = 2 * (3 ** (e - 1))
        c_val = 2**f_exp
        assert vp(3, c_val - 1) == e
        b_val = (c_val - 1) // (3**e)
        assert 1 + b_val * (3**e) == c_val
        assert b_val % 3 != 0
        if e >= 2:
            assert b_val >= 2
            assert 2 * (2 * c_val + 3**e) < c_val * (3**e)


def verify_lemma54_periodic_separation() -> None:
    # Test Lemma 5.4 on p = 3, r = 2, h = 27, Q = 81, l = 8, L = 64, c = 185 >= 180
    p, r = 3, 2
    h3, q3, l3, l_big3, c3 = 27, 81, 8, 64, 185
    assert h3 + l3 + q3 + l_big3 <= c3
    thresh3 = min((h3 // p) * (l_big3 // r), (q3 // p) * (l3 // r))
    assert thresh3 == 108  # 2 * w < 108
    mu_true = Fraction(5, 6)

    u_step_lat = Fraction(l_big3, p * r)  # 64 / 6 = 32 / 3
    v_step_lat = Fraction(q3, p * r)  # 81 / 6 = 27 / 2

    def d_true(x: int) -> int:
        # U has period 3 (hence 9), in (32/3)Z:
        # 1/3 * 1 + 2 * (32/3) = 65/3? No: 32 ≡ 2 (mod 3), so 1/3 + 1*(32/3) = 33/3 = 11 in Z!
        u_val = {0: Fraction(0), 1: u_step_lat, 2: -u_step_lat}[x % 3]
        # V has period 2 (hence 4), in (27/2)Z: 1/2 * 1 - 27/2 = -13 in Z!
        v_val = {0: Fraction(0), 1: -v_step_lat}[x % 2]
        val = mu_true * x + u_val + v_val
        assert val.denominator == 1
        return int(val)

    # Check caps on [0, c3]:
    for x in range(0, c3 + 1):
        for y in range(0, x):
            k3 = min(4, vp(3, x - y))  # Q = 3^4 = 81
            if k3 >= 1:
                assert vp(3, d_true(x) - d_true(y)) >= k3 - 1
            k2 = min(6, vp(2, x - y))  # L = 2^6 = 64
            if k2 >= 1:
                assert vp(2, d_true(x) - d_true(y)) >= k2 - 1

    residuals = [Fraction(d_true(x)) - mu_true * x for x in range(0, c3 + 1)]
    width = max(residuals) - min(residuals)
    assert 2 * width < thresh3

    # Run Lemma 5.4 reconstruction algorithm from D alone:
    g_vals = [d_true(x + h3) - d_true(x) for x in range(0, c3 - h3 + 1)]
    for x in range(0, c3 - h3 - l3 + 1):
        assert g_vals[x + l3] == g_vals[x], "F = Delta_h Delta_l D must vanish"

    mu_rec = Fraction(sum(g_vals[j] for j in range(l3)), h3 * l3)
    assert mu_rec == mu_true
    assert (p * r * mu_rec).denominator == 1

    inv_h = mod_inv(h3, l3)
    v_rec = {}
    for x in range(0, c3 + 1):
        idx = (x * inv_h) % l3
        v_rec[x] = sum(
            (Fraction(g_vals[(j * h3) % l3]) - mu_rec * h3) for j in range(idx)
        )
    u_rec = {x: Fraction(d_true(x)) - mu_rec * x - v_rec[x] for x in range(0, c3 + 1)}

    assert u_rec[0] == 0 and v_rec[0] == 0
    for x in range(0, c3 + 1):
        assert Fraction(d_true(x)) == mu_rec * x + u_rec[x] + v_rec[x]
        if x + h3 <= c3:
            assert u_rec[x + h3] == u_rec[x]
        if x + l3 <= c3:
            assert v_rec[x + l3] == v_rec[x]
        assert (u_rec[x] / u_step_lat).denominator == 1
        assert (v_rec[x] / v_step_lat).denominator == 1

    # Non-separated example above the threshold on (h, Q, l, L) = (3, 3, 2, 2), c = 12 (thresh = 1):
    # Caps e_Q = 1 at p = 3 and e_L = 1 at r = 2 hold trivially (3^0 = 2^0 = 1 divides every integer),
    # D_nonsep(0) = 0, width at slope s = 1/2 is w = 1 (residuals in [-1/2, +1/2], so 2*w = 2 > 1),
    # and F(0) = Delta_3 Delta_2 D_nonsep(0) = D(5) - D(3) - D(2) + D(0) = 3 - 1 - 1 + 0 = 1 != 0.
    d_nonsep = lambda y: (y // 2) + (1 if y == 5 else 0)
    res_nonsep = [Fraction(d_nonsep(y)) - Fraction(y, 2) for y in range(13)]
    assert max(res_nonsep) - min(res_nonsep) == 1
    f0_nonsep = d_nonsep(5) - d_nonsep(3) - d_nonsep(2) + d_nonsep(0)
    assert f0_nonsep == 1  # non-zero: separation fails above the threshold 2*w >= thresh


def de_weger_rho(x: int) -> int:
    return -13 * (x % 3)


def de_weger_sigma(x: int) -> int:
    r = (6 * x) % 23
    return 35 if r == 12 else r


def de_weger_two_prime_jet(x: int) -> int:
    q1, r1 = divmod(13 * x + de_weger_rho(x), 3)
    q2, r2 = divmod(-6 * x + de_weger_sigma(x), 23)
    assert r1 == 0 and r2 == 0
    return (23**4) * q1 + (3**13) * q2


def extend_one_site_two_prime(known: dict[int, int], x_new: int) -> int:
    """Explicit ultrametric nearest-neighbor + CRT value at x_new for primes {3, 23}."""
    assert x_new not in known
    best3 = max(known.keys(), key=lambda y: vp(3, x_new - y))
    best23 = max(known.keys(), key=lambda y: vp(23, x_new - y))
    e3 = max(0, vp(3, x_new - best3) - 1)
    e23 = max(0, vp(23, x_new - best23) - 1)
    m3 = 3**e3
    m23 = 23**e23
    r3 = known[best3] % m3
    r23 = known[best23] % m23
    # CRT for coprime moduli m3, m23:
    if m3 == 1:
        z = r23
    elif m23 == 1:
        z = r3
    else:
        inv_m3 = mod_inv(m3, m23)
        z = r3 + m3 * (((r23 - r3) * inv_m3) % m23)
    # Verify compatibility with EVERY y in known at both primes 3 and 23:
    for y, fy in known.items():
        v3 = vp(3, x_new - y)
        if v3 >= 1:
            assert vp(3, z - fy) >= v3 - 1
        v23 = vp(23, x_new - y)
        if v23 >= 1:
            assert vp(23, z - fy) >= v23 - 1
    return z


def verify_theorem51_and_ultrametric_extension() -> None:
    c = 23**5
    assert 2 + (3**10) * 109 == c
    h, l, q_big, l_big = 3**8, 23**2, 3**14, 23**4
    assert h + l + q_big + l_big == 5069900 < c

    e_opt = Fraction(334748833, 138)
    s_opt = Fraction(54974645, 69)
    t_opt = Fraction(58997, 138)
    thresh = min((h // 3) * (l_big // 23), (q_big // 3) * (l // 23))
    assert thresh == 26609229
    assert 4 * e_opt < thresh

    # 1. Witness values, Wronskian, and exact opposite-sign attainment at x = 48 and x = 23
    assert de_weger_two_prime_jet(0) == 0
    wron = c * de_weger_two_prime_jet(2) - 2 * de_weger_two_prime_jet(c)
    assert wron == (3**9) * (23**4)
    assert Fraction(de_weger_two_prime_jet(48)) - (s_opt * 48 + t_opt) == e_opt
    assert Fraction(de_weger_two_prime_jet(23)) - (s_opt * 23 + t_opt) == -e_opt

    # Sweep all 69 residue classes mod 69 + critical sites
    probe_sites = list(range(0, 140)) + [505197, 2965574, 3975966, q_big, c - 1, c]
    max_err = max(
        abs(Fraction(de_weger_two_prime_jet(x)) - (s_opt * x + t_opt)) for x in probe_sites
    )
    assert max_err == e_opt

    # 2. Ultrametric CRT extension beyond [0, 23^5] to x = 4 * 3^15, 23^6, -4 * 3^15:
    # Note: the raw cap-(14, 5) formula de_weger_two_prime_jet fails level k = 15 between 4*3^15 and 0!
    assert vp(3, de_weger_two_prime_jet(4 * (3**15)) - de_weger_two_prime_jet(0)) == 13 < 14
    seed_sites = [0, 1, 2, 23, 48, 3**8, 23**2, 505197, 2965574, 3975966, 3**14, c]
    known = {x: de_weger_two_prime_jet(x) for x in seed_sites}
    for x in seed_sites:
        for y in seed_sites:
            if x != y:
                if vp(3, x - y) >= 1:
                    assert vp(3, known[x] - known[y]) >= vp(3, x - y) - 1
                if vp(23, x - y) >= 1:
                    assert vp(23, known[x] - known[y]) >= vp(23, x - y) - 1
    for x_ext in (4 * (3**15), 2 + 3**15, -(4 * (3**15)), 23**6, 48 + 23**6):
        known[x_ext] = extend_one_site_two_prime(known, x_ext)
    assert vp(3, known[4 * (3**15)] - known[0]) >= 14
    assert vp(23, known[23**6] - known[0]) >= 5

    # 3. Diophantine solutions 109 * u' + 81 * v = 1 and 3-site chord lower bound
    x1, x2, x3 = 505197, 2965574, 3975966
    assert (x1 % h, x1 % l) == (0, 2)
    assert (x2 % h, x2 % l) == (2, 0)
    assert (x3 % h, x3 % l) == (0, 2)
    lam = Fraction(x3 - x2, x3 - x1)
    assert lam == Fraction(1010392, 3470769)
    assert 1 - lam == Fraction(2460377, 3470769)
    assert lam * x1 + (1 - lam) * x3 == x2

    for k in range(-40, 41):
        u_p = -26 + 81 * k
        v = 35 - 109 * k
        assert 109 * u_p + 81 * v == 1
        assert abs(u_p) >= 26 and abs(v) >= 35 and u_p * v < 0
        u2 = Fraction(l_big, 3) * u_p
        v2 = Fraction(3**13, 23) * v
        chord_gap = abs(u2 - v2)
        assert chord_gap >= 2 * e_opt
        if k == 0:
            assert chord_gap == 2 * e_opt
        else:
            assert chord_gap > 2 * e_opt


def verify_source_hygiene_and_audit_axioms() -> int:
    assert TPEM_LEAN.is_file(), f"Missing {TPEM_LEAN}"
    raw_lines = TPEM_LEAN.read_text(encoding="utf-8").splitlines()
    over_100 = [i + 1 for i, line in enumerate(raw_lines) if len(line) > 100]
    assert not over_100, f"{TPEM_LEAN.name} has lines > 100 cols: {over_100}"

    stripped = check_forbidden.strip_comments_and_strings(TPEM_LEAN.read_text(encoding="utf-8"))
    for line_no, code_line in enumerate(stripped.splitlines(), 1):
        for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
            assert not pattern.search(code_line), (
                f"Forbidden token `{label}` at {TPEM_LEAN.name}:{line_no}"
            )

    clean = check_axioms.strip_lean_comments(TPEM_LEAN.read_text(encoding="utf-8"))
    required_decls = (
        "def IsCappedPrimeJet",
        "def IsFullPrimeJet",
        "theorem isCappedPrimeJet_iff_padicValInt",
        "theorem isFullPrimeJet_iff_padicValInt",
        "theorem isFullPrimeJetOn_Icc_iff_capped",
        "theorem hasResidualWidthOn_iff_exists_affineError",
        "theorem exists_mul_sub_round_le_inv",
        "theorem lemma52_slope_forces_period",
        "def prop53Witness",
        "theorem prop53_universal_lower_bound",
        "theorem prop53_exact_minimax",
        "theorem deWeger_cap10_5_from_prop53",
        "theorem four_pow_three_pow_sub_one_exact",
        "theorem padicValInt_cubingC_sub_one",
        "theorem cubing_family_exact_minimax",
        "def fwdStep",
        "theorem eq_const_of_coprime_periods_on_Icc",
        "theorem lemma54_periodic_separation",
        "theorem lemma54_periodic_separation_of_affine_error",
        "theorem extend_primeSet_to_Z",
        "theorem exists_global_deWeger_full_twoPrime_witness",
        "theorem deWeger_det_solutions_iff",
        "theorem deWeger_cap14_5_universal_lower_bound",
        "theorem deWeger_full_twoPrime_universal_lower_bound",
        "theorem theorem51_deWeger_two_prime_exact_minima",
    )
    for decl in required_decls:
        assert decl in clean, f"Missing `{decl}` in {TPEM_LEAN.name}"

    props = check_axioms.discover_propositions([TPEM_LEAN])
    assert len(props) >= 40, f"Expected >= 40 propositions in {TPEM_LEAN.name}, found {len(props)}"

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
    return len(props)


def main() -> int:
    verify_circle_pigeonhole_and_prop53()
    verify_lemma54_periodic_separation()
    verify_theorem51_and_ultrametric_extension()
    n_props = verify_source_hygiene_and_audit_axioms()
    print(
        f"[OK] verify_two_prime_exact_minima: verified r-bin circle pigeonhole, Lemma 5.2, "
        f"Proposition 5.3 + cubing witness/error (e=2,3), valuation (e=1..5) & size (e=2..5) + "
        f"de Weger (10,5), Lemma 5.4 periodic separation + non-separated example above the "
        f"threshold, Theorem 5.1(2) 334748833/138 + ultrametric CRT extension to 3^15 & 23^6, and "
        f"{n_props}/{n_props} AuditAxioms entries."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
