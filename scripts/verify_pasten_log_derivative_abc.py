#!/usr/bin/env python3
"""Standalone executable verification for ArithmeticJets/PastenLogDerivativeAbc.lean (Issue #228).

Exercises using only the Python standard library (`fractions`, `math`, `pathlib`, `sys`):
1. Exact Leibniz multiplicativity `D_psi(m * n) = m * D_psi(n) + n * D_psi(m)`, prime and
   prime-power evaluations, and local prime-power divisibility `p^(v_p(n) - 1) | D_psi(n)`.
2. Exact Wronskian divisibility `(a * b * c / rad(a * b * c)) | W_psi(a, b)` and unconditional
   lower bound `c / rad(a * b * c) <= (Omega(a) + Omega(b)) * logNormOn(psi, primeFactors(abc))`,
   plus negative checks at `(1, 1, 2)` (`W === 0` showing `3 <= c` is sharp), non-coprime triples,
   and non-additive deformations.
3. Image generator `g_x = gcd_{p | x} (v_p(x) * (x / p))` divisibility sandwich
   `(x / rad(x)) | g_x | (x / rad(x)) * prod_{p | x} v_p(x)`, mod-`(v_{p_*}(x) * p)` Bezout
   small-weight realization (including the `x = 72, u = 2` witness where naive `|psi(p)| < p`
   is impossible), and simultaneous box pigeonhole (`X = a // g_a + 1`,
   `Y = (2 * g_a * g_c) // a + 1`) constructing nondegenerate (`W != 0`) additive prime
   deformations across all primitive triples `3 <= c < 85` and classic high-quality `abc` triples.
4. Two-sided exponent transformation identities for `theta in [0, 1)` (`theta = 0` recovering the
   rational `abc` equivalence `M_log <<_eps c^eps <-> c <<_eps rad(abc)^(1 + eps)`).
5. Source hygiene (`<= 100` chars/line, `0` forbidden tokens) and required exact `== 1`
   whole-identifier `#print axioms` registration in `scripts/AuditAxioms.lean`.
"""

from __future__ import annotations

import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_axioms  # noqa: E402
import check_forbidden  # noqa: E402

PASTEN_LEAN = ROOT / "ArithmeticJets" / "PastenLogDerivativeAbc.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def factorize(n: int) -> dict[int, int]:
    assert n >= 1
    out: dict[int, int] = {}
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            out[d] = out.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out


def rad(n: int) -> int:
    out = 1
    for p in factorize(n):
        out *= p
    return out


def big_omega(n: int) -> int:
    return sum(factorize(n).values())


def pasten_deriv(psi: dict[int, int], n: int) -> int:
    if n <= 1:
        return 0
    fac = factorize(n)
    return sum(e * (n // p) * psi.get(p, 0) for p, e in fac.items())


def pasten_wronskian(psi: dict[int, int], a: int, b: int) -> int:
    return a * pasten_deriv(psi, b) - b * pasten_deriv(psi, a)


def deriv_gcd(n: int) -> int:
    if n <= 1:
        return 0
    fac = factorize(n)
    g = 0
    for p, e in fac.items():
        g = math.gcd(g, e * (n // p))
    return g


def ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return (a, 1, 0)
    g, x1, y1 = ext_gcd(b, a % b)
    return (g, y1, x1 - (a // b) * y1)


def bezout_list(vals: list[int]) -> tuple[int, list[int]]:
    assert vals
    g = vals[0]
    coeffs = [1]
    for v in vals[1:]:
        g_new, c_prev, c_cur = ext_gcd(g, v)
        coeffs = [c * c_prev for c in coeffs] + [c_cur]
        g = g_new
    assert sum(v * c for v, c in zip(vals, coeffs)) == g
    return g, coeffs


def small_pasten_realize(x: int, u: int) -> dict[int, int]:
    assert x >= 2
    fac = factorize(x)
    primes = sorted(fac.keys())
    weights = [fac[p] * (x // p) for p in primes]
    g, b0 = bezout_list(weights)
    assert g == deriv_gcd(x)
    beta = {p: u * c for p, c in zip(primes, b0)}
    p_star = primes[0]
    e_star = fac[p_star]
    psi: dict[int, int] = {}
    acc = beta[p_star]
    for p in primes[1:]:
        mod_p = e_star * p
        q_p, r_p = divmod(beta[p], mod_p)
        assert 0 <= r_p < mod_p
        psi[p] = r_p
        acc += (fac[p] * p_star) * q_p
    psi[p_star] = acc
    assert pasten_deriv(psi, x) == g * u
    om = big_omega(x)
    for p in primes:
        assert abs(psi[p]) / p <= abs(g * u) / x + om + 1e-12
    return psi


def construct_pasten_deformation(a: int, b: int) -> dict[int, int]:
    c = a + b
    assert a > 0 and b > 0 and math.gcd(a, b) == 1 and c >= 3
    if a == 1:
        gb, gc = deriv_gcd(b), deriv_gcd(c)
        psi = {**small_pasten_realize(b, gc), **small_pasten_realize(c, gb)}
    elif b == 1:
        ga, gc = deriv_gcd(a), deriv_gcd(c)
        psi = {**small_pasten_realize(a, gc), **small_pasten_realize(c, ga)}
    else:
        ga, gb, gc = deriv_gcd(a), deriv_gcd(b), deriv_gcd(c)
        X = a // ga + 1
        Y = (2 * ga * gc) // a + 1
        assert gc * ((ga * X) // a + 1) < (X + 1) * (Y + 1)
        fibers: dict[int, list[tuple[int, int]]] = {}
        for x in range(X + 1):
            for y in range(Y + 1):
                fibers.setdefault((ga * x + gb * y) % gc, []).append((x, y))
        best_fiber = max(fibers.values(), key=len)
        assert len(best_fiber) > (ga * X) // a + 1
        x0, y0 = best_fiber[0]
        found = None
        for x1, y1 in best_fiber:
            ua, ub = x1 - x0, y1 - y0
            if a * gb * ub - b * ga * ua != 0:
                found = (ua, ub)
                break
        assert found is not None
        ua, ub = found
        assert (ga * ua + gb * ub) % gc == 0
        uc = (ga * ua + gb * ub) // gc
        psi = {
            **small_pasten_realize(a, ua),
            **small_pasten_realize(b, ub),
            **small_pasten_realize(c, uc),
        }
    return psi


def verify_leibniz_and_local_divisibility() -> None:
    psi = {2: -3, 3: 5, 5: -7, 7: 11, 11: -13, 13: 17, 17: -19, 19: 23}
    assert pasten_deriv(psi, 0) == 0
    assert pasten_deriv(psi, 1) == 0
    for p, val in psi.items():
        assert pasten_deriv(psi, p) == val
        for k in range(5):
            expected = 0 if k == 0 else k * (p ** (k - 1)) * val
            assert pasten_deriv(psi, p**k) == expected

    for m in range(1, 46):
        for n in range(1, 46):
            assert (
                pasten_deriv(psi, m * n)
                == m * pasten_deriv(psi, n) + n * pasten_deriv(psi, m)
            )
    for n in range(1, 200):
        dn = pasten_deriv(psi, n)
        for p, e in factorize(n).items():
            assert dn % (p ** (e - 1)) == 0

    # Negative checks:
    # 1. At (a, b, c) = (1, 1, 2), D_psi(1) = 0 forces W_psi(1, 1) = 0 for all psi (3 <= c is sharp)
    for w2 in (-5, 0, 1, 7):
        assert pasten_wronskian({2: w2}, 1, 1) == 0
    # 2. Dropping additivity D_psi(a) + D_psi(b) = D_psi(c) breaks (abc / rad(abc)) | W:
    #    at (1, 8, 9), abc / rad(72) = 72 / 6 = 12, but psi = {2: 1, 3: 0} has D_psi(8) = 12,
    #    D_psi(9) = 0 (not additive!) and at (8, 1, 9) wait: try (3, 5, 8) with psi = {2: 0, 3: 1, 5: 0}:
    #    abc / rad(120) = 120 / 30 = 4, D_psi(3) = 1, D_psi(5) = 0, D_psi(8) = 0 (1 + 0 != 0),
    #    and W_psi(3, 5) = 3 * 0 - 5 * 1 = -5, which is NOT divisible by 4!
    assert (3 * 5 * 8) // rad(3 * 5 * 8) == 4
    assert pasten_wronskian({2: 0, 3: 1, 5: 0}, 3, 5) == -5
    assert -5 % 4 != 0
    # 3. Dropping coprimality gcd(a, b) = 1 breaks (abc / rad(abc)) | W even when additive:
    #    take a = 2, b = 6, c = 8 (gcd(2, 6) = 2), psi = {2: 2, 3: -7}:
    #    D_psi(2) = 2, D_psi(6) = 3*2 + 2*(-7) = -8, D_psi(8) = 3*4*2 = 24 (wait: choose psi = {2: 1, 3: 3}:
    #    D_psi(2) = 1, D_psi(6) = 3*1 + 2*3 = 9, D_psi(8) = 12 != 10; choose a = 4, b = 12, c = 16,
    #    psi = {2: 1, 3: 2}: D(4) = 4, D(12) = 2*6*1 + 1*4*2 = 20, D(16) = 4*8*1 = 32 != 24;
    #    choose psi = {2: 1, 3: 5}: D(4) = 4, D(12) = 12 + 20 = 32, D(16) = 32 != 36;
    #    choose a = 6, b = 12, c = 18: D(6) = 3*psi2 + 2*psi3, D(12) = 12*psi2 + 4*psi3,
    #    D(18) = 9*psi2 + 12*psi3; additivity 15*psi2 + 6*psi3 = 9*psi2 + 12*psi3 <=> psi2 = psi3!
    #    At psi = {2: 1, 3: 1}: D(6) = 5, D(12) = 16, D(18) = 21 = 5 + 16 (ADDITIVE!),
    #    W = 6*16 - 12*5 = 36, whereas abc / rad(6*12*18) = 1296 / 6 = 216, and 216 does NOT divide 36!)
    psi_nc = {2: 1, 3: 1}
    assert pasten_deriv(psi_nc, 6) + pasten_deriv(psi_nc, 12) == pasten_deriv(psi_nc, 18)
    assert pasten_wronskian(psi_nc, 6, 12) == 36
    assert (6 * 12 * 18) // rad(6 * 12 * 18) == 216
    assert 36 % 216 != 0
    print("  Leibniz rule, local prime-power divisibility, & 3 negative sharpness witnesses: OK")


def verify_bezout_pigeonhole_and_exponents() -> None:
    # Check x = 72 = 2^3 * 3^2, u = 2 witness: g_72 = 12, 108*psi(2) + 48*psi(3) = 24 <=> 9*psi(2) + 4*psi(3) = 2
    # No solution has |psi(2)| < 2 or |psi(3)| < 3, whereas mod-(v_{p_*}(x) * p) reduction succeeds!
    assert deriv_gcd(72) == 12
    for z2 in (-1, 0, 1):
        assert (24 - 108 * z2) % 48 != 0
    for z3 in (-2, -1, 0, 1, 2):
        assert (24 - 48 * z3) % 108 != 0
    psi_72 = small_pasten_realize(72, 2)
    assert pasten_deriv(psi_72, 72) == 24

    for x in range(2, 260):
        gx = deriv_gcd(x)
        rx = x // rad(x)
        prod_e = 1
        for e in factorize(x).values():
            prod_e *= e
        assert gx % rx == 0 and (rx * prod_e) % gx == 0
        for u in (-3, -1, 0, 1, 2, 5):
            small_pasten_realize(x, u)

    checked_triples = 0
    triples = [
        (a, c - a)
        for c in range(3, 85)
        for a in range(1, c)
        if math.gcd(a, c - a) == 1
    ] + [(1, 242), (1, 80), (1, 4374), (3, 125), (5, 27), (32, 49), (72, 125)]
    for a, b in triples:
        c = a + b
        psi = construct_pasten_deformation(a, b)
        da, db, dc = pasten_deriv(psi, a), pasten_deriv(psi, b), pasten_deriv(psi, c)
        assert da + db == dc
        W = pasten_wronskian(psi, a, b)
        assert W != 0
        abc = a * b * c
        assert W % (abc // rad(abc)) == 0
        log_norm = max(abs(psi.get(p, 0)) / p for p in factorize(abc))
        assert c / rad(abc) <= (big_omega(a) + big_omega(b)) * log_norm + 1e-12
        prod_e = 1
        for e in factorize(abc).values():
            prod_e *= e
        upper = 2.0 * (c / rad(abc)) * prod_e + 1.0 + 3.0 * big_omega(abc)
        assert log_norm <= upper + 1e-12
        checked_triples += 1

    # Check forward and reverse exponent algebra for theta in [0, 1)
    for theta in (0.0, 0.25, 0.5, 0.75, 0.9):
        for eps in (0.5, 0.1, 0.02):
            eta = 1.0 - theta
            delta_fwd = (eta * eta * eps) / (4.0 * (1.0 + eta * eps))
            assert delta_fwd > 0.0 and 1.0 - theta - 2.0 * delta_fwd > 0.0
            assert 1.0 / (1.0 - theta - 2.0 * delta_fwd) <= 1.0 / (1.0 - theta) + eps + 1e-15

            delta_rev = (eps / 2.0) / (eta * eta)
            alpha = 1.0 / eta + delta_rev
            diff = (theta + eps / 2.0) - (1.0 - 1.0 / alpha)
            expected_diff = (eps * eps / 4.0) / (eta + eps / 2.0)
            assert diff > 0.0 and abs(diff - expected_diff) < 1e-15
    print(f"  Bezout-pigeonhole construction ({checked_triples} triples) & theta in [0, 1) algebra: OK")


def verify_lean_sources() -> None:
    assert PASTEN_LEAN.is_file(), f"Missing {PASTEN_LEAN}"
    assert AUDIT_LEAN.is_file(), f"Missing required {AUDIT_LEAN}"

    raw = PASTEN_LEAN.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), 1):
        assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
            f"{PASTEN_LEAN.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
        )
    clean = check_forbidden.strip_comments_and_strings(raw)
    for line_no, code_line in enumerate(clean.splitlines(), 1):
        for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
            assert pattern.search(code_line) is None, (
                f"Forbidden token `{label}` in {PASTEN_LEAN.name}:{line_no}"
            )

    props = check_axioms.discover_propositions([PASTEN_LEAN])
    assert len(props) >= 20, f"Expected >= 20 propositions in {PASTEN_LEAN.name}, got {len(props)}"

    clean_audit = check_axioms.strip_lean_comments(AUDIT_LEAN.read_text(encoding="utf-8"))
    print_axioms_counts: dict[str, int] = {}
    for raw_line in clean_audit.splitlines():
        s = raw_line.strip()
        if s.startswith("#print axioms "):
            target = s[len("#print axioms ") :].strip()
            print_axioms_counts[target] = print_axioms_counts.get(target, 0) + 1

    expected_qnames = [qname for _, qname, _, _ in props]
    assert len(set(expected_qnames)) == len(props), "Duplicate proposition names in PastenLogDerivativeAbc"
    for qname in expected_qnames:
        cnt = print_axioms_counts.get(qname, 0)
        assert cnt == 1, (
            f"Expected exactly 1 `#print axioms {qname}` line in scripts/AuditAxioms.lean, got {cnt}"
        )
    print(f"  AuditAxioms exact 1-to-1 coverage ({len(props)}/{len(props)} propositions): OK")


def main() -> int:
    print("=== Track 17B: PastenLogDerivativeAbc ===")
    verify_leibniz_and_local_divisibility()
    verify_bezout_pigeonhole_and_exponents()
    verify_lean_sources()
    print("\nAll Track 17B PastenLogDerivativeAbc checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
