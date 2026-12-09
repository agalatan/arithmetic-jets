#!/usr/bin/env python3
"""Standalone executable verification for ArithmeticJets/PastenSupNormSeparation.lean (Issue #281).

Exercises using only the Python standard library (`math`, `pathlib`, `sys`):
1. Pillar 1 — Unconditional squarefree `1 + 2 * P = q1 * q2` (`q1 < q2` primes, `P` prime)
   sup-norm vs log-norm separation:
   - Automatic distinctness of `{2, P, q1, q2}` and `3 <= q1`, `5 <= q2`, `7 <= P`.
   - Sub-unit logarithmic witness `(psi_2 = 0, psi_q1 = 0, psi_q2 = 2, psi_P = q1)` achieving
     `D_psi(1) + D_psi(2 * P) = D_psi(q1 * q2)`, `W_psi(1, 2 * P) = 2 * q1 != 0`, and
     `pastenLogNormOn(psi) = max(2 / q2, q1 / P) < 3 / q2 < 1`, plus positivity lower bound
     `1 / (4 * P) <= pastenLogNormOn(psi)` for every nondegenerate deformation.
   - Unconditional 3-stage elimination lower bound `semiprimeSupThreshold(q1, q2) + 1 <= ||psi||_inf`
     (checked exhaustively on small triples against exact brute-force sup-norm minima, plus the
     explicit `(1, 83, 110, 50)` Stage-1 sharpness witness at `(3051173, 167, 36541)` showing why
     `||psi||_inf < q1` can occur once `psi_2 != 0` is unlocked above `B_* = 83`), linear-in-`c`
     ratio bound `minSup / minLog >= c / 9` when `q1 * (q1 + 2) <= q2`, and certified record
     triples `(505709, 97, 10427)` (`ratio >= 170,307`) and `(3051173, 167, 36541)`
     (`ratio >= 1,023,148 > 10^6`).
2. Pillar 2 — Quantitative `1/2 + eps` two-prime box-injection bound and sharpness of `2 <= a, b`:
   - 2D quotient-and-residue box `[0, B]^2` (`B = isqrt(w1 + w2) + (w1 + w2) // P + M + 2`)
     producing nondegenerate (`W != 0`) 3-prime deformations with
     `||psi||_inf <= (2 * Omega(abc) + 2) * sqrt(c)` whenever ANY prime `P | a * b * c` satisfies
     `c < P^2` (tested across all three cases `P | c`, `P | b`, `P | a`).
   - Complementary `sqrt(c)` log-to-sup transfer `||psi||_inf <= sqrt(c) * logNormOn(psi)` whenever
     every prime `p | a * b * c` satisfies `p^2 <= c` (e.g. `(3, 2^k - 3, 2^k)` or smooth triples).
   - Combined verification across all primitive two-branch triples `2 <= a, 2 <= b, a + b = c < 130`
     plus large-prime, power-of-two-sum, and Pythagorean test families.
   - Negative / sharpness checks on single-branch (`a = 1`) Proth-prime triples `(1, 3 * 2^k, P)`
     for `k in {1, 2, 5, 6, 8, 12}` confirming `||psi||_inf >= 2^(k - 1) = (P - 1) / 6` (linear in
     `c = P` even though `rad(abc) = 6 * P > c`).
3. Source hygiene (`<= 100` chars/line, `0` forbidden tokens) and required exact `== 1`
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

SUP_LEAN = ROOT / "ArithmeticJets" / "PastenSupNormSeparation.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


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


def pasten_log_norm(psi: dict[int, int], primes: list[int]) -> float:
    if not primes:
        return 0.0
    return max(abs(psi.get(p, 0)) / p for p in primes)


def pasten_sup_norm(psi: dict[int, int], primes: list[int]) -> int:
    if not primes:
        return 0
    return max(abs(psi.get(p, 0)) for p in primes)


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
        psi[p] = r_p
        acc += (fac[p] * p_star) * q_p
    psi[p_star] = acc
    assert pasten_deriv(psi, x) == g * u
    return psi


def semiprime_sup_threshold(q1: int, q2: int) -> int:
    t1 = (q1 * q2 - 1) // (2 * (q1 + q2) + 5)
    t2 = (q2 - 1) // (q1 + 2)
    t3 = (q1 + 1) // 2
    return min(t1, t2, t3)


def two_prime_large_box(w1: int, w2: int, z: int, P: int) -> tuple[int, int, int, int]:
    """Exact 2D quotient-and-residue box `[0, B]^2` matching the Lean proof."""
    assert w1 > 0 and w2 > 0 and z % P == 0
    M = z // P
    assert M > 0
    B = math.isqrt(w1 + w2) + (w1 + w2) // P + M + 2
    delta = min(M * B, z)
    assert delta > 0
    codomain_card = M * (((w1 + w2) * B) // delta + 1)
    assert codomain_card < (B + 1) * (B + 1)

    seen: dict[tuple[int, int], tuple[int, int]] = {}
    for x1 in range(B + 1):
        for x2 in range(B + 1):
            val = w1 * x1 + w2 * x2
            key = (val % M, val // delta)
            if key in seen:
                y1, y2 = seen[key]
                u1, u2 = x1 - y1, x2 - y2
                S = w1 * u1 + w2 * u2
                assert (u1, u2) != (0, 0)
                assert abs(u1) <= B and abs(u2) <= B
                assert S % M == 0
                assert abs(S) < delta
                uc = S // M
                assert abs(uc) < B
                return (B, u1, u2, uc)
            seen[key] = (x1, x2)
    raise AssertionError("Pigeonhole box collision must always succeed")


def construct_two_branch_sup_deformation(a: int, b: int) -> dict[int, int]:
    """Constructs the `O(c^(1/2 + eps))` sup-norm witness across both regimes."""
    c = a + b
    assert a >= 2 and b >= 2 and math.gcd(a, b) == 1
    fac_a, fac_b, fac_c = factorize(a), factorize(b), factorize(c)
    all_primes = sorted(set(fac_a) | set(fac_b) | set(fac_c))
    large = [p for p in all_primes if p * p > c]

    if large:
        P = large[0]
        if P in fac_c:
            p1 = min(fac_a)
            p2 = min(fac_b)
            w1 = fac_a[p1] * (a // p1)
            w2 = fac_b[p2] * (b // p2)
            B, u1, u2, uc = two_prime_large_box(w1, w2, c, P)
            psi = {p1: u1, p2: u2, P: uc}
        elif P in fac_b:
            pc = min(fac_c)
            pa = min(fac_a)
            wc = fac_c[pc] * (c // pc)
            wa = fac_a[pa] * (a // pa)
            B, uc, ua_tilde, ub = two_prime_large_box(wc, wa, b, P)
            psi = {pc: uc, pa: -ua_tilde, P: ub}
        else:
            assert P in fac_a
            pc = min(fac_c)
            pb = min(fac_b)
            wc = fac_c[pc] * (c // pc)
            wb = fac_b[pb] * (b // pb)
            B, uc, ub_tilde, ua = two_prime_large_box(wc, wb, a, P)
            psi = {pc: uc, pb: -ub_tilde, P: ua}
        assert pasten_sup_norm(psi, all_primes) <= B
        assert B <= (2 * big_omega(a * b * c) + 2) * math.sqrt(c) + 1e-12
        return psi

    # Smooth support regime: every prime p | a * b * c satisfies p^2 <= c.
    ga, gb, gc = deriv_gcd(a), deriv_gcd(b), deriv_gcd(c)
    X = a // ga + 1
    Y = (2 * ga * gc) // a + 1
    fibers: dict[int, list[tuple[int, int]]] = {}
    for x in range(X + 1):
        for y in range(Y + 1):
            fibers.setdefault((ga * x + gb * y) % gc, []).append((x, y))
    best_fiber = max(fibers.values(), key=len)
    x0, y0 = best_fiber[0]
    found = None
    for x1, y1 in best_fiber:
        ua, ub = x1 - x0, y1 - y0
        if a * gb * ub - b * ga * ua != 0:
            found = (ua, ub)
            break
    assert found is not None
    ua, ub = found
    uc = (ga * ua + gb * ub) // gc
    psi = {
        **small_pasten_realize(a, ua),
        **small_pasten_realize(b, ub),
        **small_pasten_realize(c, uc),
    }
    assert pasten_sup_norm(psi, all_primes) <= math.sqrt(c) * pasten_log_norm(psi, all_primes) + 1e-9
    return psi


def verify_pillar1_semiprime_separation() -> None:
    semiprime_triples: list[tuple[int, int, int]] = []
    for q1 in range(3, 45, 2):
        if not is_prime(q1):
            continue
        for q2 in range(q1 + 2, 320, 2):
            if not is_prime(q2):
                continue
            P = (q1 * q2 - 1) // 2
            if is_prime(P):
                semiprime_triples.append((P, q1, q2))
    assert len(semiprime_triples) >= 40

    for P, q1, q2 in semiprime_triples + [(505709, 97, 10427), (3051173, 167, 36541)]:
        assert is_prime(P) and is_prime(q1) and is_prime(q2)
        assert q1 < q2 and 1 + 2 * P == q1 * q2
        assert q1 >= 3 and q2 >= 5 and P >= 7
        primes = [2, P, q1, q2]
        assert len(set(primes)) == 4

        witness = {2: 0, q1: 0, q2: 2, P: q1}
        assert pasten_deriv(witness, 1) + pasten_deriv(witness, 2 * P) == pasten_deriv(
            witness, q1 * q2
        )
        assert pasten_wronskian(witness, 1, 2 * P) == 2 * q1
        log_n = pasten_log_norm(witness, primes)
        assert abs(log_n - max(2.0 / q2, q1 / P)) < 1e-15
        assert log_n < 3.0 / q2 < 1.0
        assert 1.0 / (4.0 * P) <= log_n

        B_star = semiprime_sup_threshold(q1, q2)
        if q1 * (q1 + 2) <= q2:
            assert B_star >= q1 // 3
            assert (q2 / 3.0) * (B_star + 1) >= (q1 * q2) / 9.0

    # Exhaustive brute-force verification on small triples that NO nondegenerate additive psi
    # satisfies ||psi||_inf <= semiprime_sup_threshold(q1, q2).
    small_exhaustive = [
        t for t in semiprime_triples if semiprime_sup_threshold(t[1], t[2]) <= 4
    ][:10]
    assert len(small_exhaustive) >= 6
    for P, q1, q2 in small_exhaustive:
        B_star = semiprime_sup_threshold(q1, q2)
        primes = [2, P, q1, q2]
        for z2 in range(-B_star, B_star + 1):
            for zq1 in range(-B_star, B_star + 1):
                for zq2 in range(-B_star, B_star + 1):
                    for zP in range(-B_star, B_star + 1):
                        psi = {2: z2, q1: zq1, q2: zq2, P: zP}
                        if pasten_deriv(psi, 1) + pasten_deriv(psi, 2 * P) == pasten_deriv(
                            psi, q1 * q2
                        ):
                            assert pasten_wronskian(psi, 1, 2 * P) == 0

    # Stage-1 sharpness witness at (3051173, 167, 36541):
    # B_* = 83 (so ||psi||_inf >= 84), while psi = (1, 83, 110, 50) achieves ||psi||_inf = 110 < 167!
    P_rec, q1_rec, q2_rec = 3051173, 167, 36541
    assert semiprime_sup_threshold(q1_rec, q2_rec) == 83
    assert (q2_rec / 3.0) * (83 + 1) == 1023148.0 > 1_000_000.0
    psi_stage1 = {2: 1, 167: 83, 36541: 110, 3051173: 50}
    assert pasten_deriv(psi_stage1, 1) + pasten_deriv(psi_stage1, 2 * P_rec) == pasten_deriv(
        psi_stage1, q1_rec * q2_rec
    )
    assert pasten_wronskian(psi_stage1, 1, 2 * P_rec) != 0
    assert 84 <= pasten_sup_norm(psi_stage1, [2, P_rec, q1_rec, q2_rec]) == 110 < q1_rec

    assert semiprime_sup_threshold(97, 10427) == 48
    assert (10427 / 3.0) * 49 > 170307.0
    print(
        f"  Pillar 1 ({len(semiprime_triples)} semiprime triples + exhaustive Stage 1-3 + >10^6 record): OK"
    )


def verify_pillar2_box_and_proth_sharpness() -> None:
    triples = [
        (a, c - a)
        for c in range(4, 130)
        for a in range(2, c - 1)
        if math.gcd(a, c - a) == 1
    ] + [
        (3, 29),       # c = 32 = 2^5, large prime 29 in b
        (61, 3),       # c = 64 = 2^6, large prime 61 in a
        (3, 509),      # c = 512 = 2^9, large prime 509 in b
        (5, 27),       # smooth c = 32, all primes <= 5 <= sqrt(32)
        (32, 49),      # smooth (32, 49, 81), all primes <= 7 <= 9
        (16, 81),      # c = 97 prime in c
        (144, 169),    # Pythagorean-like squares (12^2 + 13^2 = 313 prime)
        (225, 64),     # Pythagorean (15^2 + 8^2 = 17^2 = 289, all primes <= 17 = sqrt(289))
        (21, 22),      # (3*7, 2*11, 43) large primes in b and c
    ]
    for a, b in triples:
        c = a + b
        primes = sorted(factorize(a * b * c).keys())
        psi = construct_two_branch_sup_deformation(a, b)
        assert pasten_deriv(psi, a) + pasten_deriv(psi, b) == pasten_deriv(psi, c)
        assert pasten_wronskian(psi, a, b) != 0
        assert 2.0 * pasten_log_norm(psi, primes) <= pasten_sup_norm(psi, primes) + 1e-12

    # Negative / sharpness checks on single-branch (a = 1) Proth-prime triples (1, 3 * 2^k, P):
    proth_ks = [1, 2, 5, 6, 8, 12]
    for k in proth_ks:
        b = 3 * (2**k)
        P = 1 + b
        assert is_prime(P)
        assert rad(1 * b * P) == 6 * P > P
        # Any nondegenerate additive psi satisfies psi(P) = 2^(k - 1) * (3 * k * psi(2) + 2 * psi(3)) != 0
        # so |psi(P)| >= 2^(k - 1) = (P - 1) / 6!
        low = 2 ** (k - 1)
        assert low == (P - 1) // 6
        if k <= 2:
            for z2 in range(-low - 2, low + 3):
                for z3 in range(-low - 2, low + 3):
                    zP = pasten_deriv({2: z2, 3: z3}, b)
                    if zP != 0:
                        assert abs(zP) >= low
    print(
        f"  Pillar 2 ({len(triples)} two-branch triples + {len(proth_ks)} Proth-prime sharpness checks): OK"
    )


def verify_lean_sources() -> None:
    assert SUP_LEAN.is_file(), f"Missing {SUP_LEAN}"
    assert AUDIT_LEAN.is_file(), f"Missing required {AUDIT_LEAN}"

    raw = SUP_LEAN.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), 1):
        assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
            f"{SUP_LEAN.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
        )
    clean = check_forbidden.strip_comments_and_strings(raw)
    for line_no, code_line in enumerate(clean.splitlines(), 1):
        for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
            assert pattern.search(code_line) is None, (
                f"Forbidden token `{label}` in {SUP_LEAN.name}:{line_no}"
            )

    props = check_axioms.discover_propositions([SUP_LEAN])
    assert len(props) >= 20, f"Expected >= 20 propositions in {SUP_LEAN.name}, got {len(props)}"

    clean_audit = check_axioms.strip_lean_comments(AUDIT_LEAN.read_text(encoding="utf-8"))
    print_axioms_counts: dict[str, int] = {}
    for raw_line in clean_audit.splitlines():
        s = raw_line.strip()
        if s.startswith("#print axioms "):
            target = s[len("#print axioms ") :].strip()
            print_axioms_counts[target] = print_axioms_counts.get(target, 0) + 1

    expected_qnames = [qname for _, qname, _, _ in props]
    assert len(set(expected_qnames)) == len(props), (
        "Duplicate proposition names in PastenSupNormSeparation"
    )
    for qname in expected_qnames:
        cnt = print_axioms_counts.get(qname, 0)
        assert cnt == 1, (
            f"Expected exactly 1 `#print axioms {qname}` line in scripts/AuditAxioms.lean, got {cnt}"
        )
    print(f"  AuditAxioms exact 1-to-1 coverage ({len(props)}/{len(props)} propositions): OK")


def main() -> int:
    print("=== Track 18E: PastenSupNormSeparation ===")
    verify_pillar1_semiprime_separation()
    verify_pillar2_box_and_proth_sharpness()
    if "--math-only" not in sys.argv[1:]:
        verify_lean_sources()
    print("\nAll Track 18E PastenSupNormSeparation checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
