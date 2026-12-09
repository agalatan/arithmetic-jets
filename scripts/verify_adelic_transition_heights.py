#!/usr/bin/env python3
"""Executable mathematical & source-hygiene verification for Track 17A (Issue #219):
`ArithmeticJets/AdelicTransitionHeights.lean`.

Exercises using only the Python standard library (`itertools`, `math`, `pathlib`, `sys`):
1. Adelic Newton-Archimedean Transition Heights & Discrete Lattice-Box Cancellation:
   - Exact discrete `D x n` box enumeration vs `prod_j (2 * floor(H / T_j) + 1)^n` across
     `n in {1, 2}`, `D in {2, 3}` (plus negative check on off-by-one factor `2 * floor(H / T_j)`).
   - Sharp active-threshold discrete box-counting sandwich (`0` lower slack and
     `+ n * activeCount * log 3 <= + n * D * log 3` upper bound) and quantized chamber slopes
     `0, n, 2n, ..., D * n` across sorted thresholds.
   - Exact logarithmic Archimedean volume cancellation across distinct real ball scales `V`,
     uniform `n * D * log 3` discrete log-ratio bound, sharp `1 +/- T_j / (2 H)` multiplicative
     ratio sandwich, and convergence of the discrete box ratio to `prod_j (M_1(j) / M_0(j))` as
     `H -> infinity`.
2. Critical-Threshold Even Cardinalities `2 * m` & Sharp Single-Unit Height Collapse:
   - Exact forward-difference / Newton bijection (`newtonSeq` <-> `newtonEval`), divisibility
     `lcm(1, ..., k) | k! | jetMod(k)`, and global congruence preservation
     `d | (branchJet(m, c)(x + d) - branchJet(m, c)(x))` across `x in 0..20, d in 1..16`.
   - Exhaustive arbitrary-precision integer backtracking search over all divided-congruence
     prefixes `(u_1, ..., u_{k_max})` under `criticalHeightCap(m, r)` for `m = 0, 1, 2, 3, 4, 5`,
     confirming strict monotonicity of `criticalHeightCap(m, r)`, exact survival of the `2 * m`
     branches `branchJet(m, c)` (`c in {-m..-1} U {1..m}`), and the single-unit collapse from
     `2` continuing branches `{f_*, -f_*}` at `H_1(r)` to `0` continuing branches (only the zero
     prefix `u = 0`) at `H_1(r) - 1`.
3. Source-hygiene (`<= 100` cols, `0` forbidden tokens via `check_forbidden`) and required exact
   `== 1` whole-identifier `scripts/AuditAxioms.lean` registration of every proposition in
   `AdelicTransitionHeights.lean`.
"""

from __future__ import annotations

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

ATH_LEAN = ROOT / "ArithmeticJets" / "AdelicTransitionHeights.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def transition_height(n: int, v_scales: list[float], moduli: list[float], j: int) -> float:
    return (moduli[j] ** (1.0 / n)) * (v_scales[j] / v_scales[j + 1])


def box_card_formula(n: int, thresholds: list[float], height: float) -> int:
    prod = 1
    for tj in thresholds:
        prod *= (2 * math.floor(height / tj) + 1) ** n
    return prod


def log_profile(n: int, thresholds: list[float], height: float) -> float:
    return n * sum(max(0.0, math.log(height / tj)) for tj in thresholds)


def verify_adelic_box_and_cancellation() -> None:
    # 1. Exact enumeration vs closed-form product formula
    for n, thresholds, height in (
        (1, [1.5, 2.5, 6.0], 5.2),
        (2, [2.0, 3.5], 4.1),
    ):
        ranges = [range(-math.floor(height / tj), math.floor(height / tj) + 1) for tj in thresholds]
        coord_factors = [list(itertools.product(r, repeat=n)) for r in ranges]
        enumerated = list(itertools.product(*coord_factors))
        for pt in enumerated:
            for j, tj in enumerate(thresholds):
                for coord in pt[j]:
                    assert abs(coord) * tj <= height + 1e-12
        assert len(enumerated) == box_card_formula(n, thresholds, height)
        # Negative check: dropping `+ 1` strictly undercounts
        wrong = 1
        for tj in thresholds:
            wrong *= (2 * math.floor(height / tj)) ** n
        assert wrong < len(enumerated)

    # 2. Active-threshold discrete sandwich & quantized chamber slopes across sorted thresholds
    sorted_t = [1.2, 3.4, 9.5, 22.0]
    d_dim = len(sorted_t)
    for n in (1, 2, 3):
        for h in (0.6, 1.2, 2.5, 5.0, 15.0, 50.0):
            prof = log_profile(n, sorted_t, h)
            log_card = math.log(box_card_formula(n, sorted_t, h))
            active_cnt = sum(1 for tj in sorted_t if tj <= h)
            assert prof <= log_card + 1e-12
            assert log_card <= prof + n * active_cnt * math.log(3.0) + 1e-12
            assert log_card <= prof + n * d_dim * math.log(3.0) + 1e-12

        # Check exact quantized slopes k * n inside each chamber (T_{k-1}, T_k):
        chambers = [
            (0, 0.4, 0.9),
            (1, 1.5, 3.0),
            (2, 4.0, 8.5),
            (3, 10.5, 20.0),
            (4, 25.0, 60.0),
        ]
        for k, h1, h2 in chambers:
            diff = log_profile(n, sorted_t, h2) - log_profile(n, sorted_t, h1)
            expected_slope_diff = (k * n) * (math.log(h2) - math.log(h1))
            assert abs(diff - expected_slope_diff) < 1e-12

    # 3. Exact Archimedean cancellation across wildly distinct real scale sequences V_a vs V_b
    n = 2
    m0 = [2.0, 6.0, 12.0]
    m1 = [3.0, 15.0, 60.0]
    d_dim = len(m0)
    v_a = [1.0, 0.4, 0.09, 0.015]
    v_b = [100.0, 7.0, 53.0, 0.2]
    expected_log_shift = sum(math.log(m1[j]) - math.log(m0[j]) for j in range(d_dim))
    expected_ratio = math.prod(m1[j] / m0[j] for j in range(d_dim))

    for v_scales in (v_a, v_b):
        t0 = [transition_height(n, v_scales, m0, j) for j in range(d_dim)]
        t1 = [transition_height(n, v_scales, m1, j) for j in range(d_dim)]
        for j in range(d_dim):
            assert abs(((t1[j] / t0[j]) ** n) - (m1[j] / m0[j])) < 1e-12
        h_min = max(max(t0), max(t1))
        for mult in (1.5, 10.0, 200.0, 5000.0):
            h = h_min * mult
            # Exact continuous profile cancellation (independent of V and H)
            prof_diff = log_profile(n, t0, h) - log_profile(n, t1, h)
            assert abs(prof_diff - expected_log_shift) < 1e-11
            # Discrete box log-ratio bound <= n * D * log 3
            c0 = box_card_formula(n, t0, h)
            c1 = box_card_formula(n, t1, h)
            assert abs((math.log(c0) - math.log(c1)) - expected_log_shift) <= (
                n * d_dim * math.log(3.0) + 1e-12
            )
            # Multiplicative 1 +/- T_j / (2 H) sandwich
            lo_prod = math.prod(
                (m1[j] / m0[j]) * (((1.0 - t0[j] / (2.0 * h)) / (1.0 + t1[j] / (2.0 * h))) ** n)
                for j in range(d_dim)
            )
            hi_prod = math.prod(
                (m1[j] / m0[j]) * (((1.0 + t0[j] / (2.0 * h)) / (1.0 - t1[j] / (2.0 * h))) ** n)
                for j in range(d_dim)
            )
            ratio = c0 / c1
            assert lo_prod - 1e-12 <= ratio <= hi_prod + 1e-12

        # Asymptotic convergence check at H = 5000 * h_min
        h_big = h_min * 5000.0
        ratio_big = box_card_formula(n, t0, h_big) / box_card_formula(n, t1, h_big)
        assert abs(ratio_big - expected_ratio) / expected_ratio < 1e-3


def jet_mod(k: int) -> int:
    if k == 0:
        return 1
    if k == 1:
        return 4
    val = 4
    for r in range(2, k + 1):
        val = r * (1 << (4 * r + 10)) * val
    return val


def start_deg(m: int) -> int:
    return 2 * (m + 1)


def branch_newton(m: int, c: int, k: int) -> int:
    k0 = start_deg(m)
    if k == k0:
        return c * jet_mod(k0)
    if k > k0 and (k - k0) % 2 == 0:
        sgn = 1 if c >= 0 else -1
        half = (k - k0) // 2
        return sgn * (jet_mod(k) if half % 2 == 0 else -jet_mod(k))
    return 0


def branch_jet(m: int, c: int, x: int) -> int:
    return sum(branch_newton(m, c, k) * math.comb(x, k) for k in range(1, x + 1))


def pos_height_cap(m: int, r: int) -> int:
    k0 = start_deg(m)
    if r < k0:
        return r
    return max(abs(branch_jet(m, 1, r)), abs(branch_jet(m, m, r)))


def critical_height_cap(m: int, r: int) -> int:
    if m == 0:
        return max(0, pos_height_cap(1, r) - 1)
    return pos_height_cap(m, r)


def fwd_diff_iter(vals: list[int], order: int, x: int) -> int:
    cur = vals[x : x + order + 1]
    for _ in range(order):
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
    return cur[0]


def verify_even_cardinalities_and_single_unit_collapse() -> None:
    # 1. Verify lcm(1..k) | k! | jetMod(k), forward-difference Newton recovery, and global
    #    congruence preservation d | (f(x + d) - f(x))
    lcm_acc = 1
    for k in range(1, 14):
        lcm_acc = math.lcm(lcm_acc, k)
        fac = math.factorial(k)
        mk = jet_mod(k)
        assert fac % lcm_acc == 0
        assert mk % fac == 0

    for m in (1, 2, 3):
        for c in (-m, -1, 1, m):
            table = [branch_jet(m, c, x) for x in range(40)]
            assert table[0] == 0
            for k in range(1, 14):
                assert fwd_diff_iter(table, k, 0) == branch_newton(m, c, k)
            for x in range(21):
                for d in range(1, 17):
                    assert (table[x + d] - table[x]) % d == 0

    # 2. Exhaustive arbitrary-precision integer backtracking tree search for m = 0..5
    for m in range(6):
        k_max = start_deg(max(1, m)) + 6
        caps = [critical_height_cap(m, r) for r in range(1, k_max + 1)]
        # Strict monotonicity in r => prefix supremum bound == pointwise bound
        assert all(caps[i] < caps[i + 1] for i in range(len(caps) - 1))
        if m >= 1:
            assert all(v >= 1 for v in caps)
        else:
            assert all(caps[i] == critical_height_cap(1, i + 1) - 1 for i in range(len(caps)))

        def search_prefixes(k: int, u_prefix: list[int]):
            if k > k_max:
                yield tuple(u_prefix)
                return
            base = sum(u_prefix[j - 1] * math.comb(k, j) for j in range(1, k))
            mk = jet_mod(k)
            hk = critical_height_cap(m, k)
            lo = -((hk + base) // mk)
            hi = (hk - base) // mk
            for ck in range(lo - 1, hi + 2):
                if abs(base + ck * mk) <= hk:
                    yield from search_prefixes(k + 1, u_prefix + [ck * mk])

        all_prefixes = list(search_prefixes(1, []))
        continuing = [u for u in all_prefixes if u[-1] != 0]
        expected_branches = []
        if m >= 1:
            for c in list(range(-m, 0)) + list(range(1, m + 1)):
                expected_branches.append(tuple(branch_newton(m, c, k) for k in range(1, k_max + 1)))

        assert len(continuing) == 2 * m
        assert set(continuing) == set(expected_branches)
        # Single-unit collapse check at m = 0 (H_1(r) - 1): ONLY the zero tuple survives!
        if m == 0:
            assert all_prefixes == [tuple(0 for _ in range(k_max))]


def verify_lean_sources() -> None:
    assert ATH_LEAN.is_file(), f"Missing {ATH_LEAN}"
    raw = ATH_LEAN.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), 1):
        assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
            f"{ATH_LEAN.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
        )
    clean = check_forbidden.strip_comments_and_strings(raw)
    for line_no, code_line in enumerate(clean.splitlines(), 1):
        for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
            assert pattern.search(code_line) is None, (
                f"Forbidden token `{label}` in {ATH_LEAN.name}:{line_no}"
            )

    assert "public import ArithmeticJets.SimultaneousMinima" in clean

    props = check_axioms.discover_propositions([ATH_LEAN])
    assert len(props) >= 45, f"Expected >= 45 propositions in {ATH_LEAN.name}, got {len(props)}"

    required_theorems = (
        "theorem adelicTransitionHeight_pos",
        "theorem adelicTransitionHeight_pow",
        "theorem adelicTransitionHeight_ratio_pow",
        "theorem card_adelicNewtonBox",
        "theorem adelicNewtonBox_log_card_active_sandwich",
        "theorem adelicNewtonBox_log_card_sandwich",
        "theorem adelicLogProfile_chamber_eq",
        "theorem adelicLogProfile_chamber_diff",
        "theorem adelicLogProfile_archimedean_cancellation",
        "theorem adelicNewtonBox_log_ratio_bound",
        "theorem adelicNewtonBox_ratio_multiplicative_sandwich",
        "theorem tendsto_adelicNewtonBox_card_ratio",
        "theorem newtonSeq_newtonEval",
        "theorem newtonEval_newtonSeq",
        "theorem isPolynomialJet_iff_eventually_zero",
        "theorem lcmUpTo_dvd_jetMod",
        "theorem isDividedCongruenceJet_iff_newtonSeq",
        "theorem isDividedCongruenceJet_imp_congruencePreserving",
        "theorem card_evenCardJetFinset",
        "theorem monotone_criticalHeightCap",
        "theorem prefix_bound_iff_pointwise_bound",
        "theorem eq_zero_of_le_criticalHeightCap_zero",
        "theorem mem_evenCardJetFinset_of_le_posHeightCap",
        "theorem criticalNonpolyJetSet_eq_evenCardJetFinset",
        "theorem natCard_criticalNonpolyJetSet",
        "theorem single_unit_height_collapse",
    )
    for decl in required_theorems:
        assert decl in clean, f"Missing `{decl}` in {ATH_LEAN.name}"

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
    verify_adelic_box_and_cancellation()
    verify_even_cardinalities_and_single_unit_collapse()
    verify_lean_sources()
    props = check_axioms.discover_propositions([ATH_LEAN])
    print(
        f"[OK] verify_adelic_transition_heights: verified D x n discrete Newton box counts, "
        f"piecewise-linear quantized slopes, exact & asymptotic Archimedean volume cancellation, "
        f"exhaustive backtracking for even cardinalities 2*m (m=0..5) and single-unit collapse "
        f"H_1 vs H_1 - 1, and {len(props)}/{len(props)} AuditAxioms lines."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
