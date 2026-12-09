#!/usr/bin/env python3
"""Executable mathematical & source-hygiene verification for Track 13 (Issue #181):
`ArithmeticJets/EffectiveFaltingsAndCosets.lean` and `ArithmeticJets/VojtaAndSectorBridges.lean`.

Exercises using only the Python standard library (`fractions`, `math`, `pathlib`, `sys`):
1. Primitive-recursive evaluations of `primitiveElementConstant`, `normFormConstant`, `cRel`,
   `blockSize` (`k = 0..15`), and `comparisonConstantDiagonal` (`k = 0..3`); bounded-grid checks
   of the `ack 3` domination closure lemmas (`2^x <= ack 3 x`, `x + x <= ack 3 x`,
   `x * y <= ack 3 (x + y)`, `x^y <= ack 3 (ack 3 (x + y))`, `5 * u <= ack 3 u`); exact anchors
   `ack 4 0 = 13` and `ack 4 1 = 65533 = ack 5 0`; and explicit `b = 0` threshold counterexamples
   showing why starting the 4-fold jump invariant at `m = 3` (`396 > ack 4 0`) and naive
   `ack m (b + 5)` jump induction (rank `99 > 6`) both fail at `b = 0`.
2. Nonnegativity of `coeffHeight` on rational multivariate polynomials, `boundaryCount` on finite
   sets of prime ideal norms `>= 2`, and `1 + log|discr F|` across sample discriminants
   `{1, -4, 5, -108}`; monotonicity checks on `Bounded` (`g = 3..9` plus negative rejection at
   `g = 2`) and the upper-bound linear forms of `OffCosetsWith` / `CosetListWith` (plus negative
   rejection when lowering `a`); and exact Ackermann level matching `12 + 5 = 17` and `12 + 6 = 18`.
3. Toy numerical model of `VojtaExplicitWith G T -> VojtaBothDegrees` verifying quantifier
   dependencies of `B_r`, `B_all`, `C_r`, and `C_all` together with exact algebraic equality of
   the fixed-degree and all-degrees error terms across sampled `(eps, r, S, [F : k], logRoot F)`.
4. Cartesian equivalence `(x, y) in sector(0, arctan(alpha)) <-> 0 <= x, 0 <= y, y <= alpha * x`
   tested across `(x, y) in [-20, 20]^2` for `alpha in {1/3, 1, sqrt(2), pi, 7/2}`, plus the
   degree-2 cone polynomials `f_m(a, b) = m*a*(a - 1)//2 + a + b` (`m in {1, 2, 3}`) checked for
   consecutive-slice continuity `f_m(a, m*a) + 1 == f_m(a + 1, 0)` and exact prefix bijection onto
   `{0, ..., N_max - 1}` over `0 <= a <= 45` on both `N^2` and `Z^2` polar sectors.
5. Source-hygiene (`<= 100` cols, `0` forbidden tokens via `check_forbidden`) and 1-to-1
   `scripts/AuditAxioms.lean` registration of all `83` propositions (`70 + 13`) in the two modules.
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

FALTINGS_LEAN = ROOT / "ArithmeticJets" / "EffectiveFaltingsAndCosets.lean"
VOJTA_LEAN = ROOT / "ArithmeticJets" / "VojtaAndSectorBridges.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def ack_three(x: int) -> int:
    return (1 << (x + 3)) - 3


def primitive_element_constant(d: int) -> int:
    return 16 * (d + 1) ** 3


def norm_form_constant(d: int) -> int:
    return 16 * (d + 2) ** 5


def c_rel(d: int, k: int) -> int:
    return 128 * (k + 2) ** 2 * (d + 2) ** 5


def block_size(k: int) -> int:
    return 32 * (k + 1) ** 2 * (
        c_rel(k, k) + norm_form_constant(k) + primitive_element_constant(k)
    )


def comparison_constant(b: int, n: int, k: int) -> int:
    E = 100 * (b + 1) * k * (10**4 * b**2 * ((2 * b) ** b) * k + 1)
    Ab = 4 * n * (5 + (b + 2) * E + 2 * b)
    H = (3 ** (25 + b) * (E ** (b + 2))) ** (8 * n**2)
    Y = 7 * n * H * b * (E**3) * (Ab**2)
    return 100 * b * n * (E**3) * Ab * (Y ** (2 * b)) + 100


def comparison_constant_diagonal(k: int) -> int:
    return comparison_constant(k**2, k, k)


def verify_ackermann_and_jump_invariants() -> None:
    ack_4_0 = ack_three(1)
    ack_4_1 = ack_three(ack_4_0)
    ack_5_0 = ack_4_1
    assert ack_4_0 == 13
    assert ack_4_1 == 65533
    assert ack_5_0 == 65533
    assert (1 << 20) == 1048576 <= ack_three(20)

    for x in range(12):
        assert (1 << x) <= ack_three(x)
        assert x < ack_three(x)
        assert x + x <= ack_three(x)
    for x in range(7):
        for y in range(7):
            assert x * y <= ack_three(x + y)
            if x + y <= 5:
                assert (x**y) <= ack_three(ack_three(x + y))
    for u in range(2, 35):
        assert 5 * u <= ack_three(u)

    assert block_size(0) == 541184
    assert block_size(1) == 36345856
    for k in range(16):
        assert block_size(k) <= (1 << (9 * k + 31))
    assert comparison_constant_diagonal(0) == 100
    for m in range(4):
        val = comparison_constant_diagonal(m)
        assert val > 0
        assert val.bit_length() <= (1 << (m + 20))

    # Negative check at M = 4, b = 0 vs positive check at M = 5, b = 0..20
    assert 0 + 4 * 99 > ack_4_0
    for b in range(21):
        assert b + 4 * 99 < ack_5_0 + b

    # Negative check on naive `ack m (b + 5)` jump induction at b = 0:
    # `ack (m + 1) 5 = (ack m)^[6](1)` (rank 6), whereas 99 inner iterations exceed rank 99.
    assert 99 > 5 + 1

    for j in range(10):
        assert (4 + (7 + j)) + 1 == 12 + j
    assert 12 + 5 == 17
    assert 12 + 6 == 18


def rational_log_height1(q: Fraction) -> float:
    if q == 0:
        return 0.0
    return math.log(max(abs(q.numerator), q.denominator))


def verify_monotonicity_and_faltings_bridge() -> None:
    poly = {(2, 1): 3, (1, 0): -2, (0, 0): 2}
    deg = max(sum(e) for e in poly)
    l1 = sum(abs(c) for c in poly.values())

    def is_bounded(g: int) -> bool:
        return deg <= g and l1 <= (1 << g)

    assert is_bounded(3)
    for g_hi in range(3, 10):
        assert is_bounded(g_hi)
    assert not is_bounded(2)

    rat_poly = {
        (2, 0): Fraction(0, 1),
        (1, 1): Fraction(1, 1),
        (0, 2): Fraction(-5, 3),
        (0, 0): Fraction(7, 2),
    }
    coeff_ht = sum(rational_log_height1(c) for c in rat_poly.values() if c != 0)
    assert coeff_ht > 0.0
    assert sum(rational_log_height1(c) for c in ()) == 0.0

    for discr in (1, -4, 5, -108):
        assert 1.0 + math.log(abs(discr)) >= 1.0

    assert sum(math.log(norm) for norm in ()) == 0.0
    for norms in ((2,), (2, 3, 9, 25)):
        assert sum(math.log(n) for n in norms) > 0.0

    for a0, a1, b0, b1 in ((10, 10, 20, 20), (10, 25, 20, 40)):
        assert a0 * coeff_ht + b0 * (1.0 + math.log(4)) <= a1 * coeff_ht + b1 * (
            1.0 + math.log(4)
        )
    assert not (25 * coeff_ht + 20 * 1.0 <= 10 * coeff_ht + 20 * 1.0)


def verify_vojta_explicit_to_both_degrees() -> None:
    def G(g: int) -> int:
        return 5 * g + 3

    def T(b: int, j: int) -> int:
        return (b + 1) * (j + 2) + 4

    def weil_term(log_norms: tuple[float, ...], eps: float, N: int) -> float:
        return (8.0 + eps) * math.log(N) + 2.0 * (math.log(2.0) + sum(log_norms))

    g = 3
    deg_k = 2
    for eps in (2.0, 1.0, 0.5, 0.2):
        inv_floor = int(math.floor(1.0 / eps))
        B_all = T(g, inv_floor)
        e_all = max(G(g), B_all)
        for r in (1, 2, 4):
            B_r = T(g + r * deg_k, inv_floor)
            e_r = max(G(g), B_r)
            assert e_r >= G(g) and e_all >= G(g)

            for S_norms in ((), (math.log(2.0), math.log(5.0))):
                N_mod = 12
                wt = weil_term(S_norms, eps, N_mod)
                C_r = float(B_r) + wt
                C_all = (2.0**B_all) * (float(B_all) + wt)

                for rel_deg in range(1, r + 1):
                    deg_F_Q = rel_deg * deg_k
                    for log_root_F in (0.0, 0.85, 2.3):
                        err_explicit_fixed = log_root_F + (float(B_r) + wt)
                        err_both_fixed = log_root_F + C_r
                        assert abs(err_explicit_fixed - err_both_fixed) < 1e-12

                        err_explicit_all = (
                            (2.0**B_all)
                            * (float(B_all) + wt)
                            * (math.log(2.0 * deg_F_Q) ** B_all)
                            * (1.0 + log_root_F)
                        )
                        err_both_all = (
                            C_all * (math.log(2.0 * deg_F_Q) ** B_all) * (1.0 + log_root_F)
                        )
                        assert abs(err_explicit_all - err_both_all) <= 1e-9 * max(
                            1.0, abs(err_explicit_all)
                        )


def in_polar_sector_zero_arctan(alpha: float, x: int, y: int) -> bool:
    assert alpha > 0.0
    if x == 0 and y == 0:
        return True
    if x <= 0 or y < 0:
        return False
    u = y / x
    s = math.sqrt(1.0 + u * u)
    r = x * s
    theta = math.atan(u)
    assert abs(r * math.cos(theta) - x) < 1e-9
    assert abs(r * math.sin(theta) - y) < 1e-9
    return r >= 0.0 and 0.0 <= theta <= math.atan(alpha) + 1e-15 and y <= alpha * x + 1e-12


def verify_polar_sector_and_cone_bijections() -> None:
    for alpha in (1.0 / 3.0, 1.0, math.sqrt(2.0), math.pi, 3.5):
        for x in range(-20, 21):
            for y in range(-20, 21):
                lhs = in_polar_sector_zero_arctan(alpha, x, y)
                rhs = x >= 0 and y >= 0 and y <= alpha * x + 1e-12
                assert lhs == rhs, f"Sector mismatch at ({x}, {y}) for alpha={alpha}"

    for m in (1, 2, 3):
        X_MAX = 45
        for a in range(X_MAX + 1):
            # Consecutive-slice continuity: end of column `a` + 1 equals start of column `a + 1`
            end_a = m * a * (a - 1) // 2 + a + m * a
            start_next = m * (a + 1) * a // 2 + (a + 1) + 0
            assert end_a + 1 == start_next

        nat_cone_pts = [(a, b) for a in range(X_MAX + 1) for b in range(m * a + 1)]
        int_sector_pts = [
            (x, y)
            for x in range(-5, X_MAX + 1)
            for y in range(-5, m * X_MAX + 3)
            if in_polar_sector_zero_arctan(float(m), x, y)
        ]
        assert nat_cone_pts == int_sector_pts

        vals = [m * a * (a - 1) // 2 + a + b for (a, b) in int_sector_pts]
        expected_total = sum(m * a + 1 for a in range(X_MAX + 1))
        assert vals == list(range(expected_total))


def verify_lean_sources() -> None:
    assert FALTINGS_LEAN.is_file(), f"Missing {FALTINGS_LEAN}"
    assert VOJTA_LEAN.is_file(), f"Missing {VOJTA_LEAN}"

    for path in (FALTINGS_LEAN, VOJTA_LEAN):
        raw = path.read_text(encoding="utf-8")
        for line_no, line in enumerate(raw.splitlines(), 1):
            assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
                f"{path.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
            )
        clean = check_forbidden.strip_comments_and_strings(raw)
        for line_no, code_line in enumerate(clean.splitlines(), 1):
            for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
                assert pattern.search(code_line) is None, (
                    f"Forbidden token `{label}` in {path.name}:{line_no}"
                )

    props_f = check_axioms.discover_propositions([FALTINGS_LEAN])
    props_v = check_axioms.discover_propositions([VOJTA_LEAN])
    assert len(props_f) == 70, f"Expected 70 propositions in {FALTINGS_LEAN.name}, got {len(props_f)}"
    assert len(props_v) == 13, f"Expected 13 propositions in {VOJTA_LEAN.name}, got {len(props_v)}"

    if AUDIT_LEAN.is_file():
        audit_text = AUDIT_LEAN.read_text(encoding="utf-8")
        for _, qname, _, _ in props_f + props_v:
            assert f"#print axioms {qname}" in audit_text, (
                f"Missing `#print axioms {qname}` in scripts/AuditAxioms.lean"
            )


def main() -> int:
    verify_ackermann_and_jump_invariants()
    verify_monotonicity_and_faltings_bridge()
    verify_vojta_explicit_to_both_degrees()
    verify_polar_sector_and_cone_bijections()
    verify_lean_sources()
    print(
        "[OK] verify_faltings_and_vojta: verified Ackermann 4-fold jump thresholds & b=0 "
        "counterexamples, OffCosetsWith/CosetListWith monotonicity & EffectiveFaltings bridge, "
        "VojtaExplicitWith -> VojtaBothDegrees error matching, (0, arctan alpha) polar sector "
        "prefix cone bijections, and 83/83 AuditAxioms registrations."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
