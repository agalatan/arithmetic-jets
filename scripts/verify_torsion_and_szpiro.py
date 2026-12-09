#!/usr/bin/env python3
"""Executable mathematical & source-hygiene verification for Track 16A (Issue #215):
`ArithmeticJets/TorsionAndSzpiroReductions.lean`.

Exercises using only the Python standard library (`cmath`, `math`, `pathlib`, `sys`):
1. `TorsionConjecture.CMFieldProperties`, Galois action laws, & `TorsionPoints.bound`:
   - Root-of-unity uniform inverse conjugation `e(zeta^(-1)) == conj(e(zeta))` verified across all
     `n`-th roots of unity (`1 <= n <= 24`) under every Galois automorphism `zeta -> zeta^k`
     (`gcd(k, n) == 1`), plus a negative check confirming non-unit algebraic numbers (`2`, `1 + i`)
     do not satisfy `z^(-1) == conj(z)`.
   - Totally real (`Q(sqrt(2))`) identity conjugation `y = x` and CM-field (`Q(sqrt(2), i)`)
     uniform involution `y = tau(x)` verified simultaneously across all complex embeddings, plus a
     negative check on the non-CM mixed cubic field `Q(cbrt(2))` (`1` real + `2` complex embeddings:
     any `y in Q(cbrt(2))` satisfying `e_real(y) = conj(e_real(cbrt(2)))` must be `y = cbrt(2)` by
     injectivity of `e_real`, which fails `e_complex(y) == conj(e_complex(cbrt(2)))`).
   - Contravariant composition `action(s1 . s2, P) == action(s2, action(s1, P))` and base-change
     invariance on finite non-abelian Galois action models (`S_3`), plus monotonicity of the
     positive-base surrogate `(A(g) * d) ^ A(g)` (including `d = 0` and negative checks).
2. `SzpiroConjecture` Kodaira-Ogg-Tate bounds, `ConstantComputable`, & `SzpiroConjectureSharp`
   constant domination:
   - Kodaira component counts across all 8 symbol families (`I_n`, `II`, `III`, `IV`, `I*_n`,
     `IV*`, `III*`, `II*`), verifying `componentCount >= 1`, single-component classification
     (`I_0`, `I_1`, `II`), Ogg relation `f + m = v_p(Delta) + 1 => f <= v_p(Delta)`, good `I_0`
     (`f = 0`) and multiplicative `I_n` (`f <= 1`) bounds, and local/global tame conductor
     inequality `0 <= logTameCond <= 2 * logMinDisc`.
   - Exact small tower evaluations, monotonicity (with negative checks), and every link of
     `sharpOverField_inner_le_tower3` and `sharpOverFieldConst_le_szpiroConst` across
     `0 <= d <= 8, 0 <= m <= 10`:
       `(d + 3)!^160 * (36*m + 42)^2 <= 2^(160*x^2 + 2*(x + 2)) <= 2^(x^4) <= 2^(2^(4*x)) <= tower(3, x)`
     where `x = d + 36*m + 40` and `2 + (100*d + 98) = 100*(d + 1)`.
3. Source-hygiene (`<= 100` cols, `0` forbidden tokens via `check_forbidden`), explicit cross-module
   imports (`CMConjugation`, `ExplicitBounds`, `SzpiroAndSerreReductions`), and required exact `== 1`
   whole-identifier `scripts/AuditAxioms.lean` registration across all 56 propositions.
"""

from __future__ import annotations

import cmath
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_axioms  # noqa: E402
import check_forbidden  # noqa: E402

TS_LEAN = ROOT / "ArithmeticJets" / "TorsionAndSzpiroReductions.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def verify_cm_field_properties_and_bound() -> None:
    # 1. Roots of unity: for all n in 1..24 and all 0 <= j < n, every Galois conjugate
    #    e_k(zeta_n^j) = exp(2*pi*i*j*k / n) (gcd(k, n) == 1) satisfies (e_k(z))^(-1) == conj(e_k(z)).
    for n in range(1, 25):
        units = [k for k in range(1, n + 1) if math.gcd(k, n) == 1]
        for j in range(n):
            for k in units:
                ez = cmath.exp(2j * math.pi * j * k / n)
                ez_inv = 1.0 / ez
                assert abs(ez_inv - ez.conjugate()) < 1e-12

    # Negative check: non-unit-modulus algebraic numbers fail `z^(-1) == conj(z)`
    for z_bad in (2.0 + 0.0j, 1.0 + 1.0j):
        assert abs((1.0 / z_bad) - z_bad.conjugate()) > 0.2

    # 2. Totally real field Q(sqrt(2)): both real embeddings satisfy e(x) == conj(e(x)) for y = x.
    s2 = math.sqrt(2.0)
    for a in (-2, -1, 0, 1, 3):
        for b in (-2, -1, 1, 2):
            for sign in (1.0, -1.0):
                ex = complex(a + sign * b * s2, 0.0)
                assert abs(ex - ex.conjugate()) < 1e-15

    # 3. Biquadratic CM field F = Q(sqrt(2), i): uniform involution tau satisfies
    #    e(tau(x)) == conj(e(x)) across all 4 complex embeddings simultaneously.
    for coeffs in ((1, 2, 3, -1), (0, -1, 2, 5), (-3, 0, -4, 2)):
        c0, c1, c2, c3 = coeffs
        tau_c0, tau_c1, tau_c2, tau_c3 = c0, c1, -c2, -c3
        for s_real in (1.0, -1.0):
            for s_imag in (1.0, -1.0):
                ex = complex(c0 + s_real * c1 * s2, s_imag * (c2 + s_real * c3 * s2))
                ey = complex(tau_c0 + s_real * tau_c1 * s2, s_imag * (tau_c2 + s_real * tau_c3 * s2))
                assert abs(ey - ex.conjugate()) < 1e-12

    # 4. Negative check on non-CM cubic field K = Q(cbrt(2)):
    #    Every Q-algebra endomorphism tau of Q(cbrt(2)) subset R maps cbrt(2) to a real cube root
    #    of 2, so tau = id is the unique endomorphism; under complex embedding e_1(cbrt(2)) =
    #    cbrt(2) * omega, e_1(tau(cbrt(2))) != conj(e_1(cbrt(2))), refuting both totally-real and CM.
    cbrt2 = 2.0 ** (1.0 / 3.0)
    omega = cmath.exp(2j * math.pi / 3.0)
    real_cube_roots_of_2 = [r for r in (cbrt2, cbrt2 * omega, cbrt2 * (omega**2)) if abs(r.imag) < 1e-12]
    assert len(real_cube_roots_of_2) == 1
    e1_theta = cbrt2 * omega
    e1_tau_theta = e1_theta  # unique endomorphism tau(cbrt(2)) = cbrt(2)
    assert abs(e1_tau_theta - e1_theta.conjugate()) > 1.0

    # 5. Galois coordinate action model on S_3 permuting {1, 2, 3} over K-fixed base {0}:
    #    A GeometricPoint Spec(Algebraic) -> A corresponds on affine ring generators to an
    #    Algebraic-valued tuple p, on which arithmeticAction(s, p) = Spec.map(s) >> p acts by
    #    post-composing with s: coord_i(action(s, p)) = s(coord_i(p)). Since
    #    AlgEquiv.trans(s1, s2)(x) = s2(s1(x)), action(s1.trans(s2), p) == action(s2, action(s1, p)).
    s_id = (0, 1, 2, 3)
    s1 = (0, 2, 3, 1)  # 3-cycle on {1, 2, 3}, fixing 0 in K
    s2 = (0, 2, 1, 3)  # transposition 1<->2, fixing 0 in K
    s1_trans_s2 = tuple(s2[s1[x]] for x in range(4))

    def galois_action(s: tuple[int, ...], p: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(s[c] for c in p)

    p_gen = (1, 2, 3)
    assert galois_action(s_id, p_gen) == p_gen
    assert galois_action(s1_trans_s2, p_gen) == galois_action(s2, galois_action(s1, p_gen))
    # Negative check: non-commuting s1, s2 witness s2(s1(p)) != s1(s2(p))
    assert galois_action(s1_trans_s2, p_gen) != galois_action(s1, galois_action(s2, p_gen))
    # K-rational point (coordinates in K = {0}) is fixed by every K-automorphism s:
    p_base = (0, 0, 0)
    for s in (s_id, s1, s2, s1_trans_s2):
        assert galois_action(s, p_base) == p_base

    # 6. Monotonicity of surrogate `(A(g) * d) ^ A(g)` with `A(g) > 0`, including `d_1 = 0`:
    def toy_bound(g: int, d: int) -> int:
        A = g + 5
        return (A * d) ** A

    assert toy_bound(0, 0) == 0
    for g1 in range(4):
        for g2 in range(g1, 4):
            for d1 in range(4):
                for d2 in range(d1, 4):
                    assert toy_bound(g1, d1) <= toy_bound(g2, d2)
    assert not (toy_bound(2, 1) <= toy_bound(1, 1))
    assert not (toy_bound(1, 1) <= toy_bound(1, 0))


def verify_kodaira_ogg_and_tame_conductor() -> None:
    def component_count(kind: str, n: int = 0) -> int:
        if kind == "I":
            return max(n, 1)
        if kind == "II":
            return 1
        if kind == "III":
            return 2
        if kind == "IV":
            return 3
        if kind == "I*":
            return n + 5
        if kind == "IV*":
            return 7
        if kind == "III*":
            return 8
        if kind == "II*":
            return 9
        raise ValueError(kind)

    all_symbols = (
        [("I", n) for n in range(12)]
        + [("II", 0), ("III", 0), ("IV", 0)]
        + [("I*", n) for n in range(8)]
        + [("IV*", 0), ("III*", 0), ("II*", 0)]
    )
    single_comp = []
    for kind, n in all_symbols:
        m = component_count(kind, n)
        assert m >= 1
        if m == 1:
            single_comp.append((kind, n))
        # Ogg relation f + m = v_disc + 1 with m >= 1 forces f <= v_disc (whereas m = 0 fails)
        for v_disc in range(0, m + 6):
            for f in range(0, v_disc + 3):
                if f + m == v_disc + 1:
                    assert f <= v_disc
    # Negative witness: without m >= 1 (if m = 0), f + 0 = v_disc + 1 violates f <= v_disc:
    assert not ((3 + 1 - 0) <= 3)

    assert single_comp == [("I", 0), ("I", 1), ("II", 0)]
    # Good I_0 (v_disc = 0 => f = 0) and multiplicative I_n (n >= 1, v_disc = n => f = 1 <= 1)
    assert (0 + 1 - component_count("I", 0)) == 0
    for n in range(1, 12):
        assert (n + 1 - component_count("I", n)) == 1

    # Local/global condExp <= 2 * minDiscOrd and 0 <= logTameCond <= 2 * logMinDisc
    sample_places = [
        # (norm_q, min_disc_ord, c4_unit_on_minimal)
        (2, 0, True),
        (3, 1, True),
        (5, 1, False),
        (7, 4, True),
        (11, 6, False),
    ]
    for deg_f in (1, 2, 4):
        num_disc = 0.0
        num_cond = 0.0
        for q, ord_d, c4_unit in sample_places:
            cond_e = 0 if ord_d == 0 else (1 if c4_unit else 2)
            assert cond_e <= 2
            assert (cond_e == 0) == (ord_d == 0)
            assert cond_e <= 2 * ord_d
            num_disc += ord_d * math.log(q)
            num_cond += cond_e * math.log(q)
        log_min_disc = num_disc / deg_f
        log_tame_cond = num_cond / deg_f
        assert 0.0 <= log_tame_cond <= 2.0 * log_min_disc + 1e-15


def tower_exact(h: int, x: int) -> int:
    val = x
    for _ in range(h):
        assert val <= 30, "Use symbolic comparison for large tower heights"
        val = 1 << val
    return val


def verify_szpiro_tower_and_sharp_domination() -> None:
    assert tower_exact(0, 7) == 7
    assert tower_exact(1, 3) == 8
    assert tower_exact(2, 3) == 256
    assert tower_exact(2, 2) == 16 <= tower_exact(3, 2) == 65536
    assert not (tower_exact(2, 3) <= tower_exact(1, 3))
    assert not (tower_exact(2, 3) <= tower_exact(2, 2))

    for d in range(9):
        for m in range(11):
            idx = 36 * m + 40
            x = d + idx
            assert x >= 40
            assert d + 3 <= x

            fac_d3 = math.factorial(d + 3)
            assert fac_d3 <= (d + 3) ** (d + 3) <= (x**x)
            assert fac_d3.bit_length() - 1 <= x * x

            exp_budget = 160 * x * x + 2 * (x + 2)
            assert exp_budget <= x**4
            lhs_inner_log2 = 160 * math.log2(fac_d3) + 2 * math.log2(36 * m + 42)
            assert lhs_inner_log2 < exp_budget <= x**4

            assert (x**4) <= (1 << (4 * x))
            assert 4 * x < (1 << x)

            rem_levels = 100 * d + 98
            assert 3 <= rem_levels
            assert 2 + rem_levels == 100 * (d + 1)


def verify_lean_sources() -> None:
    assert TS_LEAN.is_file(), f"Missing {TS_LEAN}"
    raw = TS_LEAN.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), 1):
        assert len(line) <= check_forbidden.MAX_LINE_LENGTH, (
            f"{TS_LEAN.name}:{line_no} > {check_forbidden.MAX_LINE_LENGTH} chars"
        )
    clean = check_forbidden.strip_comments_and_strings(raw)
    for line_no, code_line in enumerate(clean.splitlines(), 1):
        for label, pattern in check_forbidden.FORBIDDEN_PATTERNS:
            assert pattern.search(code_line) is None, (
                f"Forbidden token `{label}` in {TS_LEAN.name}:{line_no}"
            )

    for req_import in (
        "public import ArithmeticJets.CMConjugation",
        "public import ArithmeticJets.ExplicitBounds",
        "public import ArithmeticJets.SzpiroAndSerreReductions",
    ):
        assert req_import in clean, f"Missing `{req_import}` in {TS_LEAN.name}"

    props = check_axioms.discover_propositions([TS_LEAN])
    assert len(props) == 56, f"Expected 56 propositions in {TS_LEAN.name}, got {len(props)}"

    required_theorems = (
        "theorem isCM_of_isOfFinOrder",
        "theorem isCM_of_mem_totallyReal_or_cmField",
        "theorem cmFieldProperties_holds",
        "theorem torsionConjecture_statement_iff",
        "theorem TorsionPoints.arithmeticAction_refl",
        "theorem TorsionPoints.arithmeticAction_trans",
        "theorem TorsionPoints.arithmeticAction_baseChangePoint",
        "theorem TorsionPoints.TorsionCM.mono",
        "theorem TorsionPoints.bound_mono",
        "theorem primrec₂_bound",
        "theorem computable₂_bound",
        "theorem primrec₂_tower",
        "theorem computable₂_tower",
        "theorem primrec_integerConstant",
        "theorem computable_integerConstant",
        "theorem primrec₂_sharpConstant",
        "theorem computable₂_sharpConstant",
        "theorem primrec_szpiroIndex",
        "theorem primrec₂_szpiroFieldSharpConst_sharp",
        "theorem constantComputable_holds",
        "theorem szpiroConjecture_statement_iff",
        "theorem ConductorCount.KodairaSymbol.one_le_componentCount",
        "theorem ConductorCount.KodairaSymbol.componentCount_eq_one_iff",
        "theorem ConductorCount.oggValues_le_disc_valuation",
        "theorem ConductorCount.conductorExponent_le_of_tateForm",
        "theorem ConductorCount.conductorExponent_eq_zero_of_good_tateForm",
        "theorem ConductorCount.conductorExponent_le_one_of_multiplicative_tateForm",
        "theorem Corollaries.condExp_le_two",
        "theorem Corollaries.condExp_eq_zero_iff",
        "theorem Corollaries.condExp_le_two_mul_minDiscOrd",
        "theorem Corollaries.logMinDisc_nonneg",
        "theorem Corollaries.logTameCond_nonneg",
        "theorem Corollaries.logTameCond_le_two_mul_logMinDisc",
        "theorem tower_mono",
        "theorem sharpConstant_mono",
        "theorem sharpConstant_le_szpiroFieldSharpConst",
        "theorem SzpiroFieldSharpWith.mono",
        "theorem primrec₂_sharpOverFieldConst",
        "theorem computable₂_sharpOverFieldConst",
        "theorem sharpOverFieldConst_le_szpiroConst",
        "theorem overField_of_sharpFieldConst",
        "theorem overField_of_szpiroConjectureSharp",
        "theorem overField_of_generalisedSzpiroSharp",
    )
    for decl in required_theorems:
        assert decl in clean, f"Missing `{decl}` in {TS_LEAN.name}"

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
    verify_cm_field_properties_and_bound()
    verify_kodaira_ogg_and_tame_conductor()
    verify_szpiro_tower_and_sharp_domination()
    verify_lean_sources()
    print(
        "[OK] verify_torsion_and_szpiro: verified CMFieldProperties (roots of unity n=1..24, "
        "totally real/CM subfields, Q(cbrt 2) non-CM counterexample), contravariant Galois "
        "action & base-change invariance, Kodaira-Ogg-Tate & logTameCond <= 2*logMinDisc bounds, "
        "Szpiro tower domination across d=0..8, m=0..10, and 56/56 AuditAxioms lines."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
