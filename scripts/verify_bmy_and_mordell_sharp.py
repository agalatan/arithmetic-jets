#!/usr/bin/env python3
"""Executable mathematical & source-fidelity verification for Track 14 (Issue #186):
- `ArithmeticJets/BogomolovMiyaokaYauAndLangSilverman.lean`
- `ArithmeticJets/EffectiveMordellSharpDeductions.lean`

Exercises using only the Python standard library (`fractions`, `itertools`, `math`):
1. `BogomolovMiyaokaYau`:
   - `𝓞 E`-closure of local generator section ranges on a nodal curve chart over `E = ℚ(√2)`
     (`𝓞 E = ℤ[√2]`), plus a negative check showing `ℤ[√2]`-multiplication escapes a chart ring
     lacking pulled-back base integers;
   - Two-sided Parshin–Zhang piecewise envelope `0 <= rho(g, s) <= min(2g - 2, 3s)` (including
     transition continuity at `s = (g - 1)/3` and negative `s < 0` failure), local `tau <= min(2g - 2, 3*nu)`
     across thickness spectra (including `m = 0` total-division `1 / 0 = 0` and empty-model `nu = inf`),
     and zero-loss 5-to-3 `BoundsWith` / `ComputableBounds` sum inequalities for `g >= 2, eps >= 0`
     (plus a `g = 1` negative check showing `2 <= g` is necessary for Conjunct 4 -> Conjunct 2).
2. `LangSilvermanConjecture`:
   - Endomorphism-orbit closure monotonicity `S <= S' -> module(S) <= module(S')` and
     `Generates(S) -> Generates(S')` on an explicit rank-2 lattice model with quadratic canonical
     height, discharging Conjunct 1 of `OverGround` from Conjunct 2 via `{P} <= {Q | canon(Q) <= canon(P)}`,
     and two-sided Néron–Tate regulator determinant checks (`reg > 0` independent vs `reg == 0` dependent).
3. `EffectiveMordellSharp`:
   - Exact rational Northcott sublevel counts `{x in Q | absoluteLogHeight(x) <= B}`,
     two-sided `SuperellipticCondition(N, m)` divisibility/multiplicity classification
     (`2 <= N` and `exists a, 3 <= a*(N - 1)` with `m == a*N` or `m + 1 == a*N`; note e.g.
     `(3, 4)` has smooth projective genus `3` for squarefree `y^3 = x^4 - 1` and is rejected by
     failing `m in {3a, 3a - 1}`, not by genus) and `|{s in Q : s^N == c}| <= N` root-fiber
     finiteness (vs `N = 0` failure),
     and existence/uniqueness of `IsNormalizedProjRep` unit scaling across `Q^3 \\ {0}` and Fermat
     quartic projective points.
4. Structural source-fidelity check on both Lean modules.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
BMY_LS_LEAN = ROOT / "ArithmeticJets" / "BogomolovMiyaokaYauAndLangSilverman.lean"
EMS_LEAN = ROOT / "ArithmeticJets" / "EffectiveMordellSharpDeductions.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"


def rho_exact(g: int, s: Fraction) -> Fraction:
    if 3 * s <= g - 1:
        return 3 * s
    return Fraction(2 * g - 2) - Fraction((g - 1) ** 2, 1) / (3 * s)


def verify_bmy_envelope_and_bounds() -> None:
    # 1A. Concrete nodal chart R_U = Z[sqrt(2)][x, y] / (x*y - 2) over O_E = Z[sqrt(2)],
    # generic-fiber restriction restrict: x -> x, y -> 2/x in Q(sqrt(2))[x, x^{-1}].
    # Elements of Q(sqrt(2))[x, x^{-1}] are dicts mapping exponent k in Z to (a, b) = a + b*sqrt(2).
    def laurent_trim(
        p: dict[int, tuple[Fraction, Fraction]],
    ) -> dict[int, tuple[Fraction, Fraction]]:
        return {k: v for k, v in p.items() if v != (Fraction(0), Fraction(0))}

    def qsqrt2_mul(
        u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]
    ) -> tuple[Fraction, Fraction]:
        return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def qsqrt2_add(
        u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]
    ) -> tuple[Fraction, Fraction]:
        return (u[0] + v[0], u[1] + v[1])

    def restrict_chart(
        monomials: dict[tuple[int, int], tuple[int, int]],
    ) -> dict[int, tuple[Fraction, Fraction]]:
        """Map sum c_{i,j} x^i y^j (c_{i,j} in Z[sqrt(2)]) to Q(sqrt(2))[x, x^{-1}] via y = 2/x."""
        out: dict[int, tuple[Fraction, Fraction]] = {}
        for (ix, iy), (ca, cb) in monomials.items():
            deg = ix - iy
            scale = Fraction(2) ** iy
            term = (Fraction(ca) * scale, Fraction(cb) * scale)
            out[deg] = qsqrt2_add(out.get(deg, (Fraction(0), Fraction(0))), term)
        return laurent_trim(out)

    sample_chart_section = {(1, 0): (2, -1), (0, 2): (-3, 1), (1, 1): (1, 2)}
    res_base = restrict_chart(sample_chart_section)
    for c_int in ((0, 0), (1, 0), (0, 1), (-2, 3), (4, -5)):
        c_q = (Fraction(c_int[0]), Fraction(c_int[1]))
        pulled_prod = {
            exp: (
                c_int[0] * coeff[0] + 2 * c_int[1] * coeff[1],
                c_int[0] * coeff[1] + c_int[1] * coeff[0],
            )
            for exp, coeff in sample_chart_section.items()
        }
        lhs = laurent_trim({k: qsqrt2_mul(c_q, v) for k, v in res_base.items()})
        rhs = restrict_chart(pulled_prod)
        assert lhs == rhs

    # Negative check: without pulled-back Z[sqrt(2)] constants (restricting only Z[x, y]),
    # every coefficient lies in Q, so sqrt(2) * restrict(1) = sqrt(2) escapes Q[x, x^{-1}]!
    z_only_one = restrict_chart({(0, 0): (1, 0)})
    scaled_by_sqrt2 = laurent_trim(
        {k: qsqrt2_mul((Fraction(0), Fraction(1)), v) for k, v in z_only_one.items()}
    )
    assert scaled_by_sqrt2[0][1] == Fraction(1) != Fraction(0)

    # 1B. Two-sided Parshin-Zhang `rho(g, s)` envelope checks across exact Fractions
    rho_checks = 0
    for g in (1, 2, 3, 4, 5, 10):
        s_grid = [
            Fraction(0),
            Fraction(g - 1, 6),
            Fraction(g - 1, 3),
            Fraction(g, 3),
            Fraction(2 * g - 1, 3),
            Fraction(g + 2),
        ]
        for s in s_grid:
            val = rho_exact(g, s)
            upper = min(Fraction(2 * g - 2), 3 * s)
            assert Fraction(0) <= val <= upper
            if 3 * s <= g - 1:
                assert val == 3 * s
            else:
                # Exact algebraic identity: 3*s - rho(g, s) == (3*s - (g - 1))^2 / (3*s) > 0
                assert 3 * s - val == ((3 * s - (g - 1)) ** 2) / (3 * s) > 0
                if g >= 2:
                    assert val < Fraction(2 * g - 2)
            rho_checks += 1
        # Transition point continuity: at s_0 = (g - 1)/3 (for g >= 2), both formulas equal g - 1
        if g >= 2:
            s0 = Fraction(g - 1, 3)
            right_branch = Fraction(2 * g - 2) - Fraction((g - 1) ** 2, 1) / (3 * s0)
            assert 3 * s0 == right_branch == Fraction(g - 1)

    # Negative check: s < 0 breaks nonnegativity of rho(2, s)
    assert rho_exact(2, Fraction(-1, 3)) == Fraction(-1) < 0

    # Local `tau <= min(2g - 2, 3 * nu)` & zero-loss 5-to-3 `BoundsWith` sum deductions
    # Include m = 0 in a model to exercise Lean's total division 1 / 0 = 0 <= 1, and empty family!
    local_families: list[list[tuple[int, ...]]] = [
        [],  # empty model set -> nu = inf, tau = 2g - 2, min(2g - 2, 3*inf) = 2g - 2
        [()],  # smooth model (0 nodes) -> nu = 0, tau = 0
        [(1,), (2, 2)],  # nu = 1
        [(2, 3), (1, 1, 4)],  # nu = 2
        [(0, 2), (1, 3, 5)],  # includes m = 0 (1/0 := 0 in Lean) -> nu = 2
    ]
    prime_norms = [math.log(p) for p in (2, 3, 5, 7, 11)]

    sum_bound_checks = 0
    for g in (1, 2, 3, 5):
        taus: list[Fraction] = []
        nus: list[int | None] = []  # None denotes +infinity (ENat.top)
        for fam in local_families:
            nu_val = min((len(model) for model in fam), default=None)
            cand = [Fraction(2 * g - 2)]
            for model in fam:
                s_model = sum(
                    (Fraction(0) if m == 0 else Fraction(1, m) for m in model),
                    start=Fraction(0),
                )
                cand.append(rho_exact(g, s_model))
            tau_val = min(cand)
            min_to_nat = (2 * g - 2) if nu_val is None else min(2 * g - 2, 3 * nu_val)
            assert Fraction(0) <= tau_val <= Fraction(min_to_nat) <= Fraction(2 * g - 2)
            taus.append(tau_val)
            nus.append(nu_val)

        if g >= 2:
            for eps in (0.0, 0.1, 0.5, 2.0):
                lhs_c4 = sum(
                    (float(tau_l) + eps) * nl
                    for tau_l, nu_l, nl in zip(taus, nus, prime_norms)
                    if nu_l != 0
                )
                rhs_c2 = (1.0 + eps) * sum(
                    ((2 * g - 2) if nu_l is None else min(2 * g - 2, 3 * nu_l)) * nl
                    for nu_l, nl in zip(nus, prime_norms)
                )
                assert lhs_c4 <= rhs_c2 + 1e-12

                lhs_c5 = sum(
                    (((2 * g + 1) / (g - 1)) * float(tau_l) + eps) * nl
                    for tau_l, nu_l, nl in zip(taus, nus, prime_norms)
                    if nu_l != 0
                )
                rhs_c3 = (4 * g + 2 + eps) * sum(
                    nl for nu_l, nl in zip(nus, prime_norms) if nu_l != 0
                )
                assert lhs_c5 <= rhs_c3 + 1e-12
                sum_bound_checks += 1

    # Negative check at g = 1, nu = 1, eps = 0.5: min(2*1 - 2, 3*1) = 0, so tau + eps = 0.5 > 0!
    g1_tau = Fraction(0)
    g1_min = min(2 * 1 - 2, 3 * 1)
    assert g1_min == 0 and float(g1_tau) + 0.5 > (1.0 + 0.5) * g1_min

    print(
        f"[Track 14 / 1] BMY O_E-section closure, {rho_checks} two-sided rho/tau checks, "
        f"and {sum_bound_checks} zero-loss BoundsWith 5->3 reductions (with g=1 rejection) verified."
    )


def verify_lang_silverman_overground() -> None:
    # Finite quotient proxy for Generates and exact quadratic canonical height on Z^2:
    # canon(x, y) = 2*x^2 + 2*x*y + 3*y^2 (positive definite: 2*(x + y/2)^2 + (5/2)*y^2).
    def canon(pt: tuple[int, int]) -> Fraction:
        x, y = pt
        return Fraction(2 * x * x + 2 * x * y + 3 * y * y)

    def pairing(p: tuple[int, int], q: tuple[int, int]) -> Fraction:
        return (canon((p[0] + q[0], p[1] + q[1])) - canon(p) - canon(q)) / 2

    def reg2(p1: tuple[int, int], p2: tuple[int, int]) -> Fraction:
        b11 = pairing(p1, p1)
        b12 = pairing(p1, p2)
        b21 = pairing(p2, p1)
        b22 = pairing(p2, p2)
        return b11 * b22 - b12 * b21

    # Endomorphism family: upper-triangular integer matrices [[a, b], [0, d]] with a, b, d in [-1, 1].
    # On Z^2, `module_box(S)` collects finite sums of End-images inside a quotient test mod M = 5;
    # `generates_mod5(S)` checks whether exists n in {1..4} (n != 0 mod 5) such that n * (Z/5Z)^2
    # lies inside module_mod5(S) (finite-index saturation proxy for generic density).
    endos = [
        (a, b, d)
        for a in range(-1, 2)
        for b in range(-1, 2)
        for d in range(-1, 2)
    ]

    def module_mod5(seed: set[tuple[int, int]]) -> set[tuple[int, int]]:
        gens = {
            ((a * x + b * y) % 5, (d * y) % 5)
            for (x, y) in seed
            for (a, b, d) in endos
        }
        subgroup = {(0, 0)}
        changed = True
        while changed:
            changed = False
            nxt = set(subgroup)
            for u in subgroup:
                for g in gens:
                    s = ((u[0] + g[0]) % 5, (u[1] + g[1]) % 5)
                    if s not in nxt:
                        nxt.add(s)
                        changed = True
            subgroup = nxt
        return subgroup

    def generates_mod5(seed: set[tuple[int, int]]) -> bool:
        mod_sub = module_mod5(seed)
        return any(
            all(((n * x) % 5, (n * y) % 5) in mod_sub for x in range(5) for y in range(5))
            for n in (1, 2, 3, 4)
        )

    # Monotonicity checks: S <= S' => module(S) <= module(S') and Generates(S) => Generates(S')
    s_zero = {(0, 0)}
    s_xaxis = {(1, 0)}  # upper-triangular End maps (*, 0) -> (*, 0), NOT generating y-coordinate!
    s_single_gen = {(0, 1)}  # [[0, 1], [0, 0]]*(0, 1) = (1, 0) and [[0, 0], [0, 1]]*(0, 1) = (0, 1)!
    s_superset = {(0, 1), (1, 1)}

    assert not generates_mod5(s_zero)
    assert not generates_mod5(s_xaxis)  # negative check: proper abelian subvariety fails Generates!
    assert generates_mod5(s_single_gen)
    assert module_mod5(s_zero) <= module_mod5(s_xaxis) <= module_mod5(s_superset)
    assert module_mod5(s_single_gen) <= module_mod5(s_superset)
    assert generates_mod5(s_superset)

    # Singleton-to-sublevel reduction (OverGround Conjunct 2 -> Conjunct 1):
    p0 = (0, 1)
    t0 = canon(p0)
    box_pts = [(x, y) for x in range(-4, 5) for y in range(-4, 5)]
    sublevel_p0 = {q for q in box_pts if canon(q) <= t0}
    assert {p0} <= sublevel_p0
    assert generates_mod5({p0}) and generates_mod5(sublevel_p0)

    # Regulator checks: positive on Z-independent pairs, zero on Z-dependent pairs
    assert reg2((1, 0), (0, 1)) == Fraction(2) * Fraction(3) - Fraction(1) ** 2 == Fraction(5) > 0
    assert reg2((1, 2), (2, -1)) > 0
    assert reg2((1, 2), (-2, -4)) == Fraction(0)

    print(
        "[Track 14 / 2] Lang-Silverman module/Generates monotonicity, singleton-to-sublevel "
        "OverGround 3->2 reduction, and Neron-Tate regulator positivity/degeneracy verified."
    )


def superelliptic_condition(n_exp: int, m_deg: int) -> bool:
    if n_exp < 2:
        return False
    for a in range(1, m_deg + 3):
        if 3 <= a * (n_exp - 1) and (m_deg == a * n_exp or m_deg + 1 == a * n_exp):
            return True
    return False


def normalize_proj_triple(
    q: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    assert q != (Fraction(0), Fraction(0), Fraction(0))
    for i in range(3):
        if q[i] != 0:
            inv = Fraction(1) / q[i]
            p = (inv * q[0], inv * q[1], inv * q[2])
            assert p[i] == 1 and all(p[k] == 0 for k in range(i))
            return p
    raise AssertionError("unreachable")


def verify_effective_mordell_sharp() -> None:
    # 3A. Exact rational Northcott sublevel counts {x in Q | log max(|num|, den) <= log H_max}
    # By coprime-pair counting, |{q in Q : max(|num|, den) <= H}| == 3 + 4 * sum_{k=2}^H phi(k).
    def euler_phi(n: int) -> int:
        return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)

    expected_counts = {1: 3, 2: 7, 3: 15, 4: 23, 5: 39}
    for h_max, exp_card in expected_counts.items():
        assert exp_card == 3 + 4 * sum(euler_phi(k) for k in range(2, h_max + 1))
        b_real = math.log(h_max)
        sublevel: set[Fraction] = set()
        for num in range(-h_max - 2, h_max + 3):
            for den in range(1, h_max + 3):
                q = Fraction(num, den)
                h_q = math.log(max(abs(q.numerator), q.denominator))
                if h_q <= b_real + 1e-12:
                    sublevel.add(q)
        assert len(sublevel) == exp_card

    # 3B. Two-sided SuperellipticCondition(N, m) (`2 <= N` and `exists a, 3 <= a*(N - 1)` with
    # `m == a*N` or `m + 1 == a*N`; note rejected `(3, 4)` has genus 3 for squarefree `y^3 = x^4 - 1`,
    # failing `m in {3a, 3a - 1}` divisibility rather than genus) & N-th root fiber finiteness
    accepted = [(2, 5), (2, 6), (3, 5), (3, 6), (4, 3), (4, 4), (5, 4), (5, 5)]
    rejected = [(1, 5), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]
    for n_exp, m_deg in accepted:
        assert superelliptic_condition(n_exp, m_deg), (n_exp, m_deg)
    for n_exp, m_deg in rejected:
        assert not superelliptic_condition(n_exp, m_deg), (n_exp, m_deg)

    rat_pool = [Fraction(num, den) for num in range(-9, 10) for den in (1, 2, 3)]
    unique_pool = sorted(set(rat_pool))
    for n_exp in (2, 3, 4, 5):
        for c_val in (Fraction(0), Fraction(1), Fraction(-1), Fraction(16, 81), Fraction(-8, 27)):
            roots = [s for s in unique_pool if s**n_exp == c_val]
            assert len(roots) <= n_exp
    # Negative check at N = 0: s^0 == 1 holds for ALL s in Q (infinitely many, violating finiteness!)
    n0_roots = [s for s in unique_pool if s**0 == Fraction(1)]
    assert len(n0_roots) == len(unique_pool) == 41

    # 3C. Existence & uniqueness of IsNormalizedProjRep unit scaling across {-2..2}^3 \ {(0,0,0)}
    nonzero_box = [
        (Fraction(a), Fraction(b), Fraction(c))
        for (a, b, c) in itertools.product(range(-2, 3), repeat=3)
        if (a, b, c) != (0, 0, 0)
    ]
    assert len(nonzero_box) == 124
    normalized_reps: set[tuple[Fraction, Fraction, Fraction]] = set()
    for q in nonzero_box:
        p = normalize_proj_triple(q)
        normalized_reps.add(p)
        # Verify uniqueness among scalars u = p[i_lead]/q[i_lead] and invariance of homogeneous Fermat quartic
        q_on_fermat4 = q[0] ** 4 + q[1] ** 4 - q[2] ** 4 == 0
        p_on_fermat4 = p[0] ** 4 + p[1] ** 4 - p[2] ** 4 == 0
        assert q_on_fermat4 == p_on_fermat4
        # Every scalar multiple lam * q (lam != 0) normalizes to the EXACT same representative p!
        for lam in (Fraction(-1), Fraction(2), Fraction(-3, 5)):
            q_scaled = (lam * q[0], lam * q[1], lam * q[2])
            assert normalize_proj_triple(q_scaled) == p

    fermat4_proj_pts = {p for p in normalized_reps if p[0] ** 4 + p[1] ** 4 - p[2] ** 4 == 0}
    assert fermat4_proj_pts == {
        (Fraction(1), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(-1)),
        (Fraction(0), Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(-1)),
    }

    print(
        f"[Track 14 / 3] EffectiveMordellSharp Northcott sublevels, two-sided SuperellipticCondition "
        f"& root-fiber bounds, and {len(normalized_reps)} normalized P^2 classes "
        f"({len(fermat4_proj_pts)} Fermat quartic reps) verified."
    )


def verify_source_fidelity() -> None:
    for path in (BMY_LS_LEAN, EMS_LEAN):
        assert path.is_file(), f"Missing {path}"

    bmy_src = BMY_LS_LEAN.read_text(encoding="utf-8")
    ems_src = EMS_LEAN.read_text(encoding="utf-8")

    bmy_required = [
        "namespace BogomolovMiyaokaYau",
        "def SectionIdentities : Prop :=",
        "def DegreeIdentities : Prop :=",
        "def NodeIdentities : Prop :=",
        "def RankEq : Prop :=",
        "def FibreIdentities : Prop :=",
        "def BoundsWith (g d : ℕ) (ε A : ℝ) : Prop :=",
        "def GlobalModel : Prop :=",
        "def ComputableBounds : Prop :=",
        "namespace LangSilvermanConjecture",
        "def LangSilverman : Prop :=",
        "def HeightGap : Prop :=",
        "def OverGround : Prop :=",
        "theorem globalSections_mem_iff_forall_generator",
        "theorem exists_local_generator_of_mem_globalSections",
        "theorem sectionIdentities_iff_four",
        "theorem sectionIdentities_iff_gluing",
        "theorem rho_nonneg_of_nonneg",
        "theorem rho_le_min",
        "theorem tau_nonneg",
        "theorem tau_le_two_mul_genus_sub_two",
        "theorem tau_le_min_toNat",
        "theorem boundsWith_iff_three",
        "theorem computableBounds_iff_three",
        "lemma module_mono",
        "lemma generates_mono",
        "theorem overGround_iff_two",
        "theorem langSilvermanConjecture_statement_iff",
    ]
    for tok in bmy_required:
        assert tok in bmy_src, f"Missing {tok!r} in {BMY_LS_LEAN.name}"

    ems_required = [
        "namespace EffectiveMordellSharp",
        "def Superelliptic : Prop :=",
        "def SmoothPlane : Prop :=",
        "def Mordell : Prop :=",
        "def Siegel : Prop :=",
        "def Special : Prop :=",
        "def AllDegrees : Prop :=",
        "def Statement : Prop :=",
        "theorem finite_of_absoluteLogHeight_le",
        "theorem finite_plane_points_of_allDegrees_mordell",
        "theorem finite_siegel_integral_points_of_allDegrees_siegel",
        "theorem finite_superelliptic_points_of_superelliptic",
        "def IsNormalizedProjRep",
        "theorem existsUnique_smul_normalizedProjRep",
        "theorem finite_smoothPlane_proj_points_of_smoothPlane",
        "theorem effectiveMordellSharp_imp_qualitative_finiteness",
    ]
    for tok in ems_required:
        assert tok in ems_src, f"Missing {tok!r} in {EMS_LEAN.name}"

    for path, src in ((BMY_LS_LEAN, bmy_src), (EMS_LEAN, ems_src)):
        for bad in (r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b", r"\bdecide\b"):
            assert re.search(bad, src) is None, f"Forbidden token {bad} found in {path.name}"

    assert AUDIT_LEAN.is_file(), f"Missing required {AUDIT_LEAN}"
    audit_lines = [
        re.sub(r"--.*$", "", ln).strip()
        for ln in AUDIT_LEAN.read_text(encoding="utf-8").splitlines()
    ]
    expected_audited = [
        *(
            f"ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.{name}"
            for name in (
                "restrict_pullbackSection",
                "ringOfIntegers_smul_field_smul",
                "span_range_restrict_smul_power_eq",
                "globalSections_mem_iff_forall_generator",
                "exists_local_generator_of_mem_globalSections",
                "sectionIdentities_iff_four",
                "sectionIdentities_iff_gluing",
                "rho_nonneg_of_nonneg",
                "rho_le_min",
                "one_div_natCast_le_one",
                "log_natCast_nonneg",
                "tau_nonneg",
                "tau_le_two_mul_genus_sub_two",
                "exists_model_card_node_le_nu_toNat",
                "tau_le_min_toNat",
                "finsum_cond_nu_ne_zero_eq_sum",
                "finsum_tau_add_eps_le_one_add_eps_mul",
                "finsum_scaled_tau_le_four_mul_genus_add_two",
                "boundsWith_iff_three",
                "computableBounds_iff_three",
                "module_mono",
                "generates_mono",
                "over_of_sublevel_generates",
                "overGround_iff_two",
                "langSilvermanConjecture_statement_iff",
            )
        ),
        *(
            f"ArithmeticJets.EffectiveMordellSharpDeductions.{name}"
            for name in (
                "finite_of_absoluteLogHeight_le",
                "exists_uniform_coeff_height_bound",
                "finite_plane_points_of_allDegrees_mordell",
                "finite_siegel_integral_points_of_allDegrees_siegel",
                "finite_nth_roots_fiber",
                "finite_superelliptic_points_of_superelliptic",
                "isNormalizedProjRep_ne_zero",
                "existsUnique_smul_normalizedProjRep",
                "finite_smoothPlane_proj_points_of_smoothPlane",
                "effectiveMordellSharp_imp_qualitative_finiteness",
            )
        ),
    ]
    assert len(expected_audited) == 35
    for qname in expected_audited:
        target = f"#print axioms {qname}"
        count = sum(1 for ln in audit_lines if ln == target)
        assert count == 1, f"Expected exact line {target!r} once in AuditAxioms.lean, found {count}"

    print(
        f"[Track 14 / 4] Source-fidelity & 35/35 exact AuditAxioms check passed for "
        f"{BMY_LS_LEAN.name} and {EMS_LEAN.name}."
    )


def main() -> int:
    verify_bmy_envelope_and_bounds()
    verify_lang_silverman_overground()
    verify_effective_mordell_sharp()
    verify_source_fidelity()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
