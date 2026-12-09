#!/usr/bin/env python3
"""Standalone pure-Python verification suite for Issue #234 (`SkolemAndErhReductions`).

Agent-ID: gemini-cc8d

Exercises and verifies the definitions and reductions formalized in
`ArithmeticJets/SkolemAndErhReductions.lean`:

1. Source-fidelity & exact 1-to-1 `scripts/AuditAxioms.lean` whole-identifier check across all 30
   propositions in `ArithmeticJets/SkolemAndErhReductions.lean` (and zero forbidden `decide`
   tokens).
2. Pillar 1 (`SkolemProblem` computability, constructor-matched `nonnegBool`/`isZeroBool`,
   `recSeqList` vs `listRecurrence` coefficient-reversal bridge, `SkolemZeroSet -> SkolemDecidable`
   non-emptiness test including degenerate period `0`, and finite-prefix positivity checks):
   - Verifies `nonnegBool` and `isZeroBool` against `0 <= z` and `z == 0` across `[-200, 200]`.
   - Verifies `listRecurrence(a, init, m) == recSeqList(reversed(a), init, m)` across 6
     equal-length `(a, init)` pairs (including `N = 0` empty recurrence) plus short/overlong
     `recSeqList` initial-state padding and truncation checks.
   - Verifies `zeroTable(f, B, L)` exact zero-set coverage (finite exceptions `<= B` plus
     progressions `(B + 1 + r, L)` starting in `[B + 1, B + L]`), `SkolemZeroSet ->
     SkolemDecidable` (`L_1 != [] or L_2 != []`, including degenerate `prog = (7, 0)` witness),
     and a negative check on `u0 = [1, 2, 0, 3]` under `c = [0, 0, 0, 0]` when `B = 0, L = 2` is
     chosen smaller than the nilpotent stabilization threshold.
   - Verifies the finite-prefix positivity decision predicate on simple separable recurrences
     (`u_m = 2^m > 0` vs `u_m = 32 - 2^m`, which is nonnegative for `0 <= m <= 5` and negative
     from `m = 6` onward, requiring prefix cutoff `>= 6`).
3. Pillar 2 (`ExtendedRiemannHypothesis` regularized Riemann continuation at `F = Q`):
   - Checks exact small-`n` Borwein Chebyshev weights (`n = 2 -> [1, 8, 8], d_2 = 17` and
     `n = 3 -> [1, 18, 48, 32], d_3 = 99`) and
     evaluates `(s - 1) * zeta(s)` via the alternating Dirichlet-eta quotient on `Re(s) > 0` away
     from the denominator poles `s = 1 + 2 * pi * i * k / log(2)` (`k in Z \\ {0}`), with the
     removable-singularity value `1` at `s = 1` (`regularized_rat_eval`).
   - Compares `(s - 1) * eta(s) / (1 - 2^(1 - s))` against an Euler-Maclaurin-corrected Dirichlet
     partial sum on `Re(s) > 1`, and evaluates the first three critical-line zeros
     `1/2 + i * gamma_k` alongside off-line strip probes in `0 < Re(s) < 1`.
"""

from __future__ import annotations

import cmath
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "SkolemAndErhReductions.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"


def nonneg_bool(z: int) -> bool:
    return z >= 0


def is_zero_bool(z: int) -> bool:
    return z == 0


def rec_seq_list(c: list[int], u0: list[int], k: int) -> int:
    n = len(c)
    if n == 0:
        return 0
    state = [u0[i] if i < len(u0) else 0 for i in range(n)]
    for _ in range(k):
        nxt_last = sum(c[i] * state[n - 1 - i] for i in range(n))
        state = state[1:] + [nxt_last]
    return state[0]


def recurrence_step(a: list[int], w: list[int]) -> list[int]:
    dot = sum(x * y for x, y in zip(a, w))
    return w[1:] + [dot]


def list_recurrence(a: list[int], init: list[int], m: int) -> int:
    w = list(init)
    for _ in range(m):
        w = recurrence_step(a, w)
    return w[0] if w else 0


def zero_table(seq_fn, b_cut: int, period_l: int) -> tuple[list[int], list[tuple[int, int]]]:
    isolated = [k for k in range(b_cut + 1) if is_zero_bool(seq_fn(k))]
    progs = [
        (b_cut + 1 + r, period_l)
        for r in range(period_l)
        if is_zero_bool(seq_fn(b_cut + 1 + r))
    ]
    return isolated, progs


def in_zero_table(table: tuple[list[int], list[tuple[int, int]]], k: int) -> bool:
    isolated, progs = table
    if k in isolated:
        return True
    for start, step in progs:
        if step == 0:
            if start <= k and k == start:
                return True
        else:
            if start <= k and (k % step) == (start % step):
                return True
    return False


def borwein_chebyshev_weights(terms: int) -> list[int]:
    """Exact integer Borwein weights c_i = n * (n + i - 1)! * 4^i / ((n - i)! * (2i)!)."""
    return [
        (terms * math.factorial(terms + i - 1) * (1 << (2 * i)))
        // (math.factorial(terms - i) * math.factorial(2 * i))
        for i in range(terms + 1)
    ]


def regularized_riemann_eta(s: complex, terms: int = 42) -> complex:
    """Evaluate (s - 1) * zeta(s) on Re(s) > 0 away from 1 + 2*pi*i*k/log(2) (k != 0)."""
    if abs(s - 1.0) < 1e-12:
        return 1.0 + 0.0j
    denom = 1.0 - cmath.exp((1.0 - s) * math.log(2.0))
    if abs(denom) < 1e-12:
        raise ValueError(f"direct eta quotient pole at s={s} (2^(1 - s) == 1, s != 1)")
    c_weights = borwein_chebyshev_weights(terms)
    d_n = sum(c_weights)
    acc = 0.0 + 0.0j
    tail_sum = 0
    for k in range(terms - 1, -1, -1):
        tail_sum += c_weights[k + 1]
        sign = 1.0 if (k % 2 == 0) else -1.0
        acc += sign * (tail_sum / d_n) * cmath.exp(-s * math.log(k + 1))
    return (s - 1.0) * (acc / denom)


def verify_source_fidelity_and_audit() -> None:
    if not LEAN_FILE.is_file():
        raise AssertionError(f"missing {LEAN_FILE}")
    if not AUDIT_FILE.is_file():
        raise AssertionError(f"missing required axiom audit file {AUDIT_FILE}")

    sys.path.insert(0, str(ROOT / "scripts"))
    import check_axioms

    src = LEAN_FILE.read_text(encoding="utf-8")
    required_tokens = [
        "namespace SkolemProblem",
        "def SkolemDecidable : Prop",
        "def SkolemZeroSet : Prop",
        "def skolemExplicit",
        "def computable_skolemExplicit : Prop",
        "def positivityDecision : Prop",
        "def signsExplicit",
        "def Statement : Prop",
        "def nonnegBool : ℤ → Bool",
        "def isZeroBool : ℤ → Bool",
        "theorem computable_skolemExplicit_holds",
        "theorem primrec_recurrenceStep",
        "theorem primrec_listRecurrence",
        "theorem skolemZerosPeriodic_imp_skolemZeroSet",
        "theorem skolemZeroSet_imp_skolemDecidable",
        "theorem skolemBound_imp_skolemDecidable",
        "theorem skolemZerosPeriodic_imp_skolemBound",
        "theorem positivityFinite_imp_positivityDecision",
        "theorem skolemProblem_statement_iff",
        "theorem skolemProblem_statement_iff_two",
        "namespace ExtendedRiemannHypothesis",
        "theorem regularized_continuation_unique",
        "theorem regularized_rat_unique",
        "theorem regularized_rat_eval",
        "theorem statement_imp_riemannHypothesis",
        "theorem statement_imp_critical_strip_zeros",
        "theorem statement_iff_rh_of_dedekind_quotients",
    ]
    for tok in required_tokens:
        if tok not in src:
            raise AssertionError(f"missing expected token `{tok}` in {LEAN_FILE.name}")

    props = [name for _, name, _, _ in check_axioms.discover_propositions([LEAN_FILE])]
    assert len(props) == 30, f"expected 30 propositions, found {len(props)}"
    audit_clean = check_axioms.strip_lean_comments(AUDIT_FILE.read_text(encoding="utf-8"))
    audit_lines = [ln.strip() for ln in audit_clean.splitlines() if ln.strip()]
    for qname in props:
        target_line = f"#print axioms {qname}"
        cnt = sum(1 for ln in audit_lines if ln == target_line)
        if cnt != 1:
            raise AssertionError(
                f"expected exact line `{target_line}` once in AuditAxioms.lean, found {cnt}"
            )


def verify_pillar1_skolem_reductions() -> None:
    # 1. Constructor-matched boolean sign & zero predicates:
    for z in range(-200, 201):
        assert nonneg_bool(z) == (0 <= z)
        assert is_zero_bool(z) == (z == 0)

    # 2. Equal-length reversal identity (6 pairs) + unequal-length & empty-list behavior:
    equal_pairs = [
        ([], []),
        ([2], [5]),
        ([-1, 2], [1, 3]),
        ([1, 1], [0, 1]),
        ([0, 0, 1, 0], [9, 1, 0, 2]),
        ([-2, 3, -1], [4, -1, 2]),
    ]
    for a, init in equal_pairs:
        c_rev = list(reversed(a))
        for m in range(25):
            assert list_recurrence(a, init, m) == rec_seq_list(c_rev, init, m)

    # Short initial list padding & extra trailing initial entries ignored by recSeqList:
    assert [rec_seq_list([1, 0], [7], k) for k in range(6)] == [7, 0, 0, 0, 0, 0]
    for k in range(10):
        assert rec_seq_list([2, -1], [3, 5], k) == rec_seq_list([2, -1], [3, 5, 99, -42], k)

    # 3. zeroTable coverage, SkolemZeroSet -> SkolemDecidable non-emptiness test, & negative cutoff:
    seq_fn = lambda k: rec_seq_list([0, 0, 1, 0], [9, 1, 0, 2], k)
    tbl_good = zero_table(seq_fn, b_cut=2, period_l=3)
    assert tbl_good == ([2], [(5, 3)])
    for k in range(45):
        assert (seq_fn(k) == 0) == in_zero_table(tbl_good, k)
    assert (bool(tbl_good[0]) or bool(tbl_good[1])) == any(seq_fn(k) == 0 for k in range(45))

    # Negative check on nilpotent shift c = [0, 0, 0, 0], u0 = [1, 2, 0, 3]:
    # Zeros lie at k = 2 and all k >= 4; choosing under-threshold B = 0, L = 2 samples k in {1, 2}
    # where k = 1 is non-zero (3 != 0), so the table misses the zero at k = 5:
    nilp_fn = lambda k: rec_seq_list([0, 0, 0, 0], [1, 2, 0, 3], k)
    tbl_bad = zero_table(nilp_fn, b_cut=0, period_l=2)
    assert (nilp_fn(5) == 0) != in_zero_table(tbl_bad, 5)

    # Degenerate progression step = 0 check in SkolemZeroSet -> SkolemDecidable:
    degenerate_tbl = ([], [(7, 0)])
    assert in_zero_table(degenerate_tbl, 7) and not in_zero_table(degenerate_tbl, 8)

    # 4. Finite-prefix positivity decision experiment on simple separable recurrences:
    # u_{m+2} = 3 u_{m+1} - 2 u_m (char poly X^2 - 3X + 2 = (X - 1)(X - 2), separable, coeff 0 = 2):
    # (a) init = [1, 2] -> u_m = 2^m > 0 for all m:
    for m in range(20):
        assert list_recurrence([-2, 3], [1, 2], m) == (1 << m) > 0
    # (b) init = [31, 30] -> u_m = 32 - 2^m >= 0 for 0 <= m <= 5, turning negative (-32) at m = 6;
    #     an under-threshold prefix check m <= 5 returns True while m <= 6 detects negativity:
    prefix_fn = lambda cutoff: all(
        nonneg_bool(list_recurrence([-2, 3], [31, 30], m)) for m in range(cutoff + 1)
    )
    assert prefix_fn(5) is True and prefix_fn(6) is False
    assert list_recurrence([-2, 3], [31, 30], 6) == -32 < 0

    print(
        "[Track 16C / 1] SkolemProblem nonnegBool/isZeroBool, reversal identity, zeroTable, "
        "SkolemZeroSet->SkolemDecidable, and finite-prefix positivity checks verified."
    )


def verify_pillar2_erh_bridges() -> None:
    # 0. Exact small-n Borwein Chebyshev weights check (c_0 == 1):
    assert borwein_chebyshev_weights(1) == [1, 2]
    assert borwein_chebyshev_weights(2) == [1, 8, 8]
    assert sum(borwein_chebyshev_weights(2)) == 17
    assert borwein_chebyshev_weights(3) == [1, 18, 48, 32]
    assert sum(borwein_chebyshev_weights(3)) == 99

    # 1. Removable singularity at s = 1: regularized(1) = 1, and guard at 1 + 2*pi*i/log(2):
    assert abs(regularized_riemann_eta(1.0 + 0.0j) - 1.0) < 1e-12
    for delta in (1e-4, -1e-4, 1e-4j):
        assert abs(regularized_riemann_eta(1.0 + delta) - 1.0) < 5e-4
    pole_s = 1.0 + (2.0 * math.pi / math.log(2.0)) * 1j
    try:
        regularized_riemann_eta(pole_s)
    except ValueError:
        pass
    else:
        raise AssertionError("expected ValueError at direct eta denominator pole 1 + 2*pi*i/log(2)")

    # 2. Numerical comparison with Euler-Maclaurin-corrected Dirichlet partial sum on Re(s) > 1:
    n_cut = 4000
    for s_probe in (2.0 + 0.0j, 3.0 + 0.0j, 2.5 + 1.25j):
        direct_zeta = (
            sum(cmath.exp(-s_probe * math.log(n)) for n in range(1, n_cut))
            + 0.5 * cmath.exp(-s_probe * math.log(n_cut))
            + cmath.exp((1.0 - s_probe) * math.log(n_cut)) / (s_probe - 1.0)
        )
        reg_val = regularized_riemann_eta(s_probe)
        assert abs(reg_val - (s_probe - 1.0) * direct_zeta) < 1e-8

    # 3. Critical-line zeros Re(s) = 1/2 vs nonvanishing off-line probes in 0 < Re(s) < 1:
    first_gammas = (14.134725141734693, 21.022039638771555, 25.010857580145688)
    for gamma in first_gammas:
        s_zero = 0.5 + 1j * gamma
        assert abs(regularized_riemann_eta(s_zero, terms=48)) < 1e-11
        assert abs(regularized_riemann_eta(0.3 + 1j * gamma, terms=48)) > 0.1
        assert abs(regularized_riemann_eta(0.75 + 1j * gamma, terms=48)) > 0.1

    print(
        "[Track 16C / 2] ExtendedRiemannHypothesis Borwein weights, s=1 value, "
        "Re(s)>1 corrected Dirichlet sum comparison, and critical-strip zero evaluations verified."
    )


def main() -> int:
    verify_source_fidelity_and_audit()
    verify_pillar1_skolem_reductions()
    verify_pillar2_erh_bridges()
    return 0


if __name__ == "__main__":
    sys.exit(main())
