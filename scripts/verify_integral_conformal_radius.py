#!/usr/bin/env python3
"""Standalone pure-Python verification suite for Issue #254 (`IntegralConformalRadius`).

Agent-ID: gemini-cc8d

Exercises and verifies all mathematical claims formalized in
`ArithmeticJets/IntegralConformalRadius.lean`:

1. Source-fidelity & exact 1-to-1 `scripts/AuditAxioms.lean` whole-identifier check across all
   43 propositions in `ArithmeticJets/IntegralConformalRadius.lean` (zero forbidden tokens, all
   lines <= 100 chars).
2. Pillar 1 (Joukowski slit univalence, algebraic Faber center bound, & `r > 1` / `r = 1`
   Grönwall integer rigidity):
   - Verifies `joukowskiMap(m, L)` injectivity, slit avoidance `[m - 2L, m + 2L]`, and Grönwall
     area tightness `(L^2)^2 * r^2 == r^(-2)` at `r = 1 / L = 4 / (v - u)`.
   - Exhaustively checks integer coefficient tuples `(b1, b2, b3, b4) in [-3, 3]^4` at `r > 1`
     (`b_j == 0` for all `j >= 1`) and `r == 1` (`b_1 in {-1, 0, 1}`, `b_j == 0` for `j >= 2`).
   - Verifies explicit real root hitting `t^(-1) + b0 - t == x` inside `0 < |t| < 1` for every
     `x != b0` (`b1 = -1`), and verifies the degree-`<= 1` Faber center bound `|x - b0| <= 2 / r`
     against explicit quadratic preimages when `|x - b0| > 2 / r`.
3. Pillar 2 (Continued-fraction convergent univalence & next-partial-quotient dichotomy):
   - Across continued-fraction expansions of `sqrt(2)`, `phi`, `sqrt(3)`, `sqrt(7)`, `pi`, and `e`
     (plus reduced fractions near `alpha * c` for `2 <= c <= 18`), verifies:
     - `rho(E) <= 1 <=> y not in (-2, 1)`,
     - `s == q_k - q_{k-1}` & `y == -(alpha_{k+1} + 1)` (`det = +1`) vs `s == q_{k-1}` &
       `y == alpha_{k+1}` (`det = -1`),
     - converse characterization `y not in [-2, 1] <=> (a, c)` is a convergent with `alpha_{k+1} > 1`,
     - sharp dichotomy `floor(alpha_{k+1}) in {1, 2} <=> rho(E) == 1` and
       `floor(alpha_{k+1}) >= 3 <=> rho(E) < 1`.
4. Pillar 3 (`O(1 / N)` stabilization sandwich & Roth / `abc` capacity identifications):
   - Verifies `4 / D - 24 / (N * D^2) <= N * rho_1(N * E) <= 4 / D` across
     `N in {1, 2, 5, 10, 25, 50, 100, 250}`.
   - Verifies `4 / diam(E_Roth) == 4 * c^2 * |alpha - a / c|`.
   - Verifies `abc` linear-form convexity, Wronskian diameter `|W| / (a * b)`, and exact
     minimal-Wronskian capacity `4 * rad(a * b * c) / c` on 6 primitive `abc` triples.
"""

from __future__ import annotations

import cmath
from decimal import Decimal, getcontext
import itertools
import math
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "IntegralConformalRadius.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"

FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "axiom ",
    "unsafe ",
    "implemented_by",
    "@[extern",
    "native_decide",
    "decide",
)


def strip_lean_comments_and_strings(source: str) -> str:
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
            continue
        if ch == '"':
            i += 1
            while i < n and source[i] != '"':
                if source[i] == "\\" and i + 1 < n:
                    i += 2
                else:
                    i += 1
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def verify_source_fidelity_and_audit() -> None:
    assert LEAN_FILE.exists(), f"missing {LEAN_FILE}"
    assert AUDIT_FILE.exists(), f"missing {AUDIT_FILE}"
    raw = LEAN_FILE.read_text(encoding="utf-8")
    for line_no, line in enumerate(raw.splitlines(), start=1):
        assert len(line) <= 100, f"{LEAN_FILE}:{line_no} exceeds 100 chars ({len(line)})"

    stripped = strip_lean_comments_and_strings(raw)
    for tok in FORBIDDEN_TOKENS:
        if tok in ("sorry", "admit", "decide", "native_decide"):
            assert re.search(rf"\b{re.escape(tok)}\b", stripped) is None, (
                f"forbidden token {tok!r} found in {LEAN_FILE}"
            )
        else:
            assert tok not in stripped, f"forbidden token {tok!r} found in {LEAN_FILE}"

    props = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", stripped, flags=re.M)
    assert len(props) == 43, f"expected 43 propositions in {LEAN_FILE}, found {len(props)}"

    audit_raw = strip_lean_comments_and_strings(AUDIT_FILE.read_text(encoding="utf-8"))
    for name in props:
        fq = f"ArithmeticJets.IntegralConformalRadius.{name}"
        pat = re.compile(rf"^\s*#print\s+axioms\s+{re.escape(fq)}(?:\s|$)", flags=re.M)
        matches = pat.findall(audit_raw)
        assert len(matches) == 1, (
            f"expected exact count == 1 in AuditAxioms.lean for {fq}, found {len(matches)}"
        )


def joukowski(m: float, L: float, t: complex) -> complex:
    return (1.0 / t) + m + (L * L) * t


def verify_pillar1_joukowski_and_gronwall_rigidity() -> None:
    # 1. Joukowski univalence, slit avoidance, and Gronwall tightness
    for u, v in [(-3.0, 5.0), (0.5, 2.5), (-1.2, 0.4)]:
        m = 0.5 * (u + v)
        L = 0.25 * (v - u)
        r = 1.0 / L
        assert abs(r - 4.0 / (v - u)) < 1e-12
        assert abs(((L ** 2) ** 2) * (r ** 2) - (r ** -2)) < 1e-12
        pts: list[complex] = []
        for rad_frac in (0.15, 0.45, 0.75, 0.96):
            for k in range(16):
                theta = 2.0 * math.pi * k / 16.0
                pts.append(cmath.rect(rad_frac * r, theta))
        vals = [joukowski(m, L, t) for t in pts]
        for i in range(len(vals)):
            for j in range(i + 1, len(vals)):
                assert abs(vals[i] - vals[j]) > 1e-7
            # Slit avoidance: no value lands in [u, v]
            if abs(vals[i].imag) < 1e-9:
                assert not (u - 1e-9 <= vals[i].real <= v + 1e-9)

    # 2. Exhaustive r > 1 and r == 1 integer Gronwall rigidity on [-3, 3]^4
    for r in (1.02, 1.3, 2.0):
        surviving = [
            tup
            for tup in itertools.product(range(-3, 4), repeat=4)
            if sum((j + 1) * (tup[j] ** 2) * (r ** (2 * (j + 1))) for j in range(4))
            <= (r ** -2) + 1e-12
        ]
        assert surviving == [(0, 0, 0, 0)], f"unexpected r={r} survivors: {surviving}"

    surviving_r1 = sorted(
        tup
        for tup in itertools.product(range(-3, 4), repeat=4)
        if sum((j + 1) * (tup[j] ** 2) for j in range(4)) <= 1
    )
    assert surviving_r1 == [(-1, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0)]

    # 3. b1 = -1 at r = 1 hits every real x != b0 inside puncturedDisk 1
    for b0 in (-2, 0, 3):
        for delta in (-12.5, -3.0, -0.4, -0.01, 0.01, 0.4, 3.0, 12.5):
            x = b0 + delta
            rad = math.sqrt(delta * delta + 4.0)
            s = rad if delta >= 0.0 else -rad
            t = 2.0 / (delta + s)
            assert 0.0 < abs(t) < 1.0
            val = (1.0 / t) + b0 - t
            assert abs(val - x) < 1e-11

    # 4. Degree-<=1 Faber center bound: whenever |x - b0| > 2 / r and b1^2 * r^2 <= r^(-2),
    # explicit real preimage t = 2 / (d + sgn(d)*sqrt(d^2 - 4*b1)) lies in (0, r) or (-r, 0).
    for b0 in (-1, 2):
        for b1 in (-4, -1, 0, 1, 4):
            r = 0.4 if b1 != 0 else 1.5
            assert (b1 ** 2) * (r ** 2) <= (r ** -2) + 1e-12
            for sign in (-1.0, 1.0):
                for excess in (0.02, 0.5, 4.0):
                    d = sign * (2.0 / r + excess)
                    x = b0 + d
                    disc = d * d - 4.0 * b1
                    assert disc > 0.0
                    s = math.sqrt(disc) if d >= 0.0 else -math.sqrt(disc)
                    t = 2.0 / (d + s)
                    assert 0.0 < abs(t) < r
                    assert abs((1.0 / t) + b0 + b1 * t - x) < 1e-10


def exact_slit_conformal_radius_two_point(u: float, v: float) -> float:
    """Exact supremum of r > 0 for degree-<=1 integer slit maps omitting {u, v}.

    For every fixed b1 in Z, the maximum admissible radius r <= 1/sqrt(|b1|) (or r > 0 for b1 = 0)
    omitting {u, v} is decreasing in max(|u - b0|, |v - b0|), which is minimized at the nearest
    integers to the midpoint (u + v) / 2; and any b1 with 1/sqrt(|b1|) <= best cannot improve best.
    """
    lo, hi = min(u, v), max(u, v)
    mid = 0.5 * (lo + hi)
    b0_candidates = range(math.floor(mid) - 1, math.ceil(mid) + 2)
    best = 0.0
    # 1. b1 = 0 (polar shift t^-1 + b0): omits {u, v} at radius r iff max(|u-b0|, |v-b0|) <= 1/r
    for b0 in b0_candidates:
        m = max(abs(lo - b0), abs(hi - b0))
        if m > 0.0:
            best = max(best, 1.0 / m)
    # 2. b1 >= 1: real roots for |x - b0| > 2*sqrt(b1) have smaller modulus 2/(|d| + sqrt(d^2 - 4*b1))
    max_b1 = max(4, int(math.ceil(((hi - lo) / 4.0 + 2.0) ** 2)) + 2)
    for b1 in range(1, max_b1 + 1):
        L = math.sqrt(b1)
        for b0 in b0_candidates:
            r_cap = 1.0 / L
            d = max(abs(lo - b0), abs(hi - b0))
            if d > 2.0 * L:
                r_cap = min(r_cap, 2.0 / (d + math.sqrt(d * d - 4.0 * b1)))
            best = max(best, r_cap)
    # 3. b1 <= -1: 1/sqrt(|b1|) <= best once |b1| >= ceil(1 / best^2)
    max_neg_b1 = max(4, int(math.ceil(1.0 / (best * best))) + 1) if best > 0.0 else 4
    for abs_b1 in range(1, max_neg_b1 + 1):
        L = math.sqrt(abs_b1)
        if 1.0 / L <= best:
            break
        for b0 in b0_candidates:
            d = max(abs(lo - b0), abs(hi - b0))
            r_cap = min(1.0 / L, 2.0 / (d + math.sqrt(d * d + 4.0 * abs_b1))) if d > 0.0 else 1.0 / L
            best = max(best, r_cap)
    return best


def continued_fraction_convergents(alpha: Decimal, steps: int = 8):
    """Yields (p_prev, q_prev, p_cur, q_cur, a_next, float(alpha_next))."""
    p_prev, q_prev = 1, 0
    a0 = int(alpha // 1)
    p_cur, q_cur = a0, 1
    rem = alpha - Decimal(a0)
    out = []
    for _ in range(steps):
        if abs(rem) < Decimal("1e-40"):
            break
        alpha_next = Decimal(1) / rem
        a_next = int(alpha_next // 1)
        if q_cur >= 2:
            out.append((p_prev, q_prev, p_cur, q_cur, a_next, alpha_next))
        p_prev, p_cur = p_cur, a_next * p_cur + p_prev
        q_prev, q_cur = q_cur, a_next * q_cur + q_prev
        rem = alpha_next - Decimal(a_next)
    return out


def mod_inv_pos(a: int, c: int) -> int:
    s = pow(a % c, -1, c)
    assert 0 < s < c and (a * s - 1) % c == 0
    return s


def verify_pillar2_continued_fraction_univalence() -> None:
    getcontext().prec = 60
    irrationals = [
        ("sqrt(2)", Decimal(2).sqrt()),
        ("phi", (Decimal(1) + Decimal(5).sqrt()) / Decimal(2)),
        ("sqrt(3)", Decimal(3).sqrt()),
        ("sqrt(7)", Decimal(7).sqrt()),
        ("pi", Decimal("3.14159265358979323846264338327950288419716939937510582097494")),
        ("e", Decimal(1).exp()),
    ]
    convergent_hits = 0
    eq_one_hits = 0
    lt_one_hits = 0

    for _label, alpha in irrationals:
        convs = continued_fraction_convergents(alpha, steps=8)
        conv_pairs = {(p_cur, q_cur) for (_, _, p_cur, q_cur, _, _) in convs}
        for p_prev, q_prev, p_cur, q_cur, a_next, alpha_next in convs:
            det = p_prev * q_cur - p_cur * q_prev
            assert det in (1, -1)
            s = mod_inv_pos(p_cur, q_cur)
            if det == 1:
                assert s == q_cur - q_prev
            else:
                assert s == q_prev
            x0 = -s / q_cur
            y_dec = (
                Decimal(1)
                / (Decimal(q_cur * q_cur) * (Decimal(p_cur) / Decimal(q_cur) - alpha))
                - Decimal(s) / Decimal(q_cur)
            )
            if det == 1:
                assert abs(y_dec - (-(alpha_next + Decimal(1)))) < Decimal("1e-35")
                assert y_dec < Decimal(-2)
            else:
                assert abs(y_dec - alpha_next) < Decimal("1e-35")
                assert y_dec > Decimal(1)
            y = float(y_dec)

            rho = exact_slit_conformal_radius_two_point(x0, y)
            assert rho <= 1.0 + 1e-12
            if a_next in (1, 2):
                assert abs(rho - 1.0) < 1e-10
                eq_one_hits += 1
            else:
                assert a_next >= 3
                assert rho < 1.0 - 1e-6
                lt_one_hits += 1
            convergent_hits += 1

        # Test reduced non-convergent fractions with 2 <= c <= 18
        for c in range(2, 19):
            a_near = int((alpha * Decimal(c)).to_integral_value())
            for a in range(a_near - 2, a_near + 3):
                if math.gcd(a, c) != 1:
                    continue
                s = mod_inv_pos(a, c)
                x0 = -s / c
                y_dec = (
                    Decimal(1) / (Decimal(c * c) * (Decimal(a) / Decimal(c) - alpha))
                    - Decimal(s) / Decimal(c)
                )
                y = float(y_dec)
                rho = exact_slit_conformal_radius_two_point(x0, y)
                is_conv = (a, c) in conv_pairs
                in_open = Decimal(-2) < y_dec < Decimal(1)
                assert (rho <= 1.0 + 1e-10) == (not in_open)
                assert is_conv == (not (Decimal(-2) <= y_dec <= Decimal(1)))

    assert convergent_hits >= 25 and eq_one_hits >= 15 and lt_one_hits >= 6
    print(
        f"[Track 17D / 1] Joukowski univalence, r>=1 Gronwall rigidity, and {convergent_hits} "
        f"CF convergents (rho=1: {eq_one_hits}, rho<1: {lt_one_hits}) verified."
    )


def radical(n: int) -> int:
    r = 1
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            r *= d
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        r *= m
    return r


def verify_pillar3_stabilization_and_diophantine_bridges() -> None:
    # 1. Stabilization sandwich 4/D - 24/(N*D^2) <= N * rho_1(N * E) <= 4/D
    # Note: for any finite E subset [u, v] containing u and v, every map omitting N*E omits {N*u, N*v}
    # while every Joukowski slit [b0 - 2*sqrt(b1), b0 + 2*sqrt(b1)] containing {N*u, N*v} contains
    # the entire interval [N*u, N*v] supset N*E.
    for pts in [(-1.3, 0.2, 2.7), (-0.4, 1.1)]:
        u, v = min(pts), max(pts)
        D = v - u
        for N in (1, 2, 5, 10, 25, 50, 100, 250):
            rho_N = exact_slit_conformal_radius_two_point(N * u, N * v)
            scaled = N * rho_N
            low = 4.0 / D - 24.0 / (N * D * D)
            high = 4.0 / D
            assert low - 1e-10 <= scaled <= high + 1e-10

    # 2. Roth pair capacity identity 4 / diam(E_Roth) == 4 * c^2 * |alpha - a / c|
    for a, c, alpha in [(22, 7, math.pi), (99, 70, math.sqrt(2.0)), (89, 55, 0.5 * (1 + 5**0.5))]:
        s = mod_inv_pos(a, c)
        x0 = -s / c
        y = 1.0 / ((c ** 2) * ((a / c) - alpha)) - s / c
        diam = abs(y - x0)
        assert abs(4.0 / diam - 4.0 * (c ** 2) * abs(alpha - a / c)) < 1e-10

    # 3. abc linear-form convexity, Wronskian diameter, and global-jet minimal Wronskian capacity
    abc_triples = [
        (1, 8, 9),
        (5, 27, 32),
        (1, 80, 81),
        (3, 125, 128),
        (1, 2400, 2401),
        (2, (3 ** 10) * 109, 23 ** 5),
    ]
    for a, b, c in abc_triples:
        assert a + b == c and math.gcd(a, b) == 1
        rad_a, rad_b, rad_c = radical(a), radical(b), radical(c)
        core_a, core_b, core_c = a // rad_a, b // rad_b, c // rad_c
        rad_abc = radical(a * b * c)
        assert rad_abc == rad_a * rad_b * rad_c
        core_abc = (a * b * c) // rad_abc
        assert core_abc == core_a * core_b * core_c

        # Construct divRadical-admissible jet values D_a = core_a * u_a, D_c = core_c * u_c
        # with c * D_a - a * D_c = core_abc and core_b | (D_c - D_a):
        # Dividing c * core_a * u_a - a * core_c * u_c = core_a * core_b * core_c by core_a * core_c:
        # rad_c * u_a - rad_a * u_c = core_b!
        # Since gcd(rad_c, rad_a) = 1, solve by modular inverse / Bezout:
        g = math.gcd(rad_c, rad_a)
        assert g == 1
        if rad_a == 1:
            u_a = 0
            u_c = -core_b
        else:
            u_a = (core_b * pow(rad_c, -1, rad_a)) % rad_a
            u_c = (rad_c * u_a - core_b) // rad_a
        D_a = core_a * u_a
        D_c = core_c * u_c
        assert c * D_a - a * D_c == core_abc
        assert (D_c - D_a) % core_b == 0

        va = float(D_a)
        vb = float(D_c - D_a)
        pa = -va / a
        pb = -vb / b
        pc = -(va + vb) / c
        # Convex combination check
        assert abs(pc - ((a / c) * pa + (b / c) * pb)) < 1e-12
        assert min(pa, pb) - 1e-12 <= pc <= max(pa, pb) + 1e-12
        diam = max(pa, pb, pc) - min(pa, pb, pc)
        W = a * vb - b * va
        assert abs(abs(W) - core_abc) < 1e-9
        assert abs(diam - abs(W) / (a * b)) < 1e-12
        cap = 4.0 / diam
        expected_cap = 4.0 * rad_abc / c
        assert abs(cap - expected_cap) / expected_cap < 1e-12

    print(
        "[Track 17D / 2] O(1/N) conformal stabilization sandwich, Roth 4*c^2*|alpha-a/c| "
        "identity, and global-jet abc 4*rad(abc)/c capacity verified."
    )


def main() -> int:
    verify_source_fidelity_and_audit()
    verify_pillar1_joukowski_and_gronwall_rigidity()
    verify_pillar2_continued_fraction_univalence()
    verify_pillar3_stabilization_and_diophantine_bridges()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
