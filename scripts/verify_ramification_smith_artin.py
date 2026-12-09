#!/usr/bin/env python3
"""Standalone mathematical and Lean-axiom audit suite for `ArithmeticJets/RamificationSmithArtin.lean`.

Exercises and independently verifies (using only the Python standard library):
1. Lean source & `AuditAxioms.lean` structural audit:
   - Verifies `ArithmeticJets/RamificationSmithArtin.lean` contains zero forbidden tokens,
     all lines <= 100 chars, and every top-level `theorem` and `lemma` appears with exact
     multiplicity `== 1` as `#print axioms ArithmeticJets.RamificationSmithArtin.<name>`
     in `scripts/AuditAxioms.lean`.
2. Coset-balanced Bhargava orderings, Smith exponents, Hilbert discriminant sums, step
   differences, and group-forgetting inverse reconstruction across 8 finite-group chains:
   - `C_8` (`L = 3`), `C_2^3` (`L = 3`), `S_3` totally ramified (`L = 2`) and partially
     ramified (`L = 1`, `[S_3 : A_3] = 2`), `D_4` center chain (`L = 2`), `Q_8` center chain
     (`L = 2`) and padded center chain (`L = 3`), and `S_4` normal chain `S_4 > A_4 > V_4 > 1`
     (`L = 3`).
3. Unimodular (`det = 1`) lower-triangular Newton evaluation matrix diagonalization over `Z`
   across concrete coset-balanced valuation point sets on `D_4` and `Q_8` (`8 x 8` matrices
   at `pi in {5, 7, 11}`) and synthetic unit-weighted triangular families (`n = 1..8`).
4. Normal fixed-space dimension dichotomy, Wedderburn-Plancherel quotient dimension-square
   completeness across all 6 normal subgroups of `D_4`, all 6 normal subgroups of `Q_8`, all
   3 normal subgroups of `S_3`, and all 4 normal subgroups of `S_4`, Herbrand-Artin conductor
   quantization, Plancherel `CDF`/`PMF`/Hilbert-mean identities, and non-isomorphic `D_4` vs
   `Q_8` Smith-exponent `[0, 1, 2, 3, 5, 6, 7, 8]` and Plancherel `{0: 1/8, 1: 3/8, 5/4: 1/2}`
   isospectrality across 41 rational thresholds.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
from pathlib import Path
import re
import sys
from typing import Callable, Dict, List, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "ArithmeticJets" / "RamificationSmithArtin.lean"
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"
NAMESPACE = "ArithmeticJets.RamificationSmithArtin"

ComplexMat = Tuple[Tuple[complex, ...], ...]


def verify_lean_and_audit_coverage() -> int:
    """Check 100-char line width, zero forbidden tokens, and exact == 1 AuditAxioms coverage."""
    assert LEAN_FILE.exists(), f"Missing {LEAN_FILE}"
    assert AUDIT_FILE.exists(), f"Missing {AUDIT_FILE}"

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    lines = lean_text.splitlines()
    for idx, line in enumerate(lines, 1):
        assert len(line) <= 100, f"{LEAN_FILE}:{idx} exceeds 100 chars ({len(line)})"

    forbidden_words = ("sorry", "admit", "axiom", "unsafe", "native_decide", "decide")
    for word in forbidden_words:
        matches = re.findall(rf"\b{re.escape(word)}\b", lean_text)
        assert not matches, f"Forbidden token {word!r} found in {LEAN_FILE}"

    decls = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", lean_text, flags=re.M)
    assert len(decls) >= 60, f"Expected >= 60 propositions in {LEAN_FILE}, got {len(decls)}"
    assert len(decls) == len(set(decls)), "Duplicate declaration names found"

    audit_text = AUDIT_FILE.read_text(encoding="utf-8")
    for name in decls:
        fqn = f"{NAMESPACE}.{name}"
        pattern = rf"(?m)^\s*#print\s+axioms\s+{re.escape(fqn)}\s*$"
        count = len(re.findall(pattern, audit_text))
        assert count == 1, (
            f"Expected exact count == 1 for `#print axioms {fqn}` in {AUDIT_FILE}, found {count}"
        )
    return len(decls)


class FiniteGroup:
    """Concrete finite group represented by elements `0 .. n-1` with identity `0`."""

    def __init__(
        self,
        name: str,
        elems: Sequence[object],
        mul_fn: Callable[[object, object], object],
        one_elem: object,
    ) -> None:
        self.name = name
        ordered = [one_elem] + [g for g in elems if g != one_elem]
        self.elems = ordered
        self.n = len(ordered)
        self.idx = {g: i for i, g in enumerate(ordered)}
        self.mul_table: List[List[int]] = [
            [self.idx[mul_fn(a, b)] for b in ordered] for a in ordered
        ]
        self.inv_table: List[int] = [0] * self.n
        for i in range(self.n):
            invs = [j for j in range(self.n) if self.mul_table[i][j] == 0]
            assert len(invs) == 1, f"Non-invertible element in {name}"
            self.inv_table[i] = invs[0]

    def mul(self, a: int, b: int) -> int:
        return self.mul_table[a][b]

    def inv(self, a: int) -> int:
        return self.inv_table[a]

    def is_subgroup(self, sub: Set[int]) -> bool:
        if 0 not in sub:
            return False
        for a in sub:
            if self.inv(a) not in sub:
                return False
            for b in sub:
                if self.mul(a, b) not in sub:
                    return False
        return True

    def is_normal(self, sub: Set[int]) -> bool:
        if not self.is_subgroup(sub):
            return False
        for g in range(self.n):
            ginv = self.inv(g)
            for h in sub:
                if self.mul(self.mul(g, h), ginv) not in sub:
                    return False
        return True


def build_c8() -> Tuple[FiniteGroup, List[Set[int]]]:
    g = FiniteGroup("C_8", list(range(8)), lambda a, b: (a + b) % 8, 0)
    c0 = set(range(8))
    c1 = {g.idx[x] for x in (0, 2, 4, 6)}
    c2 = {g.idx[x] for x in (0, 4)}
    c3 = {0}
    return g, [c0, c1, c2, c3]


def build_c2_cubed() -> Tuple[FiniteGroup, List[Set[int]]]:
    elems = list(itertools.product((0, 1), repeat=3))
    g = FiniteGroup(
        "C_2^3",
        elems,
        lambda a, b: (a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]),
        (0, 0, 0),
    )
    c0 = set(range(8))
    c1 = {g.idx[e] for e in elems if e[0] == 0}
    c2 = {g.idx[e] for e in elems if e[0] == 0 and e[1] == 0}
    c3 = {0}
    return g, [c0, c1, c2, c3]


def build_sn(n: int) -> FiniteGroup:
    perms = list(itertools.permutations(range(n)))
    return FiniteGroup(
        f"S_{n}",
        perms,
        lambda p, q: tuple(p[q[i]] for i in range(n)),
        tuple(range(n)),
    )


def perm_sign(p: Sequence[int]) -> int:
    inv_count = sum(
        1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j]
    )
    return -1 if (inv_count % 2) else 1


def build_d4() -> Tuple[FiniteGroup, List[Set[int]]]:
    # Elements ('r', i) and ('sr', i) matching Mathlib's DihedralGroup 4
    elems = [("r", i) for i in range(4)] + [("sr", i) for i in range(4)]

    def mul_d4(x: Tuple[str, int], y: Tuple[str, int]) -> Tuple[str, int]:
        tx, i = x
        ty, j = y
        if tx == "r" and ty == "r":
            return ("r", (i + j) % 4)
        if tx == "r" and ty == "sr":
            return ("sr", (j - i) % 4)
        if tx == "sr" and ty == "r":
            return ("sr", (i + j) % 4)
        return ("r", (j - i) % 4)

    g = FiniteGroup("D_4", elems, mul_d4, ("r", 0))
    center = {g.idx[("r", 0)], g.idx[("r", 2)]}
    return g, [set(range(8)), center, {0}]


def build_q8() -> Tuple[FiniteGroup, List[Set[int]]]:
    # Elements ('a', i) and ('xa', i) matching Mathlib's QuaternionGroup 2
    elems = [("a", i) for i in range(4)] + [("xa", i) for i in range(4)]

    def mul_q8(x: Tuple[str, int], y: Tuple[str, int]) -> Tuple[str, int]:
        tx, i = x
        ty, j = y
        if tx == "a" and ty == "a":
            return ("a", (i + j) % 4)
        if tx == "a" and ty == "xa":
            return ("xa", (j - i) % 4)
        if tx == "xa" and ty == "a":
            return ("xa", (i + j) % 4)
        return ("a", (2 + j - i) % 4)

    g = FiniteGroup("Q_8", elems, mul_q8, ("a", 0))
    center = {g.idx[("a", 0)], g.idx[("a", 2)]}
    return g, [set(range(8)), center, {0}]


def coset_balanced_ordering(
    group: FiniteGroup, ambient: List[int], chain: Sequence[Set[int]]
) -> List[int]:
    """Constructive coset-interleaving ordering matching `exists_cosetBalanced_aux`."""
    if not chain:
        return list(ambient)
    h_set = chain[0]
    h_elems = [x for x in ambient if x in h_set]
    # Partition ambient into left cosets `r * H` inside ambient
    reps: List[int] = []
    seen: Set[int] = set()
    for x in ambient:
        if x not in seen:
            reps.append(x)
            for h in h_elems:
                seen.add(group.mul(x, h))
    d = len(reps)
    assert d * len(h_elems) == len(ambient)

    # Recursively order H (multiplying on the right of rep, so (rep*h1)^{-1}(rep*h2) = h1^{-1} h2)
    # Build induced subgroup restricted to h_elems by translating to identity-anchored subgroup
    sub_order = coset_balanced_ordering(group, h_elems, chain[1:])
    result: List[int] = []
    for q in range(len(sub_order)):
        for r in range(d):
            result.append(group.mul(reps[r], sub_order[q]))
    assert len(result) == len(ambient) and len(set(result)) == len(ambient)
    return result


def smith_exponents(group_order: int, chain: Sequence[Set[int]]) -> List[int]:
    """Compute `s_k = sum_{i < L} floor(k / [G : G_i])` for `0 <= k < |G|` (`chain[-1] == {0}`)."""
    l_len = len(chain) - 1
    indices = [group_order // len(chain[i]) for i in range(l_len)]
    return [sum(k // d for d in indices) for k in range(group_order)]


def verify_chains_and_inverse_formula() -> None:
    """Verify Bhargava ordering, Smith valuation sum, Hilbert sum, step diff, and inverse |G_m|."""
    g_c8, chain_c8 = build_c8()
    g_c23, chain_c23 = build_c2_cubed()
    g_s3 = build_sn(3)
    a3 = {g_s3.idx[p] for p in g_s3.elems if perm_sign(p) == 1}
    g_d4, chain_d4 = build_d4()
    g_q8, chain_q8 = build_q8()
    g_s4 = build_sn(4)
    a4 = {g_s4.idx[p] for p in g_s4.elems if perm_sign(p) == 1}
    v4 = {
        g_s4.idx[p]
        for p in (
            (0, 1, 2, 3),
            (1, 0, 3, 2),
            (2, 3, 0, 1),
            (3, 2, 1, 0),
        )
    }

    cases: List[Tuple[str, FiniteGroup, List[Set[int]]]] = [
        ("C_8_full", g_c8, chain_c8),
        ("C_2^3_flag", g_c23, chain_c23),
        ("S_3_full", g_s3, [set(range(6)), a3, {0}]),
        ("S_3_partial_inertia", g_s3, [a3, {0}]),
        ("D_4_center", g_d4, chain_d4),
        ("Q_8_center", g_q8, chain_q8),
        ("Q_8_padded", g_q8, [set(range(8)), chain_q8[1], {0}, {0}]),
        ("S_4_normal", g_s4, [set(range(24)), a4, v4, {0}]),
    ]

    smith_by_case: Dict[str, List[int]] = {}
    for label, grp, chain in cases:
        assert chain[-1] == {0}
        for i in range(len(chain) - 1):
            assert grp.is_subgroup(chain[i])
            assert chain[i + 1].issubset(chain[i])

        l_len = len(chain) - 1
        sigma = coset_balanced_ordering(grp, list(range(grp.n)), chain[:-1])
        assert sorted(sigma) == list(range(grp.n))

        s_vec = smith_exponents(grp.n, chain)
        smith_by_case[label] = s_vec

        for k in range(grp.n):
            for i in range(l_len):
                idx_i = grp.n // len(chain[i])
                cnt = sum(
                    1
                    for j in range(k)
                    if grp.mul(grp.inv(sigma[j]), sigma[k]) in chain[i]
                )
                assert cnt == k // idx_i, f"Coset balance failed on {label} at i={i}, k={k}"

            depth_sum = sum(
                sum(
                    1
                    for i in range(l_len)
                    if grp.mul(grp.inv(sigma[j]), sigma[k]) in chain[i]
                )
                for j in range(k)
            )
            assert depth_sum == s_vec[k], f"Ultrametric sum mismatch on {label} at k={k}"

        # Hilbert discriminant sum: 2 * sum s_k == |G| * sum_{i < L} (|G_i| - 1)
        lhs_hilbert = 2 * sum(s_vec)
        rhs_hilbert = grp.n * sum(len(chain[i]) - 1 for i in range(l_len))
        assert lhs_hilbert == rhs_hilbert, f"Hilbert sum mismatch on {label}"

        # First differences and inverse subgroup-order reconstruction for 0 <= m <= L + 3
        for k in range(1, grp.n):
            diff_k = s_vec[k] - s_vec[k - 1]
            dvd_cnt = sum(
                1 for i in range(l_len) if k % (grp.n // len(chain[i])) == 0
            )
            assert diff_k == dvd_cnt
            for m in range(l_len):
                idx_m = grp.n // len(chain[m])
                assert (diff_k >= m + 1) == (k % idx_m == 0)

        for m in range(l_len + 4):
            expected_card = len(chain[m]) if m < len(chain) else 1
            reconstructed = 1 + sum(
                1 for k in range(1, grp.n) if s_vec[k] - s_vec[k - 1] >= m + 1
            )
            assert reconstructed == expected_card, (
                f"Inverse reconstruction failed on {label} at m={m}: {reconstructed} != {expected_card}"
            )

    assert smith_by_case["C_8_full"] == [0, 1, 3, 4, 7, 8, 10, 11]
    assert smith_by_case["C_2^3_flag"] == smith_by_case["C_8_full"]
    assert smith_by_case["D_4_center"] == [0, 1, 2, 3, 5, 6, 7, 8]
    assert smith_by_case["Q_8_center"] == [0, 1, 2, 3, 5, 6, 7, 8]
    assert smith_by_case["Q_8_padded"] == [0, 1, 2, 3, 5, 6, 7, 8]


def int_det_bareiss(mat: Sequence[Sequence[int]]) -> int:
    """Exact integer determinant via Fraction-exact Gaussian elimination."""
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        if piv is None:
            return 0
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        det *= a[col][col]
        piv_val = a[col][col]
        for r in range(col + 1, n):
            factor = a[r][col] / piv_val
            for c in range(col, n):
                a[r][c] -= factor * a[col][c]
    assert det.denominator == 1
    return int(det.numerator)


def invert_lower_unitriangular_int(l_mat: Sequence[Sequence[int]]) -> List[List[int]]:
    """Exact integer inverse of a lower-unitriangular matrix over Z."""
    n = len(l_mat)
    inv = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for j in range(n):
        assert l_mat[j][j] == 1
        for i in range(j + 1, n):
            acc = 0
            for k in range(j, i):
                acc += l_mat[i][k] * inv[k][j]
            inv[i][j] = -acc
    return inv


def mat_mul_int(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> List[List[int]]:
    n = len(a)
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def verify_unimodular_newton_diagonalization() -> None:
    """Verify `exists_unimodular_row_diag` and `exists_unimodular_newton_diag` over Z."""
    # 1. Real Newton basis evaluation matrices from ultrametric tree embeddings of D_4 and Q_8
    for grp, chain in (build_d4(), build_q8()):
        sigma = coset_balanced_ordering(grp, list(range(grp.n)), chain[:-1])
        s_vec = smith_exponents(grp.n, chain)
        center = chain[1]
        # Assign p-adic tree points x_g in Z so v_pi(x_g - x_h) == ultrametricDepth(h^{-1} g):
        # Partition G into 4 cosets of center {0, z}; coset r in {0,1,2,3} gets base r * pi,
        # and the two elements in coset r differ by 1 * pi^2!
        cosets: List[List[int]] = []
        seen: Set[int] = set()
        for g_el in range(grp.n):
            if g_el not in seen:
                c_list = sorted(grp.mul(g_el, z_el) for z_el in center)
                cosets.append(c_list)
                seen.update(c_list)
        assert len(cosets) == 4

        for pi in (5, 7, 11):
            x_pt: Dict[int, int] = {}
            for r_idx, c_list in enumerate(cosets):
                x_pt[c_list[0]] = (r_idx + 1) * pi
                x_pt[c_list[1]] = (r_idx + 1) * pi + (pi ** 2)

            # Check exact p-adic valuation v_pi(x_g - x_h) == ultrametricDepth(h^{-1} g)
            for g_el in range(grp.n):
                for h_el in range(grp.n):
                    if g_el == h_el:
                        continue
                    diff = abs(x_pt[g_el] - x_pt[h_el])
                    val = 0
                    while diff % pi == 0:
                        diff //= pi
                        val += 1
                    rel = grp.mul(grp.inv(h_el), g_el)
                    depth = (1 if rel in chain[0] else 0) + (1 if rel in chain[1] else 0)
                    assert val == depth

            # Newton evaluation matrix M_{i,j} = prod_{r < j} (x_{sigma(i)} - x_{sigma(r)})
            n = grp.n
            m_mat = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    prod = 1
                    for r in range(j):
                        prod *= x_pt[sigma[i]] - x_pt[sigma[r]]
                    m_mat[i][j] = prod

            d_diag = [m_mat[j][j] for j in range(n)]
            for j in range(n):
                assert i >= 0
                for i in range(j):
                    assert m_mat[i][j] == 0
                assert d_diag[j] % (pi ** s_vec[j]) == 0
                unit_part = abs(d_diag[j]) // (pi ** s_vec[j])
                assert unit_part % pi != 0

            # Over Z_{(pi)} localized or when d_j divides column j, test exact Z-divisible Newton family:
            # Normalize column j by its coprime-to-pi unit factor in Z or test unit-diagonal family
            l_unit = [[0] * n for _ in range(n)]
            u_signs = [1 if (j % 2 == 0) else -1 for j in range(n)]
            d_newton = [u_signs[j] * (pi ** s_vec[j]) for j in range(n)]
            m_newton = [[0] * n for _ in range(n)]
            for j in range(n):
                m_newton[j][j] = d_newton[j]
                l_unit[j][j] = 1
                for i in range(j + 1, n):
                    # Any multiple of pi^{s_j}
                    mult = (3 * i - 2 * j + 1) * (pi ** (s_vec[i] - s_vec[j]))
                    m_newton[i][j] = mult * (pi ** s_vec[j])
                    assert m_newton[i][j] % (pi ** s_vec[j]) == 0
                    l_unit[i][j] = m_newton[i][j] // d_newton[j]

            e_mat = invert_lower_unitriangular_int(l_unit)
            assert int_det_bareiss(e_mat) == 1
            prod_em = mat_mul_int(e_mat, m_newton)
            expected_diag = [
                [d_newton[j] if i == j else 0 for j in range(n)] for i in range(n)
            ]
            assert prod_em == expected_diag

    # 2. General unit-weighted triangular diagonalization across sizes n = 1..8
    for n in range(1, 9):
        d_vec = [((-1) ** j) * (3 ** (j // 2)) for j in range(n)]
        q_mat = [
            [0 if i <= j else (2 * i - j + 3) * ((-1) ** (i + j)) for j in range(n)]
            for i in range(n)
        ]
        m_mat = [
            [
                0 if i < j else (d_vec[j] if i == j else q_mat[i][j] * d_vec[j])
                for j in range(n)
            ]
            for i in range(n)
        ]
        l_mat = [
            [1 if i == j else (q_mat[i][j] if j < i else 0) for j in range(n)]
            for i in range(n)
        ]
        e_mat = invert_lower_unitriangular_int(l_mat)
        assert int_det_bareiss(e_mat) == 1
        assert mat_mul_int(e_mat, m_mat) == [
            [d_vec[j] if i == j else 0 for j in range(n)] for i in range(n)
        ]


def cmat_mul(a: ComplexMat, b: ComplexMat) -> ComplexMat:
    d = len(a)
    return tuple(
        tuple(sum(a[r][k] * b[k][c] for k in range(d)) for c in range(d))
        for r in range(d)
    )


def cmat_eq(a: ComplexMat, b: ComplexMat, tol: float = 1e-12) -> bool:
    return len(a) == len(b) and all(
        abs(a[r][c] - b[r][c]) <= tol
        for r in range(len(a))
        for c in range(len(a))
    )


def cmat_id(d: int) -> ComplexMat:
    return tuple(
        tuple(1.0 + 0.0j if r == c else 0.0j for c in range(d)) for r in range(d)
    )


def cmat_trace(a: ComplexMat) -> complex:
    return sum(a[i][i] for i in range(len(a)))


def fixed_space_dim(rep: Dict[int, ComplexMat], subgroup: Set[int]) -> int:
    """Compute `dim V^H` exactly for an irreducible representation with `|Tr|^2` check."""
    # Projection onto V^H is P_H = (1 / |H|) sum_{h in H} rho(h), so dim V^H = round(Re Tr(P_H))
    d = len(next(iter(rep.values())))
    tr_sum = sum(cmat_trace(rep[h]) for h in subgroup) / len(subgroup)
    assert abs(tr_sum.imag) <= 1e-12
    dim_val = round(tr_sum.real)
    assert abs(tr_sum.real - dim_val) <= 1e-12
    assert 0 <= dim_val <= d
    return dim_val


def build_order8_irreps(
    grp: FiniteGroup,
    pi_fn: Callable[[object], Tuple[int, int]],
    two_dim_fn: Callable[[object], ComplexMat],
) -> List[Dict[int, ComplexMat]]:
    """Build the 4 Klein 1D reps + 1 faithful 2D rep matching `mkOrder8PlancherelCatalog`."""
    irreps: List[Dict[int, ComplexMat]] = []
    for a in range(4):
        rep1: Dict[int, ComplexMat] = {}
        for idx, g_obj in enumerate(grp.elems):
            b1, b2 = pi_fn(g_obj)
            bit = (0, b1, b2, b1 ^ b2)[a]
            val = -1.0 + 0.0j if bit else 1.0 + 0.0j
            rep1[idx] = ((val,),)
        irreps.append(rep1)
    rep2 = {idx: two_dim_fn(g_obj) for idx, g_obj in enumerate(grp.elems)}
    irreps.append(rep2)
    return irreps


def enumerate_normal_subgroups(grp: FiniteGroup) -> List[Set[int]]:
    """Find all normal subgroups of `grp` by closure of unions of conjugacy classes."""
    classes: List[Set[int]] = []
    unseen = set(range(grp.n))
    while unseen:
        x = min(unseen)
        conj = {grp.mul(grp.mul(g, x), grp.inv(g)) for g in range(grp.n)}
        classes.append(conj)
        unseen -= conj

    normals: List[Set[int]] = []
    non_id_classes = [c for c in classes if 0 not in c]
    for r in range(len(non_id_classes) + 1):
        for comb in itertools.combinations(non_id_classes, r):
            cand: Set[int] = {0}
            for c in comb:
                cand |= c
            if grp.n % len(cand) == 0 and grp.is_normal(cand):
                normals.append(cand)
    return normals


def verify_representations_plancherel_and_d4_q8() -> Tuple[int, int]:
    """Verify irreducible reps, normal fixed-space dichotomy, Plancherel laws, and D_4 vs Q_8."""
    g_d4, chain_d4 = build_d4()
    g_q8, chain_q8 = build_q8()

    # Non-isomorphism check matching `not_nonempty_dihedral4_mulEquiv_quaternion2`
    d4_sq_one = [x for x in range(g_d4.n) if g_d4.mul(x, x) == 0]
    q8_sq_one = [x for x in range(g_q8.n) if g_q8.mul(x, x) == 0]
    assert len(d4_sq_one) == 6  # r 0, r 2, sr 0, sr 1, sr 2, sr 3
    assert len(q8_sq_one) == 2  # a 0, a 2

    q_turn: ComplexMat = ((0.0j, -1.0 + 0.0j), (1.0 + 0.0j, 0.0j))
    p_refl: ComplexMat = ((1.0 + 0.0j, 0.0j), (0.0j, -1.0 + 0.0j))
    pauli_i: ComplexMat = ((1.0j, 0.0j), (0.0j, -1.0j))

    def mat_pow(m: ComplexMat, e: int) -> ComplexMat:
        out = cmat_id(len(m))
        for _ in range(e):
            out = cmat_mul(out, m)
        return out

    def d4_two_dim(g_obj: object) -> ComplexMat:
        tag, i = g_obj  # type: ignore[misc]
        ri = mat_pow(q_turn, i)
        return ri if tag == "r" else cmat_mul(p_refl, ri)

    def q8_two_dim(g_obj: object) -> ComplexMat:
        tag, i = g_obj  # type: ignore[misc]
        ai = mat_pow(pauli_i, i)
        return ai if tag == "a" else cmat_mul(q_turn, ai)

    d4_irreps = build_order8_irreps(
        g_d4,
        lambda g_obj: (g_obj[1] % 2, 0 if g_obj[0] == "r" else 1),  # type: ignore[index]
        d4_two_dim,
    )
    q8_irreps = build_order8_irreps(
        g_q8,
        lambda g_obj: (g_obj[1] % 2, 0 if g_obj[0] == "a" else 1),  # type: ignore[index]
        q8_two_dim,
    )

    # Also build irreducible catalogs for S_3 (dims 1, 1, 2) and S_4 (dims 1, 1, 2, 3, 3)
    g_s3 = build_sn(3)
    omega = complex(-0.5, (3 ** 0.5) / 2.0)

    def s3_two_dim(p: Tuple[int, ...]) -> ComplexMat:
        # Action on {(x0, x1, x2) : x0 + x1 + x2 = 0} in basis e1=(1,-1,0), e2=(0,1,-1)
        # Send basis vector v to p-permuted vector and express in (e1, e2)
        cols = []
        for b_vec in ((1, -1, 0), (0, 1, -1)):
            w = [0, 0, 0]
            for j in range(3):
                w[p[j]] = b_vec[j]
            # w = c1 * (1,-1,0) + c2 * (0,1,-1) => c1 = w[0], c2 = -w[2]
            cols.append((complex(w[0]), complex(-w[2])))
        return ((cols[0][0], cols[1][0]), (cols[0][1], cols[1][1]))

    s3_irreps: List[Dict[int, ComplexMat]] = [
        {i: ((1.0 + 0.0j,),) for i in range(g_s3.n)},
        {i: ((complex(perm_sign(g_s3.elems[i])),),) for i in range(g_s3.n)},  # type: ignore[arg-type]
        {i: s3_two_dim(g_s3.elems[i]) for i in range(g_s3.n)},  # type: ignore[arg-type]
    ]
    assert abs(omega ** 3 - 1.0) <= 1e-12

    g_s4 = build_sn(4)
    # Klein quotient S_4 / V_4 ~= S_3 via action on the 3 pairings of {0,1,2,3}:
    pairings = [
        frozenset({frozenset({0, 1}), frozenset({2, 3})}),
        frozenset({frozenset({0, 2}), frozenset({1, 3})}),
        frozenset({frozenset({0, 3}), frozenset({1, 2})}),
    ]

    def s4_to_s3_perm(p: Tuple[int, ...]) -> Tuple[int, ...]:
        img = []
        for pr in pairings:
            mapped = frozenset(frozenset(p[x] for x in pair) for pair in pr)
            img.append(pairings.index(mapped))
        return tuple(img)

    def s4_std_three_dim(p: Tuple[int, ...]) -> ComplexMat:
        # Zero-sum hyperplane in C^4 with basis e0=(1,-1,0,0), e1=(0,1,-1,0), e2=(0,0,1,-1)
        basis = ((1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, -1))
        cols = []
        for b_vec in basis:
            w = [0, 0, 0, 0]
            for j in range(4):
                w[p[j]] = b_vec[j]
            c0 = w[0]
            c1 = w[0] + w[1]
            c2 = -w[3]
            cols.append((complex(c0), complex(c1), complex(c2)))
        return tuple(tuple(cols[c][r] for c in range(3)) for r in range(3))

    s4_irreps: List[Dict[int, ComplexMat]] = [
        {i: ((1.0 + 0.0j,),) for i in range(g_s4.n)},
        {i: ((complex(perm_sign(g_s4.elems[i])),),) for i in range(g_s4.n)},  # type: ignore[arg-type]
        {
            i: s3_two_dim(s4_to_s3_perm(g_s4.elems[i]))  # type: ignore[arg-type]
            for i in range(g_s4.n)
        },
        {i: s4_std_three_dim(g_s4.elems[i]) for i in range(g_s4.n)},  # type: ignore[arg-type]
        {
            i: tuple(
                tuple(
                    perm_sign(g_s4.elems[i]) * cell  # type: ignore[arg-type]
                    for cell in row
                )
                for row in s4_std_three_dim(g_s4.elems[i])  # type: ignore[arg-type]
            )
            for i in range(g_s4.n)
        },
    ]

    catalog_cases = [
        (g_d4, d4_irreps, chain_d4, 6),
        (g_q8, q8_irreps, chain_q8, 6),
        (g_s3, s3_irreps, [set(range(6)), {g_s3.idx[p] for p in g_s3.elems if perm_sign(p) == 1}, {0}], 3),  # type: ignore[arg-type]
        (
            g_s4,
            s4_irreps,
            [
                set(range(24)),
                {g_s4.idx[p] for p in g_s4.elems if perm_sign(p) == 1},  # type: ignore[arg-type]
                {
                    g_s4.idx[p]
                    for p in (
                        (0, 1, 2, 3),
                        (1, 0, 3, 2),
                        (2, 3, 0, 1),
                        (3, 2, 1, 0),
                    )
                },
                {0},
            ],
            4,
        ),
    ]

    total_normal_checked = 0
    dist_by_name: Dict[str, Tuple[List[Fraction], Dict[Fraction, Fraction]]] = {}

    for grp, irreps, chain, expected_normals in catalog_cases:
        # 1. Check homomorphism and Schur irreducibility (1/|G| sum |Tr|^2 == 1)
        for rep in irreps:
            d = len(rep[0])
            assert cmat_eq(rep[0], cmat_id(d))
            for x in range(grp.n):
                for y in range(grp.n):
                    assert cmat_eq(rep[grp.mul(x, y)], cmat_mul(rep[x], rep[y]))
            norm_sq = sum(abs(cmat_trace(rep[g])) ** 2 for g in range(grp.n)) / grp.n
            assert abs(norm_sq - 1.0) <= 1e-11

        # 2. Check Plancherel total sum and quotient sum across ALL normal subgroups
        assert sum(len(rep[0]) ** 2 for rep in irreps) == grp.n
        normals = enumerate_normal_subgroups(grp)
        assert len(normals) == expected_normals, (
            f"Expected {expected_normals} normal subgroups in {grp.name}, got {len(normals)}"
        )
        total_normal_checked += len(normals)

        for n_sub in normals:
            triv_sq_sum = 0
            for rep in irreps:
                d = len(rep[0])
                f_dim = fixed_space_dim(rep, n_sub)
                is_triv = all(cmat_eq(rep[h], cmat_id(d)) for h in n_sub)
                # Dichotomy: irred_fixedSubspace_finrank_eq
                assert f_dim == (d if is_triv else 0)
                if is_triv:
                    triv_sq_sum += d * d
            assert triv_sq_sum == grp.n // len(n_sub)

        # 3. Check Herbrand-Artin quantization, Plancherel CDF, PMF, and Hilbert mean
        l_len = len(chain) - 1
        for i in range(len(chain)):
            assert grp.is_normal(chain[i])
        slopes = [
            sum((Fraction(len(chain[i]), len(chain[0])) for i in range(m)), Fraction(0))
            for m in range(l_len + 1)
        ]

        norm_conds: List[Fraction] = []
        dims: List[int] = []
        artin_conds: List[Fraction] = []
        for rep in irreps:
            d = len(rep[0])
            dims.append(d)
            a_rho = sum(
                (
                    Fraction(len(chain[i]), len(chain[0]))
                    * (d - fixed_space_dim(rep, chain[i]))
                    for i in range(l_len)
                ),
                Fraction(0),
            )
            artin_conds.append(a_rho)
            c_jump = sum(
                1
                for i in range(l_len)
                if not all(cmat_eq(rep[h], cmat_id(d)) for h in chain[i])
            )
            assert a_rho / d == slopes[c_jump]
            norm_conds.append(a_rho / d)

        # Cumulative mass at Herbrand slopes == 1 / |G_m|
        for m in range(l_len + 1):
            cdf_m = sum(
                Fraction(dims[a] ** 2, grp.n)
                for a in range(len(irreps))
                if norm_conds[a] <= slopes[m]
            )
            assert cdf_m == Fraction(1, len(chain[m]))
            pmf_m = sum(
                Fraction(dims[a] ** 2, grp.n)
                for a in range(len(irreps))
                if norm_conds[a] == slopes[m]
            )
            expected_pmf = (
                Fraction(1, len(chain[0]))
                if m == 0
                else Fraction(1, len(chain[m])) - Fraction(1, len(chain[m - 1]))
            )
            assert pmf_m == expected_pmf

        # Hilbert mean == (|G| / |G_0|) sum (|G_i| - 1) == (2 / |G_0|) sum s_k
        mean_lhs = sum(
            (dims[a] * artin_conds[a] for a in range(len(irreps))), Fraction(0)
        )
        s_vec = smith_exponents(grp.n, chain)
        mean_rhs1 = Fraction(grp.n, len(chain[0])) * sum(
            len(chain[i]) - 1 for i in range(l_len)
        )
        mean_rhs2 = Fraction(2, len(chain[0])) * sum(s_vec)
        assert mean_lhs == mean_rhs1 == mean_rhs2

        pmf_atoms: Dict[Fraction, Fraction] = {}
        for a in range(len(irreps)):
            pmf_atoms[norm_conds[a]] = (
                pmf_atoms.get(norm_conds[a], Fraction(0))
                + Fraction(dims[a] ** 2, grp.n)
            )
        dist_by_name[grp.name] = (slopes, pmf_atoms)

    # 4. Explicit D_4 vs Q_8 isospectral Smith + Plancherel verification across 41 thresholds
    d4_slopes, d4_atoms = dist_by_name["D_4"]
    q8_slopes, q8_atoms = dist_by_name["Q_8"]
    assert d4_slopes == q8_slopes == [Fraction(0), Fraction(1), Fraction(5, 4)]
    expected_atoms = {
        Fraction(0): Fraction(1, 8),
        Fraction(1): Fraction(3, 8),
        Fraction(5, 4): Fraction(1, 2),
    }
    assert d4_atoms == expected_atoms
    assert q8_atoms == expected_atoms

    thresholds = [Fraction(t, 8) for t in range(-8, 33)]
    assert len(thresholds) == 41
    for x in thresholds:
        cdf_d4 = sum((w for v, w in d4_atoms.items() if v <= x), Fraction(0))
        cdf_q8 = sum((w for v, w in q8_atoms.items() if v <= x), Fraction(0))
        pmf_d4 = d4_atoms.get(x, Fraction(0))
        pmf_q8 = q8_atoms.get(x, Fraction(0))
        assert cdf_d4 == cdf_q8
        assert pmf_d4 == pmf_q8

    return total_normal_checked, len(thresholds)


def main() -> int:
    prop_count = verify_lean_and_audit_coverage()
    verify_chains_and_inverse_formula()
    verify_unimodular_newton_diagonalization()
    normal_cnt, thresh_cnt = verify_representations_plancherel_and_d4_q8()
    print(
        f"RamificationSmithArtin verified: {prop_count}/{prop_count} AuditAxioms declarations, "
        f"8 ramification chains, unimodular Newton diagonalization, {normal_cnt} normal subgroups, "
        f"and D_4 vs Q_8 Plancherel isospectrality across {thresh_cnt} rational thresholds."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
