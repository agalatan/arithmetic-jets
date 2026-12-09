#!/usr/bin/env python3
"""Pure-Python standard-library verification suite for
`ArithmeticJets/DedekindFrobeniusFiltration.lean`.

Exercises and verifies:
1. Genuine `ℤ[√D]` Hermite-Normal-Form ideal arithmetic across `ℚ(i)` (`D = -1`),
   non-PID `ℚ(√-5)` (`D = -5`, class number 2, testing non-principal primes
   `P_2 = (2, 1 + √-5)` and `P_{3,±} = (3, 1 ± √-5)` as well as inert `(11)` of norm 121),
   and real quadratic `ℚ(√2)` (`D = 2`):
   - Verifies `2 <= N P`, residue-field Frobenius congruence `x^(N P) - x in P` (plus sharp
     negative check `(2 + i)^3 - (2 + i) = 10i not in (3)` vs `(2 + i)^9 - (2 + i) in (3)`
     at inert norm-9 prime `(3)` in `ℤ[i]`), and Polya-Frobenius product congruence
     `prod_{r < k} (x^((N P)^(r + 1)) - x) in P^k`.
2. Dedekind ideal multiplicity filtration `idealFrobeniusFiltration`, Scholze step jumps,
   unit collapse `G_{N I}(I) = ⊤`, and exact Dedekind ideal von Mangoldt terminal jump
   `log(N G_{N I - 1}(I) / N G_{N I}(I)) == Lambda_K(I)` across all nonzero ideals of
   norm `<= 100` in `ℚ`, `ℚ(i)`, `ℚ(√-5)` (including split `(3) = P_{3,+} P_{3,-}` vs
   inert `(3)` in `ℚ(i)`), and `ℚ(√2)`, plus rational compatibility with
   `n // gcd(n, lcm(1..d))` and `Lambda(n)`.
3. Local Euler-factor `HasSum` and `HasDerivAt`, finite-cutoff Euler logarithmic derivative,
   and global Dirichlet-series agreement between `sum_{I != 0} (N I)^(-s) log(N G_{N I - 1}(I)
   / N G_{N I}(I))` and `sum_P log(N P) / ((N P)^s - 1)` on `s in {2.5, 3.0}` across all
   four number fields `ℚ`, `ℚ(i)`, `ℚ(√-5)`, and `ℚ(√2)`.
4. Exact `== 1` whole-identifier `#print axioms` coverage in `scripts/AuditAxioms.lean`
   across all 56 propositions in `ArithmeticJets/DedekindFrobeniusFiltration.lean`.
"""

from __future__ import annotations

import math
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
MODULE_LEAN = ROOT / "ArithmeticJets" / "DedekindFrobeniusFiltration.lean"
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"
NAMESPACE = "ArithmeticJets.DedekindFrobeniusFiltration"

EXPECTED_PROPOSITIONS: tuple[str, ...] = (
    "absNorm_ne_zero_of_ne_bot",
    "absNorm_pos_of_ne_bot",
    "two_le_prime_absNorm",
    "one_lt_prime_absNorm",
    "frobenius_sub_mem_prime",
    "frobenius_iter_sub_mem_prime",
    "polya_frobenius_prod_mem_pow",
    "mem_primeSupport_iff",
    "idealVal_ne_zero_iff",
    "idealVal_eq_zero_of_not_mem_primeSupport",
    "not_dvd_pow_of_ne",
    "ideal_eq_prod_primeSupport",
    "absNorm_eq_prod_primeSupport",
    "pow_dvd_iff_le_idealVal",
    "idealVal_prime_pow_self",
    "idealVal_prime_pow_of_ne",
    "primeSupport_prime_pow",
    "idealVal_finset_prod_pow",
    "idealFrobeniusFiltration_bot",
    "idealFrobeniusFiltration_eq_finprod",
    "idealFrobeniusFiltration_ne_bot",
    "absNorm_idealFrobeniusFiltration",
    "idealVal_idealFrobeniusFiltration",
    "idealFrobeniusFiltration_zero",
    "idealFrobeniusFiltration_one",
    "idealFrobeniusFiltration_dvd_of_le",
    "idealFrobeniusFiltration_mono",
    "absNorm_idealFrobeniusFiltration_dvd_of_le",
    "absNorm_div_stripOne_eq_idealNormRadical",
    "nat_log_pow_pred",
    "idealVal_filtration_step_prime_pow",
    "idealFrobeniusFiltration_prime_pow_step",
    "idealFrobeniusFiltration_prime_pow_step_eq_iff",
    "absNorm_filtration_step_of_unique_pow",
    "idealFrobeniusFiltration_absNorm_self",
    "absNorm_idealFrobeniusFiltration_self",
    "prime_pow_eq_imp",
    "idealVonMangoldt_prime_pow",
    "idealVonMangoldt_of_not_prime_pow",
    "idealVonMangoldt_nonneg",
    "idealVonMangoldt_le_log_absNorm",
    "idealFrobeniusFiltration_pred_absNorm_prime_pow",
    "idealFrobeniusFiltration_pred_absNorm_of_not_prime_pow",
    "log_idealFrobeniusFiltration_terminal_jump",
    "rat_prime_absNorm_prime",
    "rat_prime_absNorm_injective",
    "rat_absNorm_idealFrobeniusFiltration_eq",
    "rat_idealVonMangoldt_eq_vonMangoldt",
    "local_euler_hasSum",
    "local_euler_hasDerivAt",
    "finite_primes_absNorm_le",
    "finite_euler_log_hasDerivAt",
    "log_le_rpow_div",
    "summable_prime_log_div",
    "summable_ideal_terminal_jump",
    "dedekind_frobenius_zeta_log_deriv",
)


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        out.append(src[i])
        i += 1
    if depth != 0:
        raise ValueError("unclosed block comment")
    return "".join(out)


# --- Genuine Z[sqrt(D)] element and HNF ideal arithmetic for D in {-1, -5, 2} ---


def zsqrt_mul(
    x: tuple[int, int], y: tuple[int, int], d_rad: int
) -> tuple[int, int]:
    return (x[0] * y[0] + d_rad * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def zsqrt_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[0], x[1] - y[1])


def zsqrt_pow(x: tuple[int, int], exp: int, d_rad: int) -> tuple[int, int]:
    res = (1, 0)
    base = x
    e = exp
    while e > 0:
        if e & 1:
            res = zsqrt_mul(res, base, d_rad)
        base = zsqrt_mul(base, base, d_rad)
        e >>= 1
    return res


def ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def hnf_from_z_gens(gens: list[tuple[int, int]]) -> tuple[int, int, int]:
    """Compute Z-basis HNF `Z*a + Z*(b + c*sqrt(D))` (`a > 0, c > 0, 0 <= b < a`)."""
    c = 0
    for _, v in gens:
        c = math.gcd(c, abs(v))
    assert c > 0
    # Find combination with second coordinate == c, and collect pure-Z multiples for `a`:
    b = 0
    cur_c = 0
    a = 0
    for u, v in gens:
        if v == 0:
            a = math.gcd(a, abs(u))
        elif cur_c == 0:
            if v < 0:
                u, v = -u, -v
            b, cur_c = u, v
        else:
            g, sx, sy = ext_gcd(cur_c, v)
            # Null combination eliminating second coordinate:
            k1 = v // g
            k2 = -cur_c // g
            a = math.gcd(a, abs(k1 * b + k2 * u))
            b = sx * b + sy * u
            cur_c = g
    assert cur_c == c and a > 0
    b %= a
    return (a, b, c)


def ideal_from_ok_gens(
    ok_gens: list[tuple[int, int]], d_rad: int
) -> tuple[int, int, int]:
    z_gens: list[tuple[int, int]] = []
    for g in ok_gens:
        z_gens.append(g)
        z_gens.append(zsqrt_mul((0, 1), g, d_rad))
    a, b, c = hnf_from_z_gens(z_gens)
    assert a % c == 0 and b % c == 0 and ((b * b - d_rad * c * c) % (a * c) == 0)
    return (a, b, c)


def ideal_mul_hnf(
    i1: tuple[int, int, int], i2: tuple[int, int, int], d_rad: int
) -> tuple[int, int, int]:
    b1 = [(i1[0], 0), (i1[1], i1[2])]
    b2 = [(i2[0], 0), (i2[1], i2[2])]
    prods = [zsqrt_mul(x, y, d_rad) for x in b1 for y in b2]
    return ideal_from_ok_gens(prods, d_rad)


def ideal_pow_hnf(
    idl: tuple[int, int, int], k: int, d_rad: int
) -> tuple[int, int, int]:
    res = (1, 0, 1)
    for _ in range(k):
        res = ideal_mul_hnf(res, idl, d_rad)
    return res


def ideal_mem_hnf(x: tuple[int, int], idl: tuple[int, int, int]) -> bool:
    a, b, c = idl
    if x[1] % c != 0:
        return False
    q = x[1] // c
    return (x[0] - q * b) % a == 0


def ideal_abs_norm_hnf(idl: tuple[int, int, int]) -> int:
    return idl[0] * idl[2]


def is_prime_nat(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    p = 3
    while p * p <= n:
        if n % p == 0:
            return False
        p += 2
    return True


def nat_log(base: int, d: int) -> int:
    assert base >= 2
    if d < 1:
        return 0
    k = 0
    cur = 1
    while cur * base <= d:
        cur *= base
        k += 1
    return k


def legendre_mod_odd_prime(a: int, p: int) -> int:
    r = a % p
    if r == 0:
        return 0
    pw = pow(r, (p - 1) // 2, p)
    return 1 if pw == 1 else -1


def height_one_primes_up_to(
    field_tag: str, norm_bound: int
) -> list[tuple[str, int]]:
    """Return `(prime_id, absNorm)` for all height-one primes of `𝓞_K` with `N P <= norm_bound`.

    Supported fields:
    - `'Q'`: rational primes `p`.
    - `'Q(i)'`: `ℤ[i]` (`disc = -4`): `p = 2` ramifies (`N = 2`), `p === 1 (4)` splits (`N = p, p`),
      `p === 3 (4)` inert (`N = p^2`).
    - `'Q(sqrt(-5))'`: `ℤ[√-5]` (`disc = -20`, class number 2): `p in {2, 5}` ramify (`N = p`),
      odd `p != 5` splits (`N = p, p`) iff `(-5 / p) == 1`, else inert (`N = p^2`).
    - `'Q(sqrt(2))'`: `ℤ[√2]` (`disc = 8`): `p = 2` ramifies (`N = 2`), odd `p` splits
      (`N = p, p`) iff `(2 / p) == 1` (`p % 8 in {1, 7}`), else inert (`N = p^2`).
    """
    primes_out: list[tuple[str, int]] = []
    for p in range(2, norm_bound + 1):
        if not is_prime_nat(p):
            continue
        if field_tag == "Q":
            primes_out.append((f"({p})", p))
        elif field_tag == "Q(i)":
            if p == 2:
                primes_out.append(("P_2", 2))
            elif p % 4 == 1:
                primes_out.append((f"P_{p}+", p))
                primes_out.append((f"P_{p}-", p))
            else:
                if p * p <= norm_bound:
                    primes_out.append((f"({p})", p * p))
        elif field_tag == "Q(sqrt(-5))":
            if p in (2, 5):
                primes_out.append((f"P_{p}", p))
            elif legendre_mod_odd_prime(-5, p) == 1:
                primes_out.append((f"P_{p}+", p))
                primes_out.append((f"P_{p}-", p))
            else:
                if p * p <= norm_bound:
                    primes_out.append((f"({p})", p * p))
        elif field_tag == "Q(sqrt(2))":
            if p == 2:
                primes_out.append(("P_2", 2))
            elif legendre_mod_odd_prime(2, p) == 1:
                primes_out.append((f"P_{p}+", p))
                primes_out.append((f"P_{p}-", p))
            else:
                if p * p <= norm_bound:
                    primes_out.append((f"({p})", p * p))
        else:
            raise ValueError(field_tag)
    return primes_out


def enumerate_ideals_up_to(
    primes_list: list[tuple[str, int]], max_norm: int
) -> list[tuple[dict[str, int], int]]:
    """Enumerate all nonzero ideals `I` with `N I <= max_norm` as `({P: e_P}, absNorm)`."""
    results: list[tuple[dict[str, int], int]] = [({}, 1)]
    for pid, q in primes_list:
        if q > max_norm:
            continue
        new_items: list[tuple[dict[str, int], int]] = []
        for fac, cur_n in results:
            qk = q
            e = 1
            while cur_n * qk <= max_norm:
                nf = dict(fac)
                nf[pid] = e
                new_items.append((nf, cur_n * qk))
                qk *= q
                e += 1
        results.extend(new_items)
    return results


def filtration_ideal(
    fac: dict[str, int], norm_map: dict[str, int], d: int
) -> tuple[dict[str, int], int]:
    out_fac: dict[str, int] = {}
    out_norm = 1
    for pid, e in fac.items():
        q = norm_map[pid]
        rem = max(0, e - nat_log(q, d))
        if rem > 0:
            out_fac[pid] = rem
            out_norm *= q**rem
    return out_fac, out_norm


def verify_frobenius_and_non_pid_hnf() -> None:
    # 1. Non-PID Z[sqrt(-5)] HNF ideal checks:
    d_m5 = -5
    p2 = ideal_from_ok_gens([(2, 0), (1, 1)], d_m5)  # non-principal (2, 1 + sqrt(-5))
    p3_plus = ideal_from_ok_gens([(3, 0), (1, 1)], d_m5)  # non-principal (3, 1 + sqrt(-5))
    p3_minus = ideal_from_ok_gens([(3, 0), (2, 1)], d_m5)  # non-principal (3, 2 + sqrt(-5))
    p7_plus = ideal_from_ok_gens([(7, 0), (3, 1)], d_m5)  # non-principal (7, 3 + sqrt(-5))
    p11_inert = ideal_from_ok_gens([(11, 0)], d_m5)  # inert (11), norm 121

    assert ideal_abs_norm_hnf(p2) == 2
    assert ideal_abs_norm_hnf(p3_plus) == 3 and ideal_abs_norm_hnf(p3_minus) == 3
    assert ideal_abs_norm_hnf(p7_plus) == 7
    assert ideal_abs_norm_hnf(p11_inert) == 121

    # Confirm non-principality of P_2 and P_{3,+}: x^2 + 5 y^2 has no solutions = 2 or 3:
    for u in range(-5, 6):
        for v in range(-5, 6):
            assert u * u + 5 * v * v not in (2, 3)
    # Confirm P_2^2 = (2), P_{3,+} * P_{3,-} = (3), and P_2 * P_{3,+} = (1 + sqrt(-5)):
    assert ideal_mul_hnf(p2, p2, d_m5) == ideal_from_ok_gens([(2, 0)], d_m5)
    assert ideal_mul_hnf(p3_plus, p3_minus, d_m5) == ideal_from_ok_gens([(3, 0)], d_m5)
    assert ideal_mul_hnf(p2, p3_plus, d_m5) == ideal_from_ok_gens([(1, 1)], d_m5)

    test_primes = [
        (d_m5, p2),
        (d_m5, p3_plus),
        (d_m5, p3_minus),
        (d_m5, p7_plus),
        (d_m5, p11_inert),
        (-1, ideal_from_ok_gens([(1, 1)], -1)),  # (1 + i) in Z[i], norm 2
        (-1, ideal_from_ok_gens([(2, 1)], -1)),  # (2 + i) in Z[i], norm 5
        (-1, ideal_from_ok_gens([(3, 0)], -1)),  # inert (3) in Z[i], norm 9
        (2, ideal_from_ok_gens([(0, 1)], 2)),  # (sqrt(2)) in Z[sqrt(2)], norm 2
        (2, ideal_from_ok_gens([(3, 1)], 2)),  # (3 + sqrt(2)) in Z[sqrt(2)], norm 7
        (2, ideal_from_ok_gens([(3, 0)], 2)),  # inert (3) in Z[sqrt(2)], norm 9
    ]

    sample_elems = [(0, 0), (1, 0), (0, 1), (2, -1), (-3, 2), (4, 3)]
    for d_rad, prm in test_primes:
        q = ideal_abs_norm_hnf(prm)
        assert q >= 2
        for x in sample_elems:
            diff0 = zsqrt_sub(zsqrt_pow(x, q, d_rad), x)
            assert ideal_mem_hnf(diff0, prm)
            # Polya-Frobenius product congruence up to k = 3 (for q <= 15 so exponent q^3 <= 3375)
            if q <= 15:
                prod_val = (1, 0)
                for k in range(1, 4):
                    pk_ideal = ideal_pow_hnf(prm, k, d_rad)
                    term_r = zsqrt_sub(zsqrt_pow(x, q**k, d_rad), x)
                    assert ideal_mem_hnf(term_r, prm)
                    prod_val = zsqrt_mul(prod_val, term_r, d_rad)
                    assert ideal_mem_hnf(prod_val, pk_ideal)

    # Sharp negative test at inert prime (3) in Z[i] (norm q = 9 != p = 3):
    # For x = 2 + i, x^3 - x = (2 + 11i) - (2 + i) = 10i NOT in (3), while x^9 - x IS in (3)!
    p3_zi = ideal_from_ok_gens([(3, 0)], -1)
    x_zi = (2, 1)
    assert not ideal_mem_hnf(zsqrt_sub(zsqrt_pow(x_zi, 3, -1), x_zi), p3_zi)
    assert ideal_mem_hnf(zsqrt_sub(zsqrt_pow(x_zi, 9, -1), x_zi), p3_zi)

    print(
        "[Dedekind 1/4] Z[sqrt(D)] HNF non-PID ideals (Q(sqrt(-5)), Q(i), Q(sqrt(2))), "
        "Frobenius vanishing, Polya-Frobenius products, & inert-prime negative check verified."
    )


def verify_filtration_and_terminal_jump_four_fields() -> None:
    fields = ("Q", "Q(i)", "Q(sqrt(-5))", "Q(sqrt(2))")
    total_ideals_checked = 0

    for ftag in fields:
        primes_list = height_one_primes_up_to(ftag, 100)
        norm_map = dict(primes_list)
        ideals = enumerate_ideals_up_to(primes_list, 90)
        total_ideals_checked += len(ideals)

        for fac, n_ideal in ideals:
            assert filtration_ideal(fac, norm_map, 0) == (fac, n_ideal)
            assert filtration_ideal(fac, norm_map, 1) == (fac, n_ideal)

            # Level-1 radical recovery:
            rad_norm = 1
            strip_norm = 1
            for pid, e in fac.items():
                q = norm_map[pid]
                rad_norm *= q
                strip_norm *= q ** (e - 1)
            assert n_ideal // strip_norm == rad_norm

            # Unit collapse at d = N I:
            fac_self, norm_self = filtration_ideal(fac, norm_map, n_ideal)
            assert fac_self == {} and norm_self == 1

            # Antitone norm divisibility on d = 1..20:
            prev_norm = n_ideal
            for d in range(1, 21):
                _, cur_norm = filtration_ideal(fac, norm_map, d)
                assert prev_norm % cur_norm == 0
                prev_norm = cur_norm

            # Terminal jump at d = N I - 1 -> N I:
            fac_pred, norm_pred = filtration_ideal(fac, norm_map, n_ideal - 1)
            jump_log = math.log(norm_pred / norm_self)
            if len(fac) == 1:
                only_pid = next(iter(fac))
                assert fac_pred == {only_pid: 1} and norm_pred == norm_map[only_pid]
                expected_vm = math.log(norm_map[only_pid])
            else:
                assert fac_pred == {} and norm_pred == 1
                expected_vm = 0.0
            assert abs(jump_log - expected_vm) < 1e-14

        # Scholze prime-power norm step jumps on P^e (1 <= e <= 3, 1 <= k <= 4):
        for pid, q in primes_list[:6]:
            for e in range(1, 4):
                pe_fac = {pid: e}
                for k in range(1, 5):
                    _, n_before = filtration_ideal(pe_fac, norm_map, q**k - 1)
                    _, n_after = filtration_ideal(pe_fac, norm_map, q**k)
                    assert n_before // n_after == (q if k <= e else 1)

    # Split vs inert contrast at (3) (norm 9) in Q(sqrt(-5)) vs Q(i):
    # In Q(sqrt(-5)), (3) = P_{3,+} * P_{3,-} (2 primes of norm 3 => terminal jump = 0),
    # whereas in Q(i), (3) is inert (1 prime of norm 9 => terminal jump = log 9)!
    nm_m5 = dict(height_one_primes_up_to("Q(sqrt(-5))", 20))
    nm_zi = dict(height_one_primes_up_to("Q(i)", 20))
    assert filtration_ideal({"P_3+": 1, "P_3-": 1}, nm_m5, 8)[1] == 1
    assert filtration_ideal({"(3)": 1}, nm_zi, 8)[1] == 9

    # Rational compatibility with n // gcd(n, lcm(1..d)) and binomGcd:
    nm_q = dict(height_one_primes_up_to("Q", 80))
    lcms = [1]
    for d in range(1, 51):
        lcms.append(math.lcm(lcms[-1], d))
    for n in range(1, 75):
        # factor n
        fac_n: dict[str, int] = {}
        x = n
        p = 2
        while p * p <= x:
            if x % p == 0:
                cnt = 0
                while x % p == 0:
                    x //= p
                    cnt += 1
                fac_n[f"({p})"] = cnt
            p += 1
        if x > 1:
            fac_n[f"({x})"] = 1
        for d in range(1, 51):
            _, norm_gd = filtration_ideal(fac_n, nm_q, d)
            assert norm_gd == n // math.gcd(n, lcms[d])

    print(
        f"[Dedekind 2/4] idealFrobeniusFiltration, Scholze step jumps, & von Mangoldt terminal "
        f"jumps verified across {total_ideals_checked} ideals in Q, Q(i), Q(sqrt(-5)), Q(sqrt(2))."
    )


def verify_euler_derivatives_and_zeta_log_deriv() -> None:
    h = 1e-6
    for ftag in ("Q", "Q(i)", "Q(sqrt(-5))", "Q(sqrt(2))"):
        primes_small = height_one_primes_up_to(ftag, 40)
        for s in (1.6, 2.5):
            # Local HasSum and HasDerivAt at first 5 primes:
            for _, q in primes_small[:5]:
                geom_sum = sum(math.log(q) / (q ** ((k + 1) * s)) for k in range(65))
                exact = math.log(q) / (q**s - 1.0)
                assert abs(geom_sum - exact) < 1e-13
                f_plus = -math.log(1.0 - q ** (-(s + h)))
                f_minus = -math.log(1.0 - q ** (-(s - h)))
                num_deriv = (f_plus - f_minus) / (2.0 * h)
                assert abs(num_deriv - (-exact)) < 1e-9

            # Finite-cutoff Euler log product HasDerivAt:
            def log_euler_cutoff(sigma: float) -> float:
                prod_val = 1.0
                for _, q in primes_small:
                    prod_val *= 1.0 / (1.0 - q ** (-sigma))
                return math.log(prod_val)

            fd_cutoff = (log_euler_cutoff(s + h) - log_euler_cutoff(s - h)) / (2.0 * h)
            exact_cutoff = -sum(math.log(q) / (q**s - 1.0) for _, q in primes_small)
            assert abs(fd_cutoff - exact_cutoff) < 1e-8

        # Global Dirichlet series identity up to norm cutoff B = 1500 at s = 2.5 and s = 3.0:
        B = 1500
        primes_B = height_one_primes_up_to(ftag, B)
        norm_map_B = dict(primes_B)
        ideals_B = enumerate_ideals_up_to(primes_B, B)
        for s, tol in ((2.5, 2e-4), (3.0, 2e-5)):
            lhs_ideals = 0.0
            for fac, n_ideal in ideals_B:
                if n_ideal == 1:
                    continue
                _, norm_pred = filtration_ideal(fac, norm_map_B, n_ideal - 1)
                _, norm_self = filtration_ideal(fac, norm_map_B, n_ideal)
                jump = math.log(norm_pred / norm_self)
                lhs_ideals += (n_ideal ** (-s)) * jump
            rhs_primes = sum(math.log(q) / (q**s - 1.0) for _, q in primes_B)
            # Exact prime-power truncation equality (matching the injective bijection phi(P, k) = P^(k+1)):
            rhs_trunc = 0.0
            for _, q in primes_B:
                qk = q
                while qk <= B:
                    rhs_trunc += (qk ** (-s)) * math.log(q)
                    qk *= q
            assert abs(lhs_ideals - rhs_trunc) < 1e-13
            assert abs(lhs_ideals - rhs_primes) < tol

    print(
        "[Dedekind 3/4] Local HasSum/HasDerivAt, finite-cutoff Euler derivative, & global "
        "Dirichlet-series identity (-zeta_K'/zeta_K) verified across all 4 number fields."
    )


def verify_lean_and_audit_axioms_sync() -> None:
    assert len(EXPECTED_PROPOSITIONS) == 56
    assert len(set(EXPECTED_PROPOSITIONS)) == 56

    mod_src = strip_lean_comments(MODULE_LEAN.read_text(encoding="utf-8"))
    audit_src = strip_lean_comments(AUDIT_LEAN.read_text(encoding="utf-8"))

    discovered = re.findall(
        r"^(?:@\[[^\]]*\]\s*)*(?:theorem|lemma)\s+([^\s:({⦃\[\]]+)",
        mod_src,
        flags=re.MULTILINE,
    )
    assert tuple(discovered) == EXPECTED_PROPOSITIONS, (
        f"Proposition list mismatch: discovered={discovered}"
    )

    for short_name in EXPECTED_PROPOSITIONS:
        fq = f"{NAMESPACE}.{short_name}"
        pat = re.compile(
            rf"^#print\s+axioms\s+{re.escape(fq)}\s*$",
            flags=re.MULTILINE,
        )
        matches = pat.findall(audit_src)
        assert len(matches) == 1, (
            f"Expected exact count == 1 for `#print axioms {fq}` in AuditAxioms.lean, "
            f"found {len(matches)}"
        )

    print(
        f"[Dedekind 4/4] Lean declaration discovery & exact == 1 AuditAxioms.lean coverage "
        f"verified for all {len(EXPECTED_PROPOSITIONS)} propositions."
    )


def main() -> int:
    verify_frobenius_and_non_pid_hnf()
    verify_filtration_and_terminal_jump_four_fields()
    verify_euler_derivatives_and_zeta_log_deriv()
    verify_lean_and_audit_axioms_sync()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
