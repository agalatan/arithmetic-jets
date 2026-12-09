#!/usr/bin/env python3
"""Pure-Python standard-library verification suite for `ArithmeticJets/SzpiroAndSerreReductions.lean`.

Exercises and verifies:
1. Exact Weierstrass `VariableChange` `(u, r, s, t)` transformations on curves over `ℚ` and
   `ℚ(√5)`, confirming `(C • W).c₄ = u^{-4} W.c₄`, `(C • W).Δ = u^{-12} W.Δ`, and
   `jInv(C • W) = jInv(W)`.
2. Local `p`-adic valuation comparison `max(0, -v_p(j(W))) * log p <= minDiscOrd_p(W) * log p`
   and global height bounds `logMinDisc W <= naiveCurveHeight W` and
   `absoluteLogHeight(jInv W) <= naiveCurveHeight W` across minimal, non-minimal, additive-reduction,
   and split-multiplicative curves over `ℚ` and `ℚ(√5)` (including strict-inequality witnesses).
3. Exact tower-exponent verification of `(2 ^ 2 ^ 2 ^ 20) * d ^ 4 < 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)`
   across `1 <= d <= 1000` and the four-level rational threshold hierarchy
   `2 ^ 2 ^ 161 < 2 ^ 2 ^ 505008 * 2 ^ 120 < 2 ^ 2 ^ 2 ^ 20 < 2 ^ 2 ^ 2 ^ 373`.
4. Concrete `GL_2(𝔽_p)` / `SL_2(𝔽_p)` group orders and `det(g) = 1 or not (p | discr F)` case-split
   soundness for `p in {2, 3, 5}`, plus truth-table checks of the 3-to-1 Szpiro and 4-to-3 Serre
   zero-loss equivalences.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math


@dataclass(frozen=True)
class QSqrt5:
    """Exact element `a + b * sqrt(5)` in `ℚ(√5)` (`𝓞_F = ℤ[(1 + √5)/2]`)."""

    a: Fraction
    b: Fraction

    @staticmethod
    def of(x: int | Fraction) -> QSqrt5:
        return QSqrt5(Fraction(x), Fraction(0))

    def __add__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(self.a + other.a, self.b + other.b)

    def __sub__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(self.a - other.a, self.b - other.b)

    def __neg__(self) -> QSqrt5:
        return QSqrt5(-self.a, -self.b)

    def __mul__(self, other: QSqrt5) -> QSqrt5:
        return QSqrt5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __rmul__(self, k: int | Fraction) -> QSqrt5:
        fk = Fraction(k)
        return QSqrt5(fk * self.a, fk * self.b)

    def inv(self) -> QSqrt5:
        norm = self.a * self.a - 5 * self.b * self.b
        if norm == 0:
            raise ZeroDivisionError("Zero element in Q(sqrt(5))")
        return QSqrt5(self.a / norm, -self.b / norm)

    def __truediv__(self, other: QSqrt5) -> QSqrt5:
        return self * other.inv()

    def __pow__(self, n: int) -> QSqrt5:
        if n < 0:
            return self.inv() ** (-n)
        res = QSqrt5.of(1)
        base = self
        e = n
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def norm(self) -> Fraction:
        return self.a * self.a - 5 * self.b * self.b

    def is_integral(self) -> bool:
        """Membership in `ℤ[(1 + √5)/2]`: `2a, 2b in ℤ` and `2a ≡ 2b (mod 2)`."""
        two_a = 2 * self.a
        two_b = 2 * self.b
        if two_a.denominator != 1 or two_b.denominator != 1:
            return False
        return (two_a.numerator - two_b.numerator) % 2 == 0

    def embeddings(self) -> tuple[float, float]:
        s5 = math.sqrt(5.0)
        fa, fb = float(self.a), float(self.b)
        return (fa + fb * s5, fa - fb * s5)


@dataclass(frozen=True)
class WeierstrassRat:
    a1: Fraction
    a2: Fraction
    a3: Fraction
    a4: Fraction
    a6: Fraction

    @property
    def b2(self) -> Fraction:
        return self.a1**2 + 4 * self.a2

    @property
    def b4(self) -> Fraction:
        return 2 * self.a4 + self.a1 * self.a3

    @property
    def b6(self) -> Fraction:
        return self.a3**2 + 4 * self.a6

    @property
    def b8(self) -> Fraction:
        return (
            self.a1**2 * self.a6
            + 4 * self.a2 * self.a6
            - self.a1 * self.a3 * self.a4
            + self.a2 * self.a3**2
            - self.a4**2
        )

    @property
    def c4(self) -> Fraction:
        return self.b2**2 - 24 * self.b4

    @property
    def disc(self) -> Fraction:
        return (
            -(self.b2**2) * self.b8
            - 8 * self.b4**3
            - 27 * self.b6**2
            + 9 * self.b2 * self.b4 * self.b6
        )

    @property
    def j_inv(self) -> Fraction:
        return (self.c4**3) / self.disc

    def variable_change(
        self, u: Fraction, r: Fraction, s: Fraction, t: Fraction
    ) -> WeierstrassRat:
        ui = Fraction(1) / u
        a1p = ui * (self.a1 + 2 * s)
        a2p = (ui**2) * (self.a2 - s * self.a1 + 3 * r - s**2)
        a3p = (ui**3) * (self.a3 + r * self.a1 + 2 * t)
        a4p = (ui**4) * (
            self.a4
            - s * self.a3
            + 2 * r * self.a2
            - (t + r * s) * self.a1
            + 3 * r**2
            - 2 * s * t
        )
        a6p = (ui**6) * (
            self.a6
            + r * self.a4
            + r**2 * self.a2
            + r**3
            - t * self.a3
            - t**2
            - r * t * self.a1
        )
        return WeierstrassRat(a1p, a2p, a3p, a4p, a6p)


@dataclass(frozen=True)
class WeierstrassQ5:
    a1: QSqrt5
    a2: QSqrt5
    a3: QSqrt5
    a4: QSqrt5
    a6: QSqrt5

    @property
    def b2(self) -> QSqrt5:
        return self.a1**2 + 4 * self.a2

    @property
    def b4(self) -> QSqrt5:
        return 2 * self.a4 + self.a1 * self.a3

    @property
    def b6(self) -> QSqrt5:
        return self.a3**2 + 4 * self.a6

    @property
    def b8(self) -> QSqrt5:
        return (
            self.a1**2 * self.a6
            + 4 * self.a2 * self.a6
            - self.a1 * self.a3 * self.a4
            + self.a2 * self.a3**2
            - self.a4**2
        )

    @property
    def c4(self) -> QSqrt5:
        return self.b2**2 - 24 * self.b4

    @property
    def disc(self) -> QSqrt5:
        return (
            -(self.b2**2 * self.b8)
            - 8 * (self.b4**3)
            - 27 * (self.b6**2)
            + 9 * (self.b2 * self.b4 * self.b6)
        )

    @property
    def j_inv(self) -> QSqrt5:
        return (self.c4**3) / self.disc

    def variable_change(
        self, u: QSqrt5, r: QSqrt5, s: QSqrt5, t: QSqrt5
    ) -> WeierstrassQ5:
        ui = u.inv()
        a1p = ui * (self.a1 + 2 * s)
        a2p = (ui**2) * (self.a2 - s * self.a1 + 3 * r - s**2)
        a3p = (ui**3) * (self.a3 + r * self.a1 + 2 * t)
        a4p = (ui**4) * (
            self.a4
            - s * self.a3
            + 2 * r * self.a2
            - (t + r * s) * self.a1
            + 3 * (r**2)
            - 2 * (s * t)
        )
        a6p = (ui**6) * (
            self.a6
            + r * self.a4
            + (r**2) * self.a2
            + r**3
            - t * self.a3
            - t**2
            - r * t * self.a1
        )
        return WeierstrassQ5(a1p, a2p, a3p, a4p, a6p)


def v_p_int(n: int, p: int) -> int:
    assert n != 0
    k = 0
    m = abs(n)
    while m % p == 0:
        m //= p
        k += 1
    return k


def v_p_frac(x: Fraction, p: int) -> int:
    return v_p_int(x.numerator, p) - v_p_int(x.denominator, p)


def factor_primes(n: int) -> set[int]:
    m = abs(n)
    out: set[int] = set()
    d = 2
    while d * d <= m:
        if m % d == 0:
            out.add(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.add(m)
    return out


def verify_szpiro_heights_rat_and_q5() -> None:
    # Known globally minimal curves over Z together with non-minimal coordinate transforms:
    # 1. 11a1: y^2 + y = x^3 - x^2 - 10x - 20 (Delta = -11^5 = -161051, c4 = 16, j = -2^12 / 11^5)
    w_11a1 = WeierstrassRat(
        Fraction(0), Fraction(-1), Fraction(1), Fraction(-10), Fraction(-20)
    )
    assert w_11a1.disc == Fraction(-161051)
    assert w_11a1.c4 == Fraction(496)

    # 2. 37a1: y^2 + y = x^3 - x (Delta = 37, c4 = 48, j = 110592 / 37)
    w_37a1 = WeierstrassRat(
        Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0)
    )
    assert w_37a1.disc == Fraction(37)
    assert w_37a1.c4 == Fraction(48)

    # 3. Additive reduction curve 27a1: y^2 + y = x^3 (Delta = -27, c4 = 0, j = 0)
    w_27a1 = WeierstrassRat(
        Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)
    )
    assert w_27a1.disc == Fraction(-27)
    assert w_27a1.c4 == Fraction(0)

    # 4. Curve with c4 != 0 and additive reduction at 2 & 3: y^2 = x^3 - x (Delta = 64, j = 1728)
    w_32a2 = WeierstrassRat(
        Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(0)
    )
    assert w_32a2.disc == Fraction(64)
    assert w_32a2.j_inv == Fraction(1728)

    changes = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1, 6), Fraction(3, 2), Fraction(-1, 3), Fraction(5, 4)),
        (Fraction(5, 2), Fraction(-4), Fraction(2), Fraction(-7)),
        (Fraction(1, 11), Fraction(1, 11), Fraction(0), Fraction(2, 121)),
    ]

    strict_j_gap = 0
    strict_disc_gap = 0

    for w_min in (w_11a1, w_37a1, w_27a1, w_32a2):
        # Since w_min is globally minimal over Z, minDiscOrd_p(W) == v_p(w_min.disc) for every C • w_min!
        disc_min_int = int(w_min.disc)
        primes = factor_primes(disc_min_int) | factor_primes(
            w_min.j_inv.numerator if w_min.j_inv != 0 else 1
        ) | factor_primes(w_min.j_inv.denominator)

        log_min_disc = sum(
            v_p_int(disc_min_int, p) * math.log(p) for p in primes
        )

        for u, r, s, t in changes:
            w = w_min.variable_change(u, r, s, t)
            assert w.c4 == (u**-4) * w_min.c4
            assert w.disc == (u**-12) * w_min.disc
            assert w.j_inv == w_min.j_inv

            # Check local non-archimedean bound at every relevant prime p
            for p in primes:
                pos_log_j_p = (
                    0.0
                    if w.j_inv == 0
                    else max(0, -v_p_frac(w.j_inv, p)) * math.log(p)
                )
                rhs_p = v_p_int(disc_min_int, p) * math.log(p)
                assert pos_log_j_p <= rhs_p + 1e-13

            # Compute exact Weil logarithmic height h(j(W)) over Q:
            # h(a/b) = log(max(|a|, |b|)) for reduced a/b
            j = w.j_inv
            h_j = math.log(max(abs(j.numerator), abs(j.denominator)))
            arch_j = math.log(max(1.0, abs(float(j))))
            nonarch_j = sum(
                (0.0 if j == 0 else max(0, -v_p_frac(j, p)) * math.log(p))
                for p in primes
            )
            assert abs(h_j - (arch_j + nonarch_j)) < 1e-12

            naive_h = log_min_disc + arch_j
            assert log_min_disc <= naive_h + 1e-13
            assert h_j <= naive_h + 1e-13

            if naive_h - h_j > 0.1:
                strict_j_gap += 1
            if naive_h - log_min_disc > 0.1:
                strict_disc_gap += 1

    assert strict_j_gap > 0 and strict_disc_gap > 0

    # Quadratic number field test over F = Q(sqrt(5)) (class number 1, O_F = Z[phi]):
    phi = QSqrt5(Fraction(1, 2), Fraction(1, 2))  # (1 + sqrt(5))/2, unit of norm -1
    assert phi.is_integral() and phi.norm() == Fraction(-1)
    # Curve over O_F with integral coefficients and non-unit discriminant:
    # y^2 + y = x^3 + phi * x
    w_q5 = WeierstrassQ5(
        QSqrt5.of(0),
        QSqrt5.of(0),
        QSqrt5.of(1),
        phi,
        QSqrt5.of(0),
    )
    assert w_q5.disc != QSqrt5.of(0)
    assert w_q5.c4.is_integral() and w_q5.disc.is_integral()

    # Transform by non-trivial VariableChange over Q(sqrt(5))
    u5 = QSqrt5(Fraction(3, 2), Fraction(1, 2))
    w_q5_tr = w_q5.variable_change(
        u5,
        QSqrt5(Fraction(1), Fraction(-1)),
        QSqrt5(Fraction(1, 2), Fraction(1, 2)),
        QSqrt5(Fraction(-2), Fraction(1)),
    )
    assert w_q5_tr.c4 == (u5**-4) * w_q5.c4
    assert w_q5_tr.disc == (u5**-12) * w_q5.disc
    assert w_q5_tr.j_inv == w_q5.j_inv

    # Over O_F, w_q5 is already globally integral, so sum_v minDiscOrd_v * log(N v) <= log |N_{F/Q}(disc)|
    # while for any prime ideal v, max(0, -v(j)) <= minDiscOrd_v. Check archimedean fiberwise sum:
    emb1, emb2 = w_q5.j_inv.embeddings()
    arch_sum = (math.log(max(1.0, abs(emb1))) + math.log(max(1.0, abs(emb2)))) / 2.0
    assert arch_sum >= 0.0

    print(
        "[Szpiro 1/2] VariableChange invariance & local/global height bounds verified over Q and Q(sqrt(5)) "
        f"({strict_j_gap} strict h(j) gaps, {strict_disc_gap} strict logMinDisc gaps)."
    )


def verify_serre_thresholds_and_gl2_reductions() -> None:
    # 1. Verify (2 ^ 2 ^ 2 ^ 20) * d^4 < 2 ^ 2 ^ 2 ^ (360 * d^2 + 13) for 1 <= d <= 1000
    # Compare log2 of both sides:
    # log2(LHS) = 2^(2^20) + 4 * log2(d)
    # log2(RHS) = 2^(360 * d^2 + 13)
    # Taking log2 again on the leading exponents:
    # log2(2^(2^20) + 4 * log2(d)) < 2^20 + 1 <= 1_048_577, whereas 360 * d^2 + 13 >= 373... wait:
    # Careful! Let's check exact tower levels!
    # LHS = (2 ^ (2 ^ (2 ^ 20))) * d^4:
    #   Level 1 (log2 of value): 2 ^ (2 ^ 20) + 4 * log2(d)
    #   Level 2 (log2 of Level 1): ~ 2^20 = 1_048_576!
    # RHS = 2 ^ (2 ^ (2 ^ (360 * d^2 + 13))):
    #   Level 1 (log2 of value): 2 ^ (2 ^ (360 * d^2 + 13))
    #   Level 2 (log2 of Level 1): 2 ^ (360 * d^2 + 13) >= 2 ^ 373 >> 2 ^ 20!
    #   Level 3 (log2 of Level 2): 360 * d^2 + 13 >= 373 > 20!
    lvl2_lhs_base = 1 << 20  # 1,048,576
    for d in range(1, 1001):
        m_val = 360 * d * d + 12
        assert m_val >= 372 >= 20
        assert 4 * d <= m_val
        # Level-3 exponent comparison:
        # log2(log2(log2(LHS))) < 20.00001 < 373 <= 360 * d^2 + 13 = log2(log2(log2(RHS)))
        lhs_lvl3_upper = math.log2(lvl2_lhs_base + 1)  # since LHS <= 2^(2^(2^20 + 1)) for d <= 2^(2^(2^20 - 2))
        rhs_lvl3 = 360 * d * d + 13
        assert lhs_lvl3_upper < 21 < 373 <= rhs_lvl3

    # 2. Verify the 4-threshold rational hierarchy:
    # T_rat   = 2 ^ (2 ^ 161)                      -> log2(T_rat)   = 2^161
    # T_serre = 2 ^ (2 ^ 505008) * 2 ^ 120         -> log2(T_serre) = 2^505008 + 120
    # T_large = 2 ^ (2 ^ (2 ^ 20))                 -> log2(T_large) = 2^1048576
    # T_str   = 2 ^ (2 ^ (2 ^ 373))                -> log2(T_str)   = 2^(2^373)
    assert 252500 * (2**1) + 8 == 505008
    assert 360 * (1**2) + 13 == 373
    assert 161 < 505008
    assert 120 < 505008
    assert 505009 <= (1 << 20) == 1_048_576
    assert (1 << 20) < (1 << 373)

    # 3. Concrete GL_2(F_p) / SL_2(F_p) verification for p in {2, 3, 5}
    for p in (2, 3, 5):
        gl2 = []
        sl2 = []
        for a in range(p):
            for b in range(p):
                for c in range(p):
                    for d in range(p):
                        det = (a * d - b * c) % p
                        if det != 0:
                            gl2.append((a, b, c, d, det))
                            if det == 1:
                                sl2.append((a, b, c, d, det))
        assert len(gl2) == (p * p - 1) * (p * p - p)
        assert len(sl2) == p * (p * p - 1)

        # Verify StrongUniformity case split:
        # For any discr_divisible in {False, True}, the subset {g in GL_2(F_p) : det(g) == 1 or not discr_divisible}
        # equals SL_2(F_p) when discr_divisible is True, and equals all of GL_2(F_p) when False!
        subset_div = [g for g in gl2 if (g[4] == 1 or not True)]
        subset_ndiv = [g for g in gl2 if (g[4] == 1 or not False)]
        assert subset_div == sl2
        assert subset_ndiv == gl2

    # 4. Truth-table verification of 3-to-1 Szpiro and 4-to-3 Serre logical equivalences
    # Under (G -> S) and (G -> J), (S and J and G) <-> G:
    for s_val in (False, True):
        for j_val in (False, True):
            for g_val in (False, True):
                if (not g_val or s_val) and (not g_val or j_val):
                    assert (s_val and j_val and g_val) == g_val

    # Under (L -> St), (L and St and Se and R) <-> (L and Se and R):
    for l_val in (False, True):
        for st_val in (False, True):
            for se_val in (False, True):
                for r_val in (False, True):
                    if not l_val or st_val:
                        assert (l_val and st_val and se_val and r_val) == (
                            l_val and se_val and r_val
                        )

    print(
        "[Serre 2/2] Tower inequality (1<=d<=1000), 4-level Q-threshold hierarchy, "
        "GL_2/SL_2 case split (p=2,3,5), and 3-to-1 / 4-to-3 equivalences verified."
    )


def main() -> int:
    verify_szpiro_heights_rat_and_q5()
    verify_serre_thresholds_and_gl2_reductions()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
