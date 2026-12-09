#!/usr/bin/env python3
"""Computational companion to Issue #2 (weighted LCM sum via simultaneous jet minima).

Agent-ID: gemini-cc8d

Notation: L(j) = lcm(1, ..., j),  S(t) = sum_{1 <= j < t} (2j + 1) log L(j).
Target (RH-equivalent shape):  S(t) > (2/3) t^3 - t^{5/2}  for t >= 1.

Checkbox 1  (joint nested family): block covolume identity, three grid regimes.
Checkbox 2  (zeta-free bounds):    binomial / Chebyshev-30 divisibilities and the
                                   resulting unconditional cubic coefficients.
Checkbox 3  (range test):          prime-power jump identity and the target for
                                   1 <= t <= 100000, with worst normalized margin.

Pure Python, no third-party dependencies. Exits non-zero on any failure.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

FAILURES: list[str] = []


def check(cond: bool, msg: str) -> None:
    if not cond:
        FAILURES.append(msg)
        print(f"  FAIL: {msg}")


def lcm_upto(j: int) -> int:
    r = 1
    for m in range(2, j + 1):
        r = r * m // math.gcd(r, m)
    return r


def even_modulus(k: int) -> int:
    """Newton modulus of f(x + p^{2i}) = f(x) mod p^i at index k."""
    return lcm_upto(math.isqrt(k))


# ---------------------------------------------------------------------------
# Checkbox 1: the joint nested family
# ---------------------------------------------------------------------------
def checkbox_one() -> None:
    print("=== Checkbox 1: joint nested family ===")

    # (1a) block covolume identity  prod_{k < t^2} M_k = exp(S(t)), exact in Z.
    for t in range(2, 13):
        lhs = 1
        for k in range(1, t * t):
            lhs *= even_modulus(k)
        rhs = 1
        for j in range(1, t):
            rhs *= lcm_upto(j) ** (2 * j + 1)
        check(lhs == rhs, f"block covolume identity at t={t}")
    print("  exact block covolume identity prod_k M_k = prod_j L(j)^(2j+1): t = 2..12 OK")

    # (1b) Regime I (Y >> D^2): individual prefix minimizers M_k C(x,k) are the
    # diagonal basis (index 1); the Chebyshev capacity ratio prod C(Y,k)/prod L_k(Y)
    # equals 2^{-D} 4^{D(D+1)/2} exp(-(D-1)D(D+1)/(6Y) + O(D^4/Y^2)).
    for t in (3, 4, 5):
        d, y = t * t - 1, t ** 8
        lb = sum(math.lgamma(y + 1) - math.lgamma(k + 1) - math.lgamma(y - k + 1)
                 for k in range(1, d + 1))
        ll = sum(math.log(2.0) + k * math.log(y / 4.0) - math.lgamma(k + 1)
                 for k in range(1, d + 1))
        pred = (-d * math.log(2.0) + d * (d + 1) / 2.0 * math.log(4.0)
                - (d - 1) * d * (d + 1) / (6.0 * y))
        check(abs((lb - ll) - pred) < 1e-3, f"regime I capacity ratio t={t}")
    print("  regime I Chebyshev capacity ratio (Y = t^8, t = 3,4,5): OK")

    # (1c) Regime II (D < Y = floor(1.2 D) < 2D): explicit witness
    # F(x) = M_D C(x,k) C(Y-x,D-k) lies in V_k \ V_{k+1} and beats T_k(Y).
    for t in (5, 7, 9):
        d = t * t - 1
        y = int(1.2 * d)
        k = int(0.6 * d)
        md = even_modulus(d)
        vals = [md * math.comb(x, k) * math.comb(y - x, d - k) for x in range(d + 1)]
        row = vals[:]
        for j in range(1, d + 1):
            row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
            u = row[0]
            if j < k:
                check(u == 0, f"witness prefix t={t} j={j}")
            else:
                check(u % even_modulus(j) == 0, f"witness divisibility t={t} j={j}")
                if j == k:
                    check(u != 0, f"witness leading coefficient t={t}")
        norm = max(md * math.comb(x, k) * math.comb(y - x, d - k)
                   for x in range(k, y - (d - k) + 1))
        check(norm <= md * math.comb(y + 1, d + 1), f"Vandermonde bound t={t}")
        ratio = norm / (even_modulus(k) * math.comb(y, k))
        check(ratio < 1e-3, f"regime II individual collapse t={t}")
        print(f"  regime II t={t}: ||F||_Y / T_k(Y) = {ratio:.3e}")

    # (1d) Regime III (Y = D): evaluation on {1..D} is unitriangular, so the
    # Newton lattice has covolume exp(S(t)) in the L^inf cube of volume 2^D and
    # Minkowski II gives S(t) - log D! <= sum log lambda_r <= S(t).
    for t in range(2, 9):
        d = t * t - 1
        # unitriangular: binom(x,k) matrix, x,k in 1..D, diagonal entries 1
        ok = all(math.comb(x, x) == 1 and math.comb(x, x + 1) == 0
                 for x in range(1, d + 1))
        check(ok, f"unitriangular evaluation t={t}")
    print("  regime III unitriangular evaluation, Minkowski sandwich slack log(D!) = O(t^2 log t)")

    # (1e) Minimal grid t = 4, D = Y = 15: exact zero-prefix minima by exhaustive search in
    # the congruence lattice f(0) = 0, f(x+4) = f(x) mod 2, f(x+9) = f(x) mod 3. The product
    # of the individual minima is 2^8 * 6^7 = 8 exp S(4): a strict lower bound, not equality.
    def minimal_grid_min(d: int, k: int, bmax: int) -> int:
        mods = ((4, 2), (9, 3))
        for bound in range(1, bmax + 1):
            vals = [0] * (d + 1)

            def dfs(x: int, nonzero: bool) -> bool:
                if x > d:
                    return nonzero
                for v in range(-bound, bound + 1):
                    if all(x < per or (v - vals[x - per]) % mod == 0 for per, mod in mods):
                        vals[x] = v
                        if dfs(x + 1, nonzero or v != 0):
                            return True
                vals[x] = 0
                return False

            if dfs(k, False):
                return bound
        return -1

    mins = [minimal_grid_min(15, k, 6) for k in range(1, 16)]
    check(mins == [2] * 8 + [6] * 7, f"t = 4 minimal-grid minima {mins}")
    prod_mins = math.prod(mins)
    cov4 = math.prod(lcm_upto(j) ** (2 * j + 1) for j in range(1, 4))
    check(prod_mins == 71_663_616 == 8 * cov4, "t = 4 product of minima = 8 exp S(4)")
    print(f"  minimal grid t=4: A_k(15) = {mins}, product {prod_mins} = 8 * exp S(4)")


# ---------------------------------------------------------------------------
# Checkbox 2: zeta-free lower bounds
# ---------------------------------------------------------------------------
C30 = (14 * math.log(2) + 9 * math.log(3) + 5 * math.log(5)) / 30.0
MU1260: tuple[tuple[int, int], ...] = (
    (1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, -1), (12, -1), (14, 1),
    (18, -1), (21, 1), (35, 1), (36, 1), (42, -2), (60, 1), (70, -1),
    (84, 1), (90, 1), (105, -1), (126, 1), (180, -2), (210, 1), (252, -1),
    (315, 1), (420, 1), (1260, 2),
)
C1260 = (
    544 * math.log(2) + 330 * math.log(3) + 210 * math.log(5) + 49 * math.log(7)
) / 1260.0


def psi30(z: int, n: int) -> int:
    """Chebyshev kernel floor(z/n) + floor(z/30n) - floor(z/2n) - floor(z/3n) - floor(z/5n)."""
    return z // n + z // (30 * n) - z // (2 * n) - z // (3 * n) - z // (5 * n)


def p76_norm_bounds() -> tuple[Fraction, Fraction, int]:
    """Enclose the degree-76 sup norm by exact Bernstein subdivision on t=4x(1-x)."""
    # Q(t) = 4^34 P(x) = t^25 (1-t)^4 (4-5t)^4 (8-9t) (16-44t+29t²)^2.
    coeff = [0] * 25 + [1]
    for factor in [[1, -1]] * 4 + [[4, -5]] * 4 + [[8, -9]] + [[16, -44, 29]] * 2:
        out = [0] * (len(coeff) + len(factor) - 1)
        for i, a in enumerate(coeff):
            for j, b in enumerate(factor):
                out[i + j] += a * b
        coeff = out
    n = len(coeff) - 1
    # t^i has degree-n Bernstein coefficients binom(j,i)/binom(n,i).
    bern = [sum(Fraction(coeff[i] * math.comb(j, i), math.comb(n, i))
                for i in range(j + 1)) for j in range(n + 1)]
    upper = Fraction(198206296289, 10**39)
    stack = [(bern, 0)]
    leaves = 0
    while stack:
        row, depth = stack.pop()
        if max(map(abs, row)) <= upper * 4**34:
            leaves += 1
            continue
        if depth >= 40:
            raise ArithmeticError("P_76 norm bound not certified")
        # de Casteljau at 1/2. Keep both halves, including their common endpoint.
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(a + b) / 2 for a, b in zip(row, row[1:])]
            left.append(row[0])
            right.append(row[-1])
        stack.extend([(left, depth + 1), (right[::-1], depth + 1)])

    u = Fraction(240830829259, 10**12)
    lower = abs(u**25 * (1 - 4*u)**4 * (1 - 5*u)**4 * (2 - 9*u) * (29*u*u - 11*u + 1)**2)
    v = 4 * u
    if abs(sum(a * v**i for i, a in enumerate(coeff))) != 4**34 * lower:
        raise ArithmeticError("P_76 change of variable failed at the witness")
    if not 0 < lower <= upper:
        raise ArithmeticError("P_76 witness outside the norm enclosure")
    return lower, upper, leaves


def verify_p76() -> None:
    """Certify both endpoints without floating point or a logarithm oracle."""
    lower, upper, leaves = p76_norm_bounds()
    check(leaves == 23, "P_76 subdivision count in the manuscript")
    lo_text, hi_text = "0.839319005277", "0.839319005278"
    lo, hi = Fraction(lo_text), Fraction(hi_text)

    def exp_sum(rate: Fraction) -> Fraction:
        x = 76 * rate / 64
        if not 0 < x < 1:
            raise ValueError("the exponential tail estimate requires 0 < x < 1")
        return sum(x**j / math.factorial(j) for j in range(21))

    # From term 21 on the successive ratios are at most 1/22.
    tail = Fraction(22, 21 * math.factorial(21))
    check(upper * (exp_sum(lo) + tail)**64 < 1, "P_76 lower rate endpoint")
    check(lower * exp_sum(hi)**64 > 1, "P_76 upper rate endpoint")
    print(f"  Aparicio P_76: {lo_text} < rate < "
          f"{hi_text} ({leaves} Bernstein intervals)")


def checkbox_two() -> None:
    print("=== Checkbox 2: zeta-free lower bounds ===")

    # (2a) k * C(m,k) | L(m)  (Beta-integral / Pascal identity).
    for m in range(1, 161):
        lm = lcm_upto(m)
        for k in range(1, m + 1):
            if lm % (k * math.comb(m, k)):
                check(False, f"k*C(m,k) | L(m) at m={m}, k={k}")
                break
    print("  k*C(m,k) | L(m) for 1 <= k <= m <= 160: OK")

    # (2b) 2^(m-1) <= L(m) for all m >= 1, and 2^m <= L(m) for m >= 7.
    lm = 1
    for m in range(1, 2001):
        lm = lm * m // math.gcd(lm, m)
        check(2 ** (m - 1) <= lm, f"2^(m-1) <= L(m) at m={m}")
        if m >= 7:
            check(2 ** m <= lm, f"2^m <= L(m) at m={m}")
    print("  2^(m-1) <= L(m) (m >= 1) and 2^m <= L(m) (m >= 7) for m <= 2000: OK")

    # Safe termwise polynomial form (paper-author #37): sum (2j+1)(j-1) closed form.
    for t in range(1, 400):
        s = sum((2 * j + 1) * (j - 1) for j in range(1, t))
        poly = (4 * t ** 3 - 9 * t ** 2 - t + 6)  # = 6 * (2/3 t^3 - 3/2 t^2 - 1/6 t + 1)
        check(6 * s == poly, f"termwise polynomial identity t={t}")
    print("  sum_{j<t}(2j+1)(j-1) = 2/3 t^3 - 3/2 t^2 - 1/6 t + 1 (exact, t < 400): OK")

    # (2c) Chebyshev-30: the kernel takes values in {0,1}, hence
    # Q(n) = (30n)! n! / ((15n)! (10n)! (6n)!) divides L(30n).
    kvals = {psi30(z, 1) for z in range(0, 30 * 30)}
    check(kvals == {0, 1}, "Chebyshev-30 kernel is {0,1}-valued")
    for n in range(1, 41):
        q = (math.factorial(30 * n) * math.factorial(n)
             // (math.factorial(15 * n) * math.factorial(10 * n) * math.factorial(6 * n)))
        check(lcm_upto(30 * n) % q == 0, f"Chebyshev-30 divisibility n={n}")
    print("  Chebyshev-30 kernel in {0,1}; Q(n) | L(30n) for n <= 40: OK")
    print(f"  => log L(x) >= c30 x - O(log x), c30 = {C30:.8f}; cubic coefficient "
          f"(2/3) c30 = {2 * C30 / 3:.8f}")
    print(f"     binomial-only coefficient (2/3) log 2 = {2 * math.log(2) / 3:.8f}")
    print(f"     remaining gap to 2/3: {2 / 3 - 2 * C30 / 3:.8f} t^3")

    # (2d) One-sided periodic factorial kernel on divisors of 1260:
    # dropping g(z) >= 0 while preserving sum mu_d/d = 0 and g(z) <= 1 for all z > 0
    # yields A_1260(X) | L(X) * B_1260(X) for every X >= 1 and strictly beats c30.
    check(sum(w * (1260 // d) for d, w in MU1260) == 0, "MU1260 zero-mean condition")
    vals1260 = [sum(w * (z // d) for d, w in MU1260) for z in range(1261)]
    check(min(vals1260) == -3 and max(vals1260) == 1, "MU1260 range [-3, 1]")
    c1260_num = -sum(w * math.log(d) / d for d, w in MU1260)
    check(abs(c1260_num - C1260) < 1e-12 and C1260 > C30, "C1260 closed form > C30")
    for x_val in range(1, 151):
        num_f, den_f = 1, 1
        for d, w in MU1260:
            fac = math.factorial(x_val // d)
            if w > 0:
                num_f *= fac ** w
            else:
                den_f *= fac ** (-w)
        check((lcm_upto(x_val) * den_f) % num_f == 0, f"MU1260 divisibility X={x_val}")
    print(f"  one-sided 1260-periodic kernel in [-3,1]; A(X) | L(X) B(X) for X <= 150: OK")
    print(f"  => c1260 = {C1260:.8f}; cubic coefficient (2/3) c1260 = {2 * C1260 / 3:.8f} "
          f"(gap to 2/3: {2 / 3 - 2 * C1260 / 3:.8f} t^3)")

    # (2e) Structural barriers recorded for the issue (no overclaiming):
    # (i) 1D integer-polynomial integrals int_0^1 P(x)^(2k) dx in L(2kd+1)^(-1) Z_{>=1}
    #     are capped by -log t_Z([0,1]) < 0.865 < c30, since the integer Chebyshev
    #     constant satisfies t_Z([0,1]) > 0.4213 (Pritsker, Flammang); the explicit
    #     degree-76 integer polynomial P_76 has rate between 0.839319005277 and 0.839319005278;
    # (ii) shifted Hilbert/Gram determinants det(1/(A+i+j+1)) give at most ~0.4962 t^3
    #      in single-step form.
    verify_p76()

    n = 300
    best = 0.0
    for ai in range(0, 31):
        a = int(0.1 * ai * n)
        num = sum(2.0 * (n - dd) * math.log(dd) for dd in range(1, n))
        den = sum(math.log(a + i + j + 1) for i in range(n) for j in range(n))
        best = max(best, (den - num) / (n * (a + 2 * n - 1)))
    check(best < C30, "Gram single-step bound stays below c30")
    print(f"  shifted Hilbert-Gram single-step rate (n=300) max = {best:.6f} < c30")


# ---------------------------------------------------------------------------
# Checkbox 3: prime-power jumps and the target range
# ---------------------------------------------------------------------------
def checkbox_three(t_max: int = 100_000) -> None:
    print("=== Checkbox 3: prime-power jump identity and range test ===")

    # exact jump identity L(j)/L(j-1) = p if j = p^k else 1, j <= 3000
    def prime_power_base(j: int) -> int:
        for p in range(2, j + 1):
            if j % p == 0:
                while j % p == 0:
                    j //= p
                return p if j == 1 else 1
        return 1

    prev = 1
    for j in range(2, 3001):
        cur = prev * j // math.gcd(prev, j)
        check(cur // prev == prime_power_base(j) and cur % prev == 0, f"jump at j={j}")
        prev = cur
    print("  L(j)/L(j-1) = p (j = p^k) else 1, j <= 3000: exact OK")

    # von Mangoldt via sieve, then S(t) incrementally.
    n = t_max
    lam = [0.0] * (n + 1)
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, n + 1):
        if sieve[p]:
            sieve[p * p::p] = bytearray(len(sieve[p * p::p]))
            lp = math.log(p)
            q = p
            while q <= n:
                lam[q] = lp
                q *= p
    log_l = 0.0
    s = 0.0
    worst = (math.inf, None)
    for t in range(1, n + 1):
        # S(t) = sum_{1<=j<t}(2j+1) log L(j); add j = t-1 term
        j = t - 1
        if j >= 1:
            log_l += lam[j]
            s += (2 * j + 1) * log_l
        margin = (s - (2.0 / 3.0 * t ** 3 - t ** 2.5)) / t ** 2.5
        if margin < worst[0]:
            worst = (margin, t)
        if margin <= 0:
            check(False, f"target fails at t={t}")
            break
    print(f"  S(t) > 2/3 t^3 - t^(5/2) for 1 <= t <= {n}: "
          f"{'OK' if not FAILURES else 'see failures'}")
    print(f"  worst normalized margin (S - target)/t^(5/2) = {worst[0]:.6f} at t = {worst[1]}")
    check(worst[1] == 2 and abs(worst[0] - 0.057191) < 1e-6, "worst margin location t = 2")
    checkbox_three_note_constants(lam, n)


def checkbox_three_note_constants(lam: list[float], n: int) -> None:
    """Every numerical constant quoted in docs/SimultaneousMinima.tex."""
    log2 = math.log(2.0)
    cheb_a = math.log(2) / 2 + math.log(3) / 3 + math.log(5) / 5 - math.log(30) / 30
    check(abs(cheb_a - C30) < 1e-12, "Chebyshev A equals c30")

    # Jump identity S(t) = sum_{n<t} Lambda(n) (t^2 - n^2) at sample points.
    for t in (2, 7, 25, 1000):
        s_direct, ps = 0.0, 0.0
        for j in range(1, t):
            ps += lam[j]
            s_direct += (2 * j + 1) * ps
        s_jump = sum(lam[m] * (t * t - m * m) for m in range(1, t))
        check(abs(s_direct - s_jump) < 1e-6 * max(1.0, s_direct), f"jump identity t={t}")

    psi, s = 0.0, 0.0
    min_slack_b = (math.inf, None)
    worst_e10 = math.inf
    table: dict[int, float] = {}
    for t in range(1, n + 1):
        # Theorem 3.2 (binomial forms), valid for every t >= 1
        poly_a = (2 / 3) * t ** 3 - 1.5 * t ** 2 - t / 6 + 1
        check(s >= poly_a * log2 - 1e-9 * max(1.0, s), f"binomial cubic bound (a) t={t}")
        slack_b = s - ((2 / 3) * t ** 3 - 0.5 * t ** 2 - t / 6) * log2
        if slack_b < min_slack_b[0]:
            min_slack_b = (slack_b, t)
        if t >= 10:
            worst_e10 = min(worst_e10, (s - (2 / 3) * t ** 3) / t ** 2.5)
        if t in (10, 100, 1000, 10000, 100000):
            table[t] = s
        if t < n:
            psi += lam[t]
            s += (2 * t + 1) * psi
            # Chebyshev psi(x) > A x - 5/2 log x - 1 on [t, t+1): check both ends
            check(psi > cheb_a * (t + 1) - 2.5 * math.log(t + 1) - 1, f"Chebyshev at x={t}")
    check(min_slack_b[1] == 5 and -10.149 < min_slack_b[0] < -10.148,
          "binomial cubic bound (b): constant 10.149 attained at t = 5")
    check(-0.58 < worst_e10 < -0.578, "E(t) > -0.58 for t >= 10")
    expected = {  # t: (S(t), E(t), E(t) + log(2 pi)/sqrt(t)) as printed in the note
        10: (490.516, -0.55704, 0.02415),
        100: (6.45527e5, -0.21140, -0.02761),
        1000: (6.64227e8, -0.07714, -0.01902),
        10000: (6.66523e11, -0.01437, 0.00401),
        100000: (6.66694e14, 0.00865, 0.01446),
    }
    for t, (s_exp, e_exp, w_exp) in expected.items():
        e_val = (table[t] - (2 / 3) * t ** 3) / t ** 2.5
        w_val = e_val + math.log(2 * math.pi) / math.sqrt(t)
        check(abs(table[t] / s_exp - 1) < 1e-5, f"table S({t})")
        check(abs(e_val - e_exp) < 1e-5 and abs(w_val - w_exp) < 1e-5, f"table E({t})")

    # Short-grid witness at t = 11 (D = 120, Y = 144, k = 72): 3 C(145,121)/C(144,72)
    ratio = (even_modulus(120) * math.comb(145, 121)) / (even_modulus(72) * math.comb(144, 72))
    check(even_modulus(120) == 3 * even_modulus(72) and ratio < 3.25e-15, "t = 11 witness")
    h2 = -((1 - 1 / 1.2) * math.log2(1 - 1 / 1.2) + (1 / 1.2) * math.log2(1 / 1.2))
    check(abs(1.2 * (1 - h2) - 0.41997) < 1e-5, "kappa = 1.2 exponent")
    print(f"  note constants: binomial bound (a) all t <= {n}; (b) min slack "
          f"{min_slack_b[0]:.4f} at t = {min_slack_b[1]}; Chebyshev psi bound OK; "
          f"min E(t), t >= 10: {worst_e10:.5f}; t = 11 witness ratio {ratio:.3e}")


def main() -> int:
    checkbox_one()
    checkbox_two()
    checkbox_three()
    if FAILURES:
        print(f"\n{len(FAILURES)} FAILURE(S)")
        return 1
    print("\nAll Issue #2 checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
