# scripts/verify_smoothed_lcm.py
"""Exact replay of signed quadratic LCM kernels, using integers and rational logs."""

from fractions import Fraction as F
from math import lcm
from pathlib import Path

SMALL = [1200, -600, -400, 0, -240, 147, -87, -34, 0, 43, -6, -15, -51, 15, 57, -29]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def log_bounds(n: int) -> tuple[F, F]:
    """Enclose log n by reducing to 1 <= u <= 2 and expanding 2 atanh z."""
    def reduced(a: int, b: int) -> tuple[F, F]:
        z = F(a - b, a + b)
        term = 2 * z
        lo = F(0)
        for k in range(1, 32, 2):
            lo += term / k
            term *= z * z
        return lo, lo + term / (33 * (1 - z * z))

    k = n.bit_length() - 1
    lo, hi = reduced(n, 1 << k)
    l2, h2 = reduced(2, 1)
    # Round outwards to keep the sum of hundreds of rationals inexpensive.
    s = 10**15
    return F((lo + k * l2) * s // 1, s), F(-(-(hi + k * h2) * s // 1), s)


def check_kernel(z: list[int], q: int, cubic: F, loss: F, left: int, right: int) -> None:
    """Prove S(t) >= cubic*t^3 - loss*t^2 for t >= len(z), then test an interval."""
    require(q > 0 and sum(z) == 0, "denominator or reciprocal moment")
    a = [d * v for d, v in enumerate(z, 1)]
    margin = 2 * q + sum(a)
    require(margin > 0, "tail needs a positive quadratic margin")
    mass = sum(d * abs(v) for d, v in enumerate(a, 1))
    # (sum |a_d| d / 6 + Q) <= (Q + sum a_d / 2) N.
    N = max(len(a), -(-(mass + 6 * q) // (3 * margin)))
    jumps = [0] * N
    for d, v in enumerate(a, 1):
        if v:
            for j in range(d, N, d):
                jumps[j] += v
    total = squares = 0
    for n in range(1, N):
        total += jumps[n]
        squares += jumps[n] * n * n
        require(total * n * n - squares <= q * (n * n - 1), f"ramp at {n}")

    lower = F(0)
    for d, v in enumerate(z, 1):
        lo, hi = log_bounds(d)
        lower -= v * (hi if v > 0 else lo)
    require(2 * lower >= 3 * q * cubic, "cubic coefficient")
    require(3 * sum(map(abs, a)) - 15 * sum(a) <= 16 * q * loss, "quadratic loss")
    require(len(z) <= left <= right, "the integral comparison requires t >= d")
    # t - ((2/3 - cubic)t + loss)^2 is concave, so its minimum is at an endpoint.
    for t in (left, right):
        require(((F(2, 3) - cubic) * t + loss)**2 < t, f"strict margin at {t}")
    print(f"  D={len(z)}, tail from {N}, A >= {cubic}, B <= {loss}, strict on [{left},{right}]")


def verify_smoothed_lcm() -> None:
    print("[Issue #2] Signed quadratic ramps")
    check_kernel(SMALL, 1200, F(33, 50), F(1301, 400), 16, 21513)
    # Each block gives Q followed by z_1,...,z_D, with a_d = d * z_d.
    data = Path(__file__).with_name("smoothed_lcm.txt").read_text().strip().split("\n\n")
    bridge, large = (list(map(int, row.split())) for row in data)
    require(len(bridge) == 61 and len(large) == 881, "coefficient count")
    check_kernel(bridge[1:], bridge[0], F("0.66366"), F(10), 200, 100000)
    check_kernel(large[1:], large[0], F("0.666029"), F(187), 50000, 1825000)
    # The kernel is inadmissible for the older unsmoothed step-function test.
    require(sum(d * v * (7 // d) for d, v in enumerate(SMALL, 1)) == 1473, "overshoot")
    require((F(21514, 150) + F(1301, 400))**2 >= 21514, "rounded cutoff")
    # Independent small-scale check of the actual weighted LCM using integer LCMs.
    L = 1
    S = F(0)
    for t in range(1, 129):
        if t >= 16:
            require(S >= F(33, 50) * t**3 - F(1301, 400) * t**2, f"LCM at {t}")
        L = lcm(L, t)
        S += (2 * t + 1) * log_bounds(L)[0]


if __name__ == "__main__":
    verify_smoothed_lcm()
