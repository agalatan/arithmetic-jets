# scripts/verify_kernel_deficit.py
"""Exact finite replays of the positive slack series and Möbius rigidity."""

from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from verify_smoothed_lcm import SMALL, log_bounds, require


def mobius(n: int) -> int:
    result = 1
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            result = -result
    return -result if n > 1 else result


def prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ramp_sum(d: int, n: int) -> int:
    k = n // d
    return k * n**2 - d**2 * (k * (k + 1) * (2 * k + 1) // 6)


def replay(q: int, z: list[int], limit: int) -> None:
    require(sum(z) == 0 and q > 0, "normalization")
    a = {d: F(d * v, q) for d, v in enumerate(z, 1) if v}
    # Enclose the deficit from below. Signed factors reverse the log endpoint.
    deficit = F(2, 3)
    for d, v in a.items():
        lo, hi = log_bounds(d)
        deficit += F(2, 3) * v / d * (lo if v > 0 else hi)
    require(deficit >= F(8, 2835 * len(a)**2), "cardinality bound")
    h = [F(0)] * (limit + 2)
    e = [F(0)] * (limit + 2)
    for n in range(1, limit + 2):
        h[n] = n*n - 1 - sum(v * ramp_sum(d, n) for d, v in a.items() if d <= n)
        require(h[n] >= 0, f"negative slack at {n}")
        if n >= 2:
            e[n] = 4 * h[n] / ((n*n - 1) * (4*n*n - 1))

    # Compute the same finite mass by summing single ramps and by adding cells.
    m = F(0)
    for n in range(1, limit):
        m += F(3*n + 1, 3*n**3 * (n+1) * (2*n+1)) * h[n]
        m += F(3*n + 2, 3*n * (n+1)**3 * (2*n+1)) * h[n+1]

    def basic(k: int) -> F:
        return F(2, 3*k) - F(1, limit) + F(k*k, 3*limit**3)

    direct = basic(1) - sum(v * sum(basic(k) for k in range(d, limit+1, d))
                            for d, v in a.items())
    endpoint = F(3*limit+1, 3*limit**3 * (limit+1) * (2*limit+1)) * h[limit]
    require(direct == m == sum(e[:limit+1]) - endpoint, "finite mass or endpoint")
    require(sum(e) <= deficit, "partial sum exceeds log enclosure")

    variation = distance = prime_cost = F(0)
    for n in range(1, limit+1):
        div = sum((v for d, v in a.items() if n % d == 0), F(0)) - int(n == 1)
        local = (F(n*n-1, n*n) * e[n]
                 - F((n-2)*(2*n-3), 4*n*n) * e[n-1]
                 - F((n+2)*(2*n+3), 4*n*n) * e[n+1])
        require(local == div / n**3, f"three-knot identity at {n}")
        variation += abs(local)
        distance += F(abs(a.get(n, 0) - mobius(n)), n**3)
        if n >= 3 and prime(n):
            prime_cost += F(max(0, 1 + a.get(n, 0)), n * (n*n-1))
    require(prime_cost <= deficit, "prime contribution")
    require(variation <= F(21, 4) * deficit, "divisor variation")
    require(distance <= F(5, 4) * variation, "Möbius inversion")
    require(distance <= F(105, 16) * deficit, "rigidity")


def verify_kernel_deficit() -> None:
    # Include both signs of the first coefficient and the exceptional knot at one.
    for q, z in [(1, [1, -1]), (2, [1, -1]), (1, [-1, 1]), (1200, SMALL)]:
        replay(q, z, 192)
    data = Path(__file__).with_name("smoothed_lcm.txt").read_text().strip()
    for block in data.split("\n\n"):
        q, *z = map(int, block.split())
        replay(q, z, 1024)
    count = 0
    for n in range(1, 4097):
        count += abs(mobius(n))
        require(2 * count >= n, f"squarefree density through {n}")
    for m in (256, 512, 1024):
        ps = [p for p in range(m + 1, 8*m + 1) if prime(p)]
        require(sum(log_bounds(p)[0] for p in ps) >= m, "prime log mass")
        require(len(ps) * log_bounds(8*m)[0] >= m, "prime count")
    print("[#160] Exact mass, divisor variation, prime costs and Möbius bounds passed.")


if __name__ == "__main__":
    verify_kernel_deficit()
