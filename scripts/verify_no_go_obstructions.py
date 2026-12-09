#!/usr/bin/env python3
"""Executable checks for NoGoObstructions.lean and GateFourObstructions.lean (Issue #306).

1. Leibniz and Buium: additive maps have zero Wronskian; delta_2(n) = -(d/dq [n]_q)|_{q=1};
   2 W_{delta_2}(a, c) = abc on coprime triples; p W_{delta_p}(a, c) = ac(c^(p-1) - a^(p-1));
   odd-prime valuations of W_{delta_2} equal those of abc; the exponent of delta_p is p - 1.
2. Degree barrier: binom(x + p, k) = binom(x, k) (mod p) for k < p, Newton polynomials of
   degree < p are p-periodic modulo p, and delta_p(x + p) = delta_p(x) + 1 (mod p).
3. Jet lattice: the Wronskian image of {A | u, C | v, B | v - u} is exactly ABC Z and the
   kernel is the line t (a, c); abc | c P(a) - a P(c) for integer P with P(0) = 0.
4. Gate 4: the Eisenstein valuation arithmetic, the unit identity and archimedean bound at
   every complex root of T^e + pT + p (e >= 2p), and the sextic data at t = -6/5 modulo 17.
5. Exact (== 1) `#print axioms` coverage of every theorem and lemma in both modules.
"""

from __future__ import annotations

import cmath
import math
import pathlib
import random
import re
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODULES = [
    ROOT / "ArithmeticJets" / "NoGoObstructions.lean",
    ROOT / "ArithmeticJets" / "GateFourObstructions.lean",
]
AUDIT_FILE = ROOT / "scripts" / "AuditAxioms.lean"


def fail(msg: str) -> None:
    print(f"FAIL: {msg}")
    sys.exit(1)


def buium(p: int, x: int) -> int:
    num = x - x ** p
    assert num % p == 0
    return num // p


def wronskian(D, a: int, c: int) -> int:
    return c * D(a) - a * D(c)


def vp(p: int, n: int) -> int:
    n = abs(n)
    if n == 0:
        return 10 ** 9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def coprime_triples(limit: int):
    for c in range(2, limit + 1):
        for a in range(1, c):
            if math.gcd(a, c) == 1:
                yield a, c - a, c


def check_leibniz_and_buium() -> None:
    for t in range(-5, 6):
        for a, b, c in coprime_triples(40):
            if wronskian(lambda x: t * x, a, c) != 0:
                fail("additive map with nonzero Wronskian")
    for n in range(0, 300):
        qderiv = sum(range(n))  # d/dq (1 + q + ... + q^(n-1)) at q = 1
        if buium(2, n) != -qderiv:
            fail(f"delta_2({n}) != -(d/dq [n]_q)|_(q=1)")
    count = 0
    for a, b, c in coprime_triples(300):
        w = wronskian(lambda x: buium(2, x), a, c)
        if 2 * w != a * b * c:
            fail(f"2 W != abc at {(a, b, c)}")
        for q in (3, 5, 7, 11, 13):
            if vp(q, w) != vp(q, a * b * c):
                fail(f"odd-prime pole at {q} for {(a, b, c)}")
        count += 1
    for p in (2, 3, 5, 7, 11):
        for a, b, c in coprime_triples(60):
            w = wronskian(lambda x: buium(p, x), a, c)
            if p * w != a * c * (c ** (p - 1) - a ** (p - 1)):
                fail(f"p W_p identity at p={p}, {(a, b, c)}")
            if not (0 <= w <= a * c ** p):
                fail(f"height bound with exponent p - 1 fails at p={p}, {(a, b, c)}")
        for c in range(2, 200):
            w = wronskian(lambda x: buium(p, x), 1, c)
            if 2 * p * w < c ** p:
                fail(f"lower bound W(1, c) >= c^p / (2p) fails at p={p}, c={c}")
    print(f"OK: Leibniz/Buium identities on {count} coprime triples (c <= 300).")


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def check_degree_barrier() -> None:
    primes = [2, 3, 5, 7, 11, 13]
    for p in primes:
        for k in range(p):
            for x in range(0, 150):
                if (choose(x + p, k) - choose(x, k)) % p:
                    fail(f"Lucas shift fails at p={p}, k={k}, x={x}")
        for x in range(0, 60):
            if (choose(x + p, p) - choose(x, p) - 1) % p:
                fail(f"binom(x, p) is not defective at p={p}, x={x}")
        rng = random.Random(p)
        for _ in range(30):
            coeffs = [rng.randint(-50, 50) for _ in range(p)]

            def newton(x: int) -> int:
                return sum(cj * choose(x, j) for j, cj in enumerate(coeffs))

            for x in range(0, 80):
                if (newton(x + p) - newton(x)) % p:
                    fail(f"degree < p Newton polynomial not p-periodic at p={p}")
        for x in range(-80, 80):
            if (buium(p, x + p) - buium(p, x) - 1) % p:
                fail(f"Buium defect fails at p={p}, x={x}")
            if (buium(p, x + p * p) - buium(p, x)) % p:
                fail(f"delta_p is not p^2-periodic modulo p at p={p}, x={x}")
    print("OK: Lucas shift, Newton periodicity and the Buium defect delta_p(x + p) = delta_p(x) + 1.")


def check_jet_lattice() -> None:
    rng = random.Random(306)
    checked = 0
    for a, b, c in coprime_triples(40):
        divs = lambda n: [d for d in range(1, n + 1) if n % d == 0]
        A = rng.choice(divs(a))
        B = rng.choice(divs(b))
        C = rng.choice(divs(c))
        N = A * B * C
        kernel = []
        box = 3 * max(a, c)
        for u in range(-(box // A) * A, box + 1, A):
            for v in range(-(box // C) * C, box + 1, C):
                if (v - u) % B:
                    continue
                w = c * u - a * v
                if w % N:
                    fail(f"lattice Wronskian not divisible by ABC at {(a, b, c)}")
                if w == 0:
                    kernel.append((u, v))
        s_, t_ = pow(a, -1, c) if c > 1 else 0, 0
        t_ = (1 - s_ * a) // c  # s_ a + t_ c = 1
        u0, v0 = N * t_, -N * s_
        if u0 % A or v0 % C or (v0 - u0) % B or c * u0 - a * v0 != N:
            fail(f"ABC not attained by the Bezout witness at {(a, b, c)}")
        for u, v in kernel:
            if u % a or v != (u // a) * c:
                fail(f"kernel point off the line t(a, c) at {(a, b, c)}")
        checked += 1
    for _ in range(200):
        deg = rng.randint(1, 6)
        P = [0] + [rng.randint(-20, 20) for _ in range(deg)]
        ev = lambda x: sum(ci * x ** i for i, ci in enumerate(P))
        for a, b, c in coprime_triples(30):
            if (c * ev(a) - a * ev(c)) % (a * b * c):
                fail("abc does not divide a polynomial-jet Wronskian")
    print(f"OK: exact Wronskian image ABC Z and kernel line on {checked} triples; polynomial jets.")


def poly_roots(coeffs: list[complex]) -> list[complex]:
    """Durand-Kerner roots of a monic polynomial given by coefficients low -> high."""
    n = len(coeffs) - 1
    roots = [cmath.exp(2j * math.pi * k / n + 0.4j) * 1.3 for k in range(n)]
    f = lambda z: sum(ci * z ** i for i, ci in enumerate(coeffs))
    for _ in range(2000):
        new = []
        for i, r in enumerate(roots):
            den = 1
            for j, s in enumerate(roots):
                if i != j:
                    den *= r - s
            new.append(r - f(r) / den)
        roots = new
    return roots


def check_gate_four() -> None:
    # Eisenstein place arithmetic: w(e alpha^(e-1)) = e r + e - 1 > e = w(p), and
    # e t >= (r - 1) e - 1 with e >= 2 forces t >= r - 1.
    for p in (2, 3, 5, 7):
        for r in range(1, 6):
            e = p ** r
            if not e * r + e - 1 > e:
                fail("different valuation comparison")
            for t in range(-20, 20):
                if e * t >= (r - 1) * e - 1 and t < r - 1:
                    fail("integer step of the valuation bound")
    # Unit identity and archimedean bound at every complex root.
    for p, e in ((2, 4), (2, 6), (3, 6), (3, 9), (5, 10), (2, 8)):
        coeffs = [p, p] + [0] * (e - 2) + [1]
        lam = 1.0
        for alpha in poly_roots(coeffs):
            if abs(alpha ** e + p * (1 + alpha)) > 1e-8:
                fail(f"root finder failed for {(p, e)}")
            u = 1 + alpha
            z = 1 + (e - 1) * u
            lu = alpha * lam / z
            fprime = e * alpha ** (e - 1) + p
            if abs(lu * fprime + p * lam) > 1e-7:
                fail(f"unit identity l(u) f'(alpha) = -p lambda fails for {(p, e)}")
            if abs(z) < 0.5 - 1e-12 or abs(lu) > 3 * abs(lam) + 1e-12:
                fail(f"archimedean bound fails for {(p, e)}")
    # Sextic data.
    t = Fraction(-6, 5)
    if t ** 6 + 3 * t + 3 != Fraction(129 * 17 ** 2, 5 ** 6):
        fail("f(-6/5)")
    if 6 * t ** 5 + 3 != Fraction(-129 * 17 ** 2, 5 ** 5):
        fail("f'(-6/5)")
    G = [129, -10965, 486000, -9180000, 97537500, -552712500, 1305015625]
    H = [7, -645, 28588, -540000, 5737500, -32512500, 76765625]
    R = [-129, 0, -324000, 4590000, -32512500, 92118750]
    rng = random.Random(17)
    for _ in range(50):
        Y = rng.randint(-10 ** 6, 10 ** 6)
        ev = lambda cs: sum(ci * Y ** i for i, ci in enumerate(cs))
        lin = -6 + 85 * Y
        if lin ** 6 + 3 * 5 ** 5 * lin + 3 * 5 ** 6 != 17 ** 2 * ev(G):
            fail("scaled sextic identity")
        if ev(G) != 2 * (5 + 2 * Y * Y) + 17 * ev(H):
            fail("reduction G = 2(5 + 2Y^2) mod 17")
        if 6 * lin ** 5 + 3 * 5 ** 5 != 17 * (194400 * Y + 17 * ev(R)):
            fail("derivative identity")
    if any((5 + 2 * y * y) % 17 == 0 for y in range(17)):
        fail("5 + 2Y^2 has a root mod 17")
    if pow(6, 8, 17) != 16 or 194400 % 17 == 0:
        fail("Euler criterion or unit coefficient at 17")
    print("OK: Gate 4 Eisenstein arithmetic, unit identity, archimedean bound, sextic data at 17.")


def declarations(path: pathlib.Path) -> list[str]:
    names: list[str] = []
    stack: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r"^end\s+(\S+)", line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
            continue
        m = re.match(r"^(?:protected\s+)?(?:theorem|lemma)\s+(\S+)", line)
        if m:
            names.append(".".join(stack + [m.group(1)]))
    return names


def check_audit() -> None:
    audit = AUDIT_FILE.read_text(encoding="utf-8")
    total = 0
    for module in MODULES:
        names = declarations(module)
        if not names:
            fail(f"no declarations found in {module.name}")
        for name in names:
            hits = len(re.findall(rf"^#print axioms {re.escape(name)}\s*$", audit, re.M))
            if hits != 1:
                fail(f"{name} appears {hits} times in AuditAxioms.lean")
        total += len(names)
    print(f"OK: {total} propositions audited exactly once in scripts/AuditAxioms.lean.")


def main() -> int:
    check_leibniz_and_buium()
    check_degree_barrier()
    check_jet_lattice()
    check_gate_four()
    check_audit()
    print("OK: all NoGoObstructions and GateFourObstructions checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
