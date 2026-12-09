# scripts/verify_real_spectrum.py
"""Exact quadratic-field replay of the real-spectrum projections and nonzero products."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import prod


@dataclass(frozen=True)
class Q5:
    """a + b * phi in Q(sqrt(5)), where phi^2 = phi + 1."""

    a: int | Fraction
    b: int | Fraction = 0

    def __add__(self, y):
        return Q5(self.a + y.a, self.b + y.b)

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        return Q5(self.a * y.a + self.b * y.b, self.a * y.b + self.b * (y.a + y.b))

    def __truediv__(self, y):
        conjugate = Q5(y.a + y.b, -y.b)
        norm = (y * conjugate).a
        z = self * conjugate
        return Q5(Fraction(z.a, norm), Fraction(z.b, norm))

    def integer(self):
        assert self.b == 0 and self.a == int(self.a)
        return int(self.a)


ZERO, ONE, PHI = Q5(0), Q5(1), Q5(0, 1)


def characteristic(values):
    """Multiply X-v in ascending coefficient order and check the trailing coefficient."""
    coeffs = [ONE]
    for v in values:
        coeffs = [x - y * v for x, y in zip([ZERO] + coeffs, coeffs + [ZERO])]
    result = [c.integer() for c in coeffs]
    nonzero = [v for v in values if v != ZERO]
    trailing = next(c for c in result if c)
    assert trailing == (-1)**len(nonzero) * prod(nonzero, start=ONE).integer()
    assert abs(trailing) >= 1
    return result


def evaluate(coeffs, x):
    value = ZERO
    for c in reversed(coeffs):
        value = value * x + Q5(c)
    return value


def verify_real_spectrum():
    pair = [PHI, ONE - PHI]
    both = pair + [-x for x in pair]
    cases = vanished = inactive = cancellations = 0
    for roots in (pair, both, both + [Q5(2)], both + [Q5(2), Q5(-2)]):
        k = len(roots)
        chi = characteristic(roots)
        assert chi[0] and len(set(roots)) == k
        squares = [x * x for x in roots]
        characteristic([s - t for s in squares for t in squares])
        derivative = [j * chi[j] for j in range(1, k + 1)]
        den = {x: evaluate(derivative, x) for x in roots}
        assert ZERO not in den.values()
        characteristic(list(den.values()))

        initials = (
            [0] * k,
            [1] + [0] * (k - 1),
            [0, 1] + [0] * (k - 2),
            [(-1)**j * (j + 1) for j in range(k)],
            [2**j for j in range(k)],
        )
        for init in initials:
            cases += 1
            u = list(init)
            for _ in range(30):
                u.append(-sum(c * y for c, y in zip(chi[:-1], u[-k:])))
            # N is the moment functional T^i -> u_i on (chi(T)-chi(X)) / (T-X).
            num = [sum(chi[j] * init[j - 1 - i] for j in range(i + 1, k + 1)) for i in range(k)]
            characteristic([evaluate(num, x) for x in roots])
            for r in (0, 1):
                parity = [0] * r + num
                p = {x: evaluate(parity, x) for x in roots}
                cross = {
                    x: p[x] * evaluate(derivative, -x) + evaluate(parity, -x) * den[x]
                    for x in roots
                }
                characteristic(list(p.values()))
                characteristic(list(cross.values()))
                grouped = {}
                for x in roots:
                    if -x in den:
                        amp = cross[x] / (den[x] * den[-x])
                        assert amp == p[x] / den[x] + p[-x] / den[-x]
                        cancellations += amp == ZERO and p[x] != ZERO
                    else:
                        amp = p[x] / den[x]
                    old = grouped.setdefault(x * x, amp)
                    assert old == amp
                inactive += sum(v == ZERO for v in grouped.values())
                vanished += all(v == ZERO for v in grouped.values()) and any(init)
                for sample in u[r::2]:
                    assert sum(grouped.values(), ZERO) == Q5(sample)
                    grouped = {s: s * v for s, v in grouped.items()}

    assert vanished and inactive and cancellations
    print(f"Real spectra: {cases} quadratic-field recurrences, "
          f"{vanished} vanishing parities of nonzero sequences, "
          f"{inactive} inactive squared bases")


if __name__ == "__main__":
    verify_real_spectrum()
