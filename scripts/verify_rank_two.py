# scripts/verify_rank_two.py
"""Exact integer checks for the rank-two sign threshold and its exclusions."""

from itertools import product


def sign(n):
    return (n > 0) - (n < 0)


def surd_sign(u, v, delta):
    """Sign of u + v sqrt(delta) for positive delta, including exact cancellation."""
    if v < 0:
        return -surd_sign(-u, -v, delta)
    if u >= 0:
        return sign(u + v)
    return sign(v * v * delta - u * u)


def terms(s, p, x0, x1, count):
    x = [x0, x1]
    while len(x) < count:
        x.append(s * x[-1] - p * x[-2])
    return x


def verify_rank_two():
    counts = {"real": 0, "repeated": 0, "conjugate": 0}
    samples = 8
    for s, p, x0, x1 in product(range(-4, 5), range(-4, 5), range(-2, 3), range(-2, 3)):
        if not p or not s:
            continue  # Zero root or opposite roots.
        delta = s * s - 4 * p
        if delta < 0 and s * s % p == 0:
            continue  # The root ratio has integral trace s²/p - 2, hence finite order.
        x = terms(s, p, x0, x1, 4)
        if x0 * x[2] == x1 * x1:
            continue  # Rank below two.
        start = 2 * max(map(abs, x)) + 2
        x = terms(s, p, x0, x1, start + samples)
        if delta > 0:
            kind = "real"
            # a = (s + e sqrt(delta))/2 has larger modulus. Its amplitude times
            # 2 sqrt(delta) is e (2 x1 - s x0) + x0 sqrt(delta).
            e = sign(s)
            amplitude = surd_sign(e * (2 * x1 - s * x0), x0, delta)
        elif delta == 0:
            kind = "repeated"
            a = s // 2
        else:
            kind = "conjugate"
        counts[kind] += 1
        for m in range(start, start + samples):
            if delta > 0:
                dominant = amplitude * e**m
            elif delta == 0:
                dominant = (a * x0 + (x1 - a * x0) * m) * a ** (m - 1)
                assert dominant == x[m]
            else:
                dominant = x[m]  # Both conjugates contribute, so strictness excludes zeros.
            assert x[m] * dominant > 0, (kind, s, p, x0, x1, m)

    # A torsion pair gives 1 + (-1)^m, with odd zeros beyond the threshold 6.
    assert terms(0, -1, 2, 0, 8)[7] == 0
    # The empty class is identically zero even for a non-torsion recurrence.
    assert terms(1, 2, 0, 0, 8)[4:] == [0] * 4
    assert counts == {"real": 960, "repeated": 84, "conjugate": 240}
    print(f"Rank-two sign checks at {samples} indices per sequence: {counts}, 2 exclusions")


if __name__ == "__main__":
    verify_rank_two()
