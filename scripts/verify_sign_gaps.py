# scripts/verify_sign_gaps.py
"""Exact finite replays of the Skolem sign-window argument. Coefficients ascend."""

from math import isqrt


def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def check_multiple(p, q):
    """Check p divides q by monic long division over the integers."""
    assert p[-1] == 1
    r = q.copy()
    for i in range(len(r) - len(p), -1, -1):
        lead = r[i + len(p) - 1]
        for j, a in enumerate(p):
            r[i + j] -= lead * a
    assert not any(r)


def certificate(pairs, negatives):
    chi, filt = [1], [1]
    for a, b in pairs:
        # z = a + i sqrt(b - a²). One real trinomial removes both conjugates.
        assert a * a < b
        chi = multiply(chi, [b, -2 * a, 1])
        prev, re, n = 1, a, 1
        # The integer D satisfies |z|² <= D² |z - conj(z)|².
        d = 1 + isqrt((b - 1) // (4 * (b - a * a)))
        assert b <= 4 * (b - a * a) * d * d
        while re > 0:
            prev, re = re, 2 * a * re - b * prev
            n += 1
            assert n <= 4 * d
        kill = [0] * (2 * n + 1)
        kill[0], kill[n], kill[-1] = b**n, -2 * re, 1
        filt = multiply(filt, kill)
    for r in negatives:
        assert r < 0
        chi = multiply(chi, [-r, 1])
        filt = multiply(filt, [r * r, -2 * r, 1])
    assert chi[0] and filt[0] > 0 and min(filt) >= 0
    check_multiple(chi, filt)
    return chi, filt


def apply(p, u, m):
    return sum(c * u[m + j] for j, c in enumerate(p))


def verify_sign_gaps():
    cases = (
        ([], [-2]),
        ([(0, 1)], []),                       # a zero middle coefficient
        ([(32, 1025)], []),                   # a narrow angle near the positive ray
        ([(1, 4), (-1, 4)], [-2]),            # equal moduli, roots of unity after scaling
        ([(2, 7), (1, 2), (-3, 10)], [-1]),   # distinct radii and irrational imaginary parts
        ([(1, 2), (1, 2)], [-3, -3]),         # repeated roots, qualitative window
    )
    blocks = 0
    for pairs, negatives in cases:
        chi, filt = certificate(pairs, negatives)
        k = len(chi) - 1
        length = len(filt) - 1 + k
        at_three = sum(c * 3**j for j, c in enumerate(filt))
        assert at_three > 0
        for init in ([1] + [0] * (k - 1), [0] * (k - 1) + [-1], list(range(1, k + 1))):
            u = init.copy()
            for m in range(length + 32 - k):
                u.append(-apply(chi[:-1], u, m))
            # Adjoin a positive root with negative amplitude, so u majorizes v.
            v = [x - 3**j for j, x in enumerate(u)]
            extended = multiply(chi, [-3, 1])
            for m in range(32):
                assert min(u[m:m + length]) < 0 < max(u[m:m + length])
                for i in range(m, m + k):
                    assert apply(filt, u, i) == 0
                assert apply(extended, v, m) == 0
                assert apply(filt, v, m) == -3**m * at_three
                assert min(v[m:m + len(filt)]) < 0
                blocks += 1
    print(f"OK: {len(cases)} sign filters, {blocks} translated blocks and majorant checks.")


if __name__ == "__main__":
    verify_sign_gaps()
