# scripts/verify_skolem.py
"""Exact examples for classFormHankel, using only small integer determinants."""

from math import comb


def determinant(rows):
    """Expand along the first row. No nonsingularity of earlier minors is needed."""
    if not rows:
        return 1
    return sum((-1)**j * x * determinant([r[:j] + r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def sample(terms, n):
    """Each entry is a nonzero root and the polynomial coefficients in ascending order."""
    return sum(a**n * sum(c * n**i for i, c in enumerate(poly)) for a, poly in terms)


def progression(terms, stride, offset):
    """Collect a^offset P(stride*m + offset) by the new root a^stride."""
    groups = {}
    for a, poly in terms:
        q = groups.setdefault(a**stride, [])
        q.extend([0] * (len(poly) - len(q)))
        for i, c in enumerate(poly):
            for j in range(i + 1):
                q[j] += a**offset * c * comb(i, j) * stride**j * offset**(i-j)
    for q in groups.values():
        while q and q[-1] == 0:
            q.pop()
    return [(b, q) for b, q in groups.items() if q]


def verify_skolem():
    # The original annihilator is the product of (X-a)^len(poly) over the roots.
    examples = [
        [],                                           # order zero
        [(2, [1]), (-2, [1])],                        # odd indices cancel
        [(2, [0, 1]), (-2, [1, -1])],                # degree drops on even indices
        [(2, [0, -1, 1])],                           # first two determinants vanish
        [(-1, [1, 0, 1]), (1, [2, -3]), (3, [1])],  # mixed multiplicities
    ]
    cases = 0
    for terms in examples:
        k = sum(len(poly) for _, poly in terms)
        for stride in range(5):  # includes constant progressions
            for offset in range(4):
                reduced = progression(terms, stride, offset)
                expected = sum(len(poly) for _, poly in reduced)
                values = [sample(terms, stride*m + offset) for m in range(2*k + 1)]
                if values != [sample(reduced, m) for m in range(len(values))]:
                    raise AssertionError(("progression", terms, stride, offset))
                dets = [determinant([values[i:i+d] for i in range(d)]) for d in range(k+1)]
                actual = max(d for d, det in enumerate(dets) if det)
                if actual != expected:
                    raise AssertionError((terms, stride, offset, expected, dets))
                cases += 1
    print(f"[9/10] Skolem class multiplicities agree with integer Hankel determinants in {cases} cases.")


if __name__ == "__main__":
    verify_skolem()
