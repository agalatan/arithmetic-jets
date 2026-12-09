# scripts/verify_abc_candidates.py
"""Independent exact checks for the candidate scan. No JavaScript dependency."""

from fractions import Fraction
from json import loads
from math import comb, gcd, lcm, prod
from pathlib import Path


def data(n):
    t, p, rad, image = n, 2, 1, 0
    while t > 1:
        if p*p > t:
            p = t
        if t % p == 0:
            k = 0
            while t % p == 0:
                t //= p
                k += 1
            rad *= p
            image = gcd(image, k * (n // p))
        p += 1
    return rad, image


def impose(r, m, u, v, n):
    """Intersect x = r mod m with u*x = v mod n."""
    d = gcd(u*m, n)
    assert (v-u*r) % d == 0
    k = (v-u*r) // d * pow(u*m // d, -1, n // d)
    period = m * (n // d)
    return (r + k*m) % period, period


def verify_row(row):
    d = {k: int(v) for k, v in row.items()}
    a, b, c = d['a'], d['b'], d['c']
    assert a + b == c and gcd(a, b) == 1 and a <= b
    values = list(map(data, (a, b, c)))
    A, B, C = [v for _, v in values]
    assert prod(r for r, _ in values) == d['rad']
    assert d['core'] * d['rad'] == a*b*c and d['den'] == a*b
    assert 2*d['q'] == 2*d['best'] == a*b*c
    # Recompute the all-prime norm with rational weights and direct powers.
    primes = [p for p in range(2, c.bit_length()+1) if all(p % q for q in range(2, p))]
    coords = [(Fraction(a*c**p-c*a**p, p*2**(p*p-4)), -p) for p in primes]
    assert max(coords) == (Fraction(d['joint'], d['scale']), -d['active'])
    assert d['step'] == d['core']*d['P']*d['J']
    assert d['step'] == gcd(c*A*B, b*A*C, a*B*C) // gcd(A, B, C)
    x, y = d['x'], d['y']
    R = max(abs(x), abs(y))
    assert d['twiceRadius'] == 2*R and x > y
    assert (x % (b*A) == 0 if A else x == 0) and y % (a*B) == 0
    assert (x//b+y//a) % C == 0
    if not A:
        assert R == a*lcm(B, C)
        return
    # Any strictly shorter vector has 0 < w = x-y < 2R after changing sign.
    # Solve all congruences for x without using the JS lattice basis or reduction.
    for w in range(d['step'], 2*R, d['step']):
        r, m = impose(0, b*A, 1, w, a*B)
        r, m = impose(r, m, c, b*w, a*b*C)
        lo = w-R+1
        assert lo + (r-lo) % m >= R


def check_sextic():
    # Coefficients of f(t+17Y)/17^2 at the nonmaximal order prime.
    q, t = 17, Fraction(-6, 5)
    poly = [comb(6, j)*t**(6-j)*q**j for j in range(7)]
    poly[0] += 3*(t+1)
    poly[1] += 3*q
    scaled = [c/(q*q) for c in poly]
    assert all(c.denominator % q for c in scaled)
    assert [c.numerator*pow(c.denominator, -1, q) % q for c in scaled] == [5, 0, 2, 0, 0, 0, 0]
    assert all((5+2*i*i) % q for i in range(q))
    assert t.numerator % q and (t+1).numerator % q


def check_quadratic():
    # Build A = b*2^j modulo q^(2m+1). The integer A itself can be enormous.
    for b in (1, 3, 5, 7, 11, 17, 101):
        q = 5 if b == 3 else 3
        for m in range(1, 13):
            target = 4+q**(2*m)
            period, mod = q-1, q
            j = next(i for i in range(period) if (b*pow(2, i, mod)-target) % mod == 0)
            for _ in range(2*m):
                mod *= q
                lifts = [j+t*period for t in range(q)]
                j, = [i for i in lifts if (b*pow(2, i, mod)-target) % mod == 0]
                period *= q
            a = b*pow(2, j, mod) % mod
            assert a == target and (a*(a-4)//q**(2*m)-4) % q == 0
            if b == 1:
                assert j % 6 == 2
                if m == 1:
                    assert j == 8
    # In the quadratic algebra, (2+alpha)alpha = (2alpha+A)(1+alpha).
    for a in range(5, 300):
        assert (a-3)**2 < a*(a-4) < (a-2)**2
        # Coefficients in the basis (1, alpha) after alpha^2 = -A(1+alpha).
        assert (-a, 2-a) == (a-2*a, 2+a-2*a)


def verify_abc_candidates():
    check_quadratic()
    check_sextic()
    report = loads((Path(__file__).resolve().parents[1] / 'docs/abc-candidates.json').read_text())
    rows = report['records']['rows']
    assert len({int(r['c']) for r in rows}) == len(rows) == 10
    for row in rows:
        verify_row(row)
        assert int(row['core'])**10 > int(row['den'])**10 * int(row['c'])
    assert int(rows[0]['twiceRadius']) == 431*int(rows[0]['den'])
    assert int(report['bound']) == 1000
    assert report['grid']['total'] == sum(gcd(a, c) == 1 for c in range(2, 1001)
                                           for a in range(1, c//2+1))
    # Check the failed additive identity and the deterministic projection lower bound.
    for a in range(1, 20):
        for b in range(1, 20):
            c = a+b
            for p in (2, 3, 5, 7, 11):
                u, v, t = [(n-n**p)//p for n in (a, b, c)]
                assert u+v > t and 2*abs(c*u-a*t) >= a*b*c
            if gcd(a, b) != 1:
                continue
            A, B, C = [data(n)[1] for n in (a, b, c)]
            step = gcd(c*A*B, b*A*C, a*B*C)//gcd(A, B, C)
            for i in range(-4, 5):
                for j in range(-4, 5):
                    u, v = A*i, B*j
                    if (u+v) % C:
                        continue
                    w = a*v-b*u
                    assert c*u-a*(u+v) == -w == b*(u+v)-c*v
                    assert (w % step == 0 if step else w == 0)
                    assert abs(w) <= 2*max(abs(b*u), abs(a*v))
    # The forced factor P can be made large even on the rank-one boundary.
    n, P = 1, 1
    for p in (2, 3, 5, 7, 11, 13):
        n *= p**p
        P *= p
        assert data(n) == (P, n)
    print("OK: weighted projections, Wronskian image and ten independent CRT minimum checks")


if __name__ == '__main__':
    verify_abc_candidates()
