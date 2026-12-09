// scripts/abc_candidates.js
// Run with Node 20+ and an optional inclusive bound on c. All tests use BigInt.
'use strict';

const assert = require('node:assert/strict');
const abs = n => n < 0n ? -n : n;
const max = (x, y) => x > y ? x : y;
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return abs(a);
}

const lcm = (a,b) => a*b/gcd(a,b);

function bezout(a, b) {
  let x = 1n, y = 0n;
  while (b) {
    const q = a / b;
    [a, b] = [b, a % b];
    [x, y] = [y, x - q*y];
  }
  return [a, x];
}

function invariants(n) {
  let rad = 1n, image = 0n, P = 1n, L = 0n, t = n;
  function take(p) {
    let v = 0n;
    while (t % p === 0n) {
      t /= p;
      ++v;
    }
    rad *= p;
    if (v % p === 0n) P *= p;
    L = gcd(L, v/gcd(v,p));
    image = gcd(image, v * (n/p));
  }
  for (let p = 2n; p*p <= t; ++p) if (t % p === 0n) take(p);
  if (t > 1n) take(t);
  assert.equal(image*rad, n*L*P);
  return {rad, image, P, L};
}

const dot = ([x, y], [u, v]) => x*u + y*v;
const sq = u => dot(u, u);
const norm = ([x, y]) => max(abs(x), abs(y));
const det = ([x, y], [u, v]) => x*v - y*u;
const shift = ([x, y], [u, v], n) => [x - n*u, y - n*v];

// Gauss reduction in the exact Euclidean metric, followed by the four
// possible directions for the sup minimum outside the diagonal.
function shortest(u, v) {
  const area = abs(det(u, v));
  assert(area > 0n);
  for (;;) {
    if (sq(v) < sq(u)) [u, v] = [v, u];
    const d = dot(u, v), s = sq(u);
    if (2n * abs(d) <= s) break;
    v = shift(v, u, (2n*d + (d < 0n ? -s : s)) / (2n*s));
  }
  assert.equal(abs(det(u, v)), area);
  const vectors = [u, v, shift(u, v, 1n), shift(u, v, -1n)]
    .filter(([x, y]) => x !== y)
    .map(([x, y]) => x > y ? [x, y] : [-x, -y]);
  // Deterministic tie break in the ordered coordinates (a,b).
  const cmp = (u, v) => Number((norm(u) < norm(v)) ? -1 : norm(u) > norm(v) ? 1 :
    u[0] < v[0] ? -1 : u[0] > v[0] ? 1 : u[1] < v[1] ? -1 : u[1] > v[1] ? 1 : 0);
  return vectors.sort(cmp)[0];
}

function lattice(a, b, A, B, C) {
  if (a === 1n && b === 1n) return null;
  if (a === 1n || b === 1n) {
    const g = A || B, lcm = g*C / gcd(g, C);
    const w = a === 1n ? [0n, -lcm] : [lcm, 0n];
    return {w, step: lcm};
  }
  const [g, inv] = bezout(A, C);
  const vy = B * (g/gcd(B, g));
  const vx = -A * inv * (vy/g);
  const u = [b*A*(C/g), 0n], v = [b*vx, a*vy];
  const step = gcd(u[0], v[0] - v[1]);
  // Independent determinantal divisor check.
  assert.equal(step, gcd(gcd((a+b)*A*B, b*A*C), a*B*C) / gcd(gcd(A,B), C));
  return {w: shortest(u, v), step};
}

function brute(a, b, A, B, C, R) {
  // Independent enumeration of the whole metric ball of radius R.
  let best = null;
  const X = A ? R/(b*A) : 0n, Y = B ? R/(a*B) : 0n;
  for (let i = -X; i <= X; ++i) {
    for (let j = -Y; j <= Y; ++j) {
      if ((A*i + B*j) % C) continue;
      const x = b*A*i, y = a*B*j;
      if (x === y) continue;
      const d = norm([x, y]);
      if (best === null || d < best) best = d;
    }
  }
  return best;
}

// David Roe, The ABC Conjecture, "Highest quality abc-triples".
// https://math.mit.edu/~roed/writings/talks/2012_11_16.pdf
const examples = [
  [2n, 3n**10n*109n, 23n**5n],
  [11n**2n, 3n**2n*5n**6n*7n**3n, 2n**21n*23n],
  [19n*1307n, 7n*29n**2n*31n**8n, 2n**8n*3n**22n*5n**4n],
  [283n, 5n**11n*13n**2n, 2n**8n*3n**8n*17n**3n],
  [1n, 2n*3n**7n, 5n**4n*7n],
  [7n**3n, 3n**10n, 2n**11n*29n],
  [7n**2n*41n**2n*311n**3n, 11n**16n*13n**2n*79n, 2n*3n**3n*5n**23n*953n],
  [5n**3n, 2n**9n*3n**17n*13n**2n, 11n**5n*17n*31n**3n*137n],
  [13n*19n**6n, 2n**30n*5n, 3n**13n*11n**2n*31n],
  [3n**18n*23n*2269n, 17n**3n*29n*31n**8n, 2n**10n*5n**2n*7n**15n],
];

// Exact weighted sup over *all* prime coordinates. With B = bitlength(c),
// each p > B, p >= 3 contributes at most 2^(4-p^2+B(p-1)) < 1,
// whereas the p=2 coordinate contributes c/2 after normalization.
function primesThrough(bound) {
  const primes = [];
  for (let p = 2n; p <= bound; ++p)
    if (primes.every(q => p%q !== 0n)) primes.push(p);
  return primes;
}
function scan(triples) {
  const counts = {total: 0, degenerate: 0, q: 0, lambda: 0, weighted: 0, lattice: 0, step: 0, floor: 0};
  const cache = new Map(), primeCache = new Map(), rows = [];
  function data(n) {
    if (!cache.has(n)) cache.set(n, invariants(n));
    return cache.get(n);
  }
  for (const [a,b,c,detail] of triples) {
    assert(a > 0n && b > 0n && a+b === c && gcd(a,b) === 1n);
    ++counts.total;
    const [ia, ib, ic] = [a,b,c].map(data);
    const [A,B,C] = [ia.image, ib.image, ic.image];
    const rad = ia.rad * ib.rad * ic.rad;
    const den = a*b, core = den*c/rad;
    // W = cD(a)-aD(c). Compare |W|/(ab) with c^(1/10) by tenth powers.
    const passes = n => n**10n <= den**10n*c;
    const W = D => abs(c*D(a) - a*D(c));
    const q = W(n => n*(n-1n)/2n);
    assert.equal(2n*q, den*c);
    if (passes(q)) ++counts.q;
    let best, joint = 0n, scale = 1n, active = 0n;
    const bits = BigInt(c.toString(2).length);
    if (!primeCache.has(bits)) primeCache.set(bits, primesThrough(max(11n,bits)));
    for (const p of primeCache.get(bits)) {
      const value = W(n => (n - n**p)/p);
      assert.equal(value % core, 0n);
      // A scalar weight 1/p saves p at infinity and costs p at the finite place.
      const weightDen = 1n << (p*p-4n);
      if (value*scale > joint*weightDen) [joint,scale,active] = [value,weightDen,p];
      if (best === undefined || value < best) best = value;
    }
    assert.equal(best, q);
    if (passes(best)) ++counts.lambda;
    assert(joint >= q*scale);
    if (joint**10n <= (scale*den)**10n*c) ++counts.weighted;
    const result = lattice(a,b,A,B,C);
    if (!result) {
      ++counts.degenerate;
      continue;
    }
    const {w: [x,y], step} = result;
    assert(x !== y && x%b === 0n && y%a === 0n);
    assert(A ? (x/b)%A === 0n : x === 0n);
    assert(B ? (y/a)%B === 0n : y === 0n);
    assert.equal(abs((x/b+y/a)%C), 0n);
    assert.equal(step % core, 0n);
    assert.equal((x-y) % step, 0n);
    const radius = norm([x,y]);
    // Independent factorization of the excess over the forced divisor.
    const [la,lb,lc] = [ia.L,ib.L,ic.L];
    const k = A ? lcm(lcm(la,lb),lc) : 1n;
    const g = gcd(gcd(A,B),C), num = (la || 1n)*lb*lc;
    const P = ia.P*ib.P*ic.P, J = num/(k*g);
    assert.equal(J*k*g, num);
    assert.equal(step, core*P*J);
    assert(1n <= J && J <= bits*bits);
    assert(step <= 2n*radius);
    if (A) assert(2n*radius <= step + k*den);
    else assert.equal(radius, step);
    if (c <= 36n) assert.equal(brute(a,b,A,B,C,radius), radius);
    if (passes(2n*radius)) ++counts.lattice;
    if (passes(step)) ++counts.step;
    if (passes(core)) ++counts.floor;
    if (detail) rows.push({a,b,c,rad,core,q,best,joint,scale,active,P,J,step,x,y,den,twiceRadius:2n*radius});
  }
  return {counts, rows};
}

function* primitive(bound) {
  for (let c = 2n; c <= bound; ++c)
    for (let a = 1n; 2n*a <= c; ++a)
      if (gcd(a,c) === 1n) yield [a,c-a,c,false];
}

if (require.main === module) {
  const bound = BigInt(process.argv[2] ?? '1000');
  if (bound < 2n) throw new RangeError('Expected an inclusive bound of at least two');
  const grid = scan(primitive(bound));
  const records = scan(examples.map(t => [...t,true]));
  console.log(JSON.stringify({bound,grid:grid.counts,records}, (_, v) =>
    typeof v === 'bigint' ? String(v) : v, 2));
}
module.exports = {invariants, lattice, scan, primitive, examples, shortest};
