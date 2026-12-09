// scripts/lcm_crossings.js
'use strict';

// Rigorous finite interval test for B_c(t) = 2 t^3 / 3 - c t^(5/2).
// The proof uses integer arithmetic throughout. See docs/LcmCrossings.tex.
const assert = require('node:assert/strict');
const S = 1n << 64n;
const terms = 21n;
assert(2n * S * 9n < 8n * 3n ** (2n * terms + 1n));

// 2 atanh(a/b) for 0 <= a/b <= 1/3, scaled by S.
// Round down each of 21 terms. The omitted geometric tail costs less than one unit.
function logRatio(a, b) {
  assert(0n <= a && 3n * a <= b);
  let num = 2n * S * a, den = b, sum = 0n;
  const aa = a * a, bb = b * b;
  for (let k = 1n; k < 2n * terms; k += 2n) {
    sum += num / (den * k);
    num *= aa;
    den *= bb;
  }
  return sum;
}

const logTwo = logRatio(1n, 3n);
function logBounds(p) {
  const k = BigInt(31 - Math.clz32(p));
  const d = 1n << k;
  const lower = k * logTwo + logRatio(BigInt(p) - d, BigInt(p) + d);
  return [lower, lower + (k + 1n) * (terms + 1n)];
}

// For c=1/d, is the real number z/S strictly below the slope?
function below(z, n, d) {
  const x = 4n * d * (S * n - z);
  return x > 0n && x * x > 25n * S * S * n;
}

// Compare a lower enclosure of 3 S times the weighted sum to 3 S B_c(n).
function positive(weighted, n, d) {
  const x = d * (2n * S * n ** 3n - 3n * weighted);
  return x < 0n || x * x < 9n * S * S * n ** 5n;
}

// Mark each prime power with its base. All Number arithmetic is on exact integers.
function jumps(end) {
  const out = new Uint32Array(end + 1);
  const composite = new Uint8Array(end + 1);
  for (let p = 2; p <= end; ++p) {
    if (composite[p]) continue;
    if (p * p <= end)
      for (let i = p * p; i <= end; i += p) composite[i] = 1;
    for (let q = p; q <= end; q *= p) out[q] = p;
  }
  return out;
}

function verify(end) {
  assert(Number.isSafeInteger(end) && end >= 1 && end <= 50000000);
  const jump = jumps(end);
  const tests = [{start: 1, d: 1n, candidates: 0, checks: 0}];
  if (end >= 65536) tests.push({start: 65536, d: 10n, candidates: 0, checks: 0});
  let lo = 0n, hi = 0n, moment = 0n, primePowers = 0;
  for (let j = 1; j <= end; j++) {
    if (!jump[j] && j !== 1 && j !== 65536 && j !== end) continue;
    const n = BigInt(j);
    const prev = lo;
    if (jump[j]) {
      const [l, h] = logBounds(jump[j]);
      lo += l;
      hi += h;
      moment += n * n * l;
      primePowers++;
    }
    for (const test of tests) {
      if (j < test.start) continue;
      const endpoint = j === test.start || j === end;
      // Retain every ambiguous crossing. Equality on the upper side is harmless.
      if (!endpoint && !(jump[j] && below(prev, n, test.d) && !below(hi, n, test.d)))
        continue;
      if (!endpoint) {
        test.candidates++;
        if (test.d === 1n && test.candidates <= 10) console.log("candidate c=1 at " + j);
      }
      test.checks++;
      // The jump at n cancels since it is multiplied by n^2 - n^2.
      assert(positive(n * n * lo - moment, n, test.d), 'inconclusive at ' + j);
    }
  }
  console.log('prime powers through ' + end + ': ' + primePowers);
  for (const t of tests)
    console.log('c=1/' + t.d + ' [' + t.start + ',' + end + '] interior candidates=' +
      t.candidates + ' total checks=' + t.checks + ' PASS');
}
verify(Number(process.argv[2] ?? 10000000));
