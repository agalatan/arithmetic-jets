// scripts/roth_contact.js
// Node 20+ and GNU coreutils factor (on macOS, FACTOR=gfactor).
'use strict';

const assert = require('node:assert/strict');
const {execFileSync} = require('node:child_process');
const abs = x => x < 0n ? -x : x;
const min = (x,y) => x < y ? x : y;
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return abs(a);
}
const F = (x,y) => x**3n - 2n*y**3n;

// The kth intermediate convergent is monotone in k, with alternating sense.
function* convergents(limit) {
  let [u,v,x,y] = [0n,1n,1n,0n];
  for (let i=0;; ++i) {
    const before = k => (i%2 ? -1n : 1n)*F(u+k*x,v+k*y) < 0n;
    let lo = 0n, hi = 1n;
    while (before(hi)) hi *= 2n;
    while (hi-lo > 1n) {
      const m = (lo+hi)/2n;
      if (before(m)) lo=m; else hi=m;
    }
    assert(lo > 0n && before(lo) && !before(lo+1n));
    [u,v,x,y] = [x,y,u+lo*x,v+lo*y];
    assert.equal(abs(x*v-y*u),1n);
    if (y > limit) return;
    if (y > 1n) yield {i,partial:lo,x,y};
  }
}

// Factor only the small inputs. Reconstruct the two cubes by valuation arithmetic.
function factorData(triples) {
  const values = [...new Set(triples.flatMap(({x,y})=>[x,y,abs(F(x,y))]))];
  const lines = execFileSync(process.env.FACTOR || 'factor',values.map(String),
    {encoding:'utf8'}).trim().split('\n');
  const data = new Map();
  for (const line of lines) {
    const [arg, list] = line.split(':');
    const primes = list.trim() ? list.trim().split(/\s+/).map(BigInt) : [];
    assert.equal(primes.reduce((a,b)=>a*b,1n),BigInt(arg));
    data.set(BigInt(arg),primes);
  }
  assert.equal(data.size,values.length);
  return data;
}

function image(n, primes) {
  let t=n, rad=1n, step=0n, odd=0n, base=0n;
  for (const p of new Set([...primes,2n])) {
    let v=0n;
    while (t%p===0n) { t/=p; ++v; }
    if (!v) continue;
    rad*=p;
    const d = v*(n/p);
    step=gcd(step,d);
    if (p===2n) base=d; else odd=gcd(odd,d);
  }
  assert.equal(t,1n);
  assert.equal(step%(n/rad),0n);
  return {rad,step,odd,base};
}

// Return gcd(a,b) and coefficients of a Bezout combination.
function egcd(a,b) {
  if (!b) return [abs(a),a<0n?-1n:1n,0n];
  const [g,u,v]=egcd(b,a%b);
  return [g,v,u-(a/b)*v];
}

// Solve U - V = T where U in u+A Z, V in v+B Z, T in C Z.
// The determinants bU-aV form either an empty set or a full arithmetic progression.
function progression(a,b,A,B,C,u=0n,v=0n) {
  const [h,i,j]=egcd(A,-B), [g,k,l]=egcd(h,-C);
  assert(g>0n);
  if ((v-u)%g) return null;
  const t=(v-u)/g, U=u+A*i*k*t, V=v+B*j*k*t;
  assert.equal(U-V,C*l*t);
  const W=b*U-a*V;
  const minors=gcd((a-b)*A*B,gcd(b*A*C,a*B*C));
  assert.equal(minors%g,0n);
  const s=minors/g;
  if (!s) return W ? abs(W) : null;
  const r=abs(W)%s;
  return r ? min(r,s-r) : s;
}

// Exact diagonal Pade controls for (1+t)^(1/3). Multiply both polynomials
// by 3^h h! to avoid rational coefficients. Check contact and the cleared jet.
function control(h) {
  function choose(n,k) {
    let v=1n;
    for (let j=1;j<=k;++j) v=v*BigInt(n+1-j)/BigInt(j);
    return v;
  }
  function poly(sign) {
    let c=1n;
    for (let j=1;j<=h;++j) c*=3n*BigInt(j);
    return Array.from({length:h+1},(_,j)=>{
      if (j) c=c*(3n*BigInt(h-j+1)+sign)/(3n*BigInt(j));
      return c*choose(2*h-j,h);
    });
  }
  const P=poly(1n), Q=poly(-1n);
  const F=Array(3*h+2).fill(0n), W=Array(2*h+1).fill(0n);
  for (let i=0;i<=h;++i) for (let j=0;j<=h;++j) {
    const m=i+j, w=P[i]*Q[j], d=3n*BigInt(i-j);
    if (m) W[m-1]+=d*w;
    W[m]+=(d-1n)*w;
    for (let k=0;k<=h;++k) {
      const q=Q[i]*Q[j]*Q[k];
      F[m+k]+=P[i]*P[j]*P[k]-q;
      F[m+k+1]-=q;
    }
  }
  assert.equal(F.findIndex(v=>v!==0n),2*h+1);
  assert.equal(W.findIndex(v=>v!==0n),2*h);
}

function test({i,partial,x,y},data) {
  const g=gcd(x,2n), a=x**3n/g, b=2n*y**3n/g, f=abs(a-b);
  assert(gcd(a,b)===1n && a>b/2n && a<2n*b);
  const A=image(a,data.get(x)), B=image(b,data.get(y)), C=image(f,data.get(g*f));
  const R=A.rad*B.rad*C.rad;
  const tower=a*b*f/R;
  assert.equal(progression(a,b,a/A.rad,b/B.rad,f/C.rad),tower);
  const pasten=progression(a,b,A.step,B.step,C.step);
  const fixed=progression(a,b,A.odd,B.odd,C.step,A.base,B.base);
  const scale=W=>{
    assert.equal((g*g*W)%(x*y)**2n,0n);
    return g*g*W/(x*y)**2n;
  };
  const J=scale(tower), P=scale(pasten), N=fixed===null ? null : scale(fixed);
  assert.equal(J,2n*x*y/(A.rad*B.rad)*(f/C.rad));
  assert.equal(P%J,0n);
  if (N!==null) assert.equal(N%P,0n);

  // Bare integer tangents at D(2)=1, without finite-place conditions.
  const mod=x*y%6n, signed=mod===0n ? 6n : mod<=3n ? -mod : 6n-mod;
  const [d,s]=egcd(x,y);
  assert.equal(d,1n);
  const t=(x*y+signed)/6n;
  let v=((-s*t)%y+y)%y;
  if (2n*v>y) v-=y;
  const u=(t+x*v)/y;
  assert.equal(6n*(y*u-x*v)-x*y,signed);
  assert(2n*abs(v)<=y && 3n*y*abs(u)<=2n*x*y+3n);
  assert.equal((3n*x*x*u-y**3n-6n*y*y*v)*2n*y-F(x,y)*(y+6n*v),x*x*signed);
  const raw=z=>z*(1n-z)/2n;
  const buium=abs(6n*(y*raw(x)-x*raw(y))-x*y*raw(2n));
  const endpoint=scale(abs(b*raw(a)-a*raw(b)));
  assert.equal(2n*endpoint*x*x,2n*y*g*f*a);
  for (const p of [2n,3n,5n,7n,11n]) {
    const delta=z=>(z-z**p)/p;
    assert(abs(6n*(y*delta(x)-x*delta(y))-x*y*delta(2n))>=buium);
    assert(scale(abs(b*delta(a)-a*delta(b)))>=endpoint);
    assert.notEqual(delta(a)-delta(b),delta(a-b));
  }
  return {i,partial,x,y,F:F(x,y),floor:1n,bare:abs(signed),buium,endpoint,tower:J,pasten:P,fixed:N};
}

const keys=['floor','bare','buium','endpoint','tower','pasten','fixed'];
const num=(r,k)=>r[k]*r.x*r.x;
const den=r=>2n*r.y*abs(r.F);
function run(limit=10n**18n) {
  for (let h=0;h<=20;++h) control(h);
  const triples=[...convergents(limit)], data=factorData(triples);
  const rows=triples.map(t=>test(t,data));
  const summary={};
  for (const k of keys) {
    const valid=rows.filter(r=>r[k]!==null);
    const pass=valid.filter(r=>num(r,k)**10n<=r.y*den(r)**10n);
    const worst=valid.reduce((s,r)=>num(r,k)*den(s)>num(s,k)*den(r)?r:s);
    summary[k]={available:valid.length,pass:pass.length,worstIndex:worst.i};
  }
  return {limit,count:rows.length,summary,rows};
}
if (require.main===module) {
  const report=run();
  console.log(JSON.stringify(report,(_,x)=>typeof x==='bigint'?String(x):x,2));
}
module.exports={convergents,progression,run};
