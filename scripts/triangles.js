// scripts/triangles.js
'use strict';
// Exact check by fraction-free elimination. No dependencies.
const assert = require('node:assert/strict');
function choose(n,k){
  if (k<0 || k>n) return 0n;
  let c=1n;
  for(let i=1;i<=k;i++) c=c*BigInt(n+1-i)/BigInt(i);
  return c;
}
function det(m) {
  const s=m.length;
  if (!s) return 1n;
  let a=1n;
  for(let i=0;i<s-1;i++){
    const p=m[i][i];
    assert(p>0n,'unexpected nonpositive leading pivot');
    for(let j=i+1;j<s;j++) {
      const t=m[j][i];
      for(let k=i+1;k<s;k++){
        const X=m[j][k]*p-t*m[i][k];
        assert(X%a===0n);
        m[j][k]=X/a;
      }
    }
    a=p;
  }
  return m[s-1][s-1];
}
function run(n) {
  const r=(n-1)/2;
  let total=0n, largest=0n;
  for(let mask=0;mask<(1<<r);mask++){
    const forms=[[n,0,0],[0,n,0],[0,0,n]];
    for(let j=1;j<=r;j++){
      const b=(mask>>(j-1))&1;
      for(let i=0;i<3;i++){
        const v=[0,0,0]; v[i]=n-j; v[(i+1+b)%3]=j; forms.push(v);
      }
    }
    for(let u=0;u<3;u++){
      const exps=forms.map(f=>f[u]).filter(x=>x).sort((a,b)=>a-b);
      assert.deepEqual(exps,Array.from({length:n},(_,k)=>k+1));
    }
    // Process B and C in network order. The other columns are coordinate vectors.
    const A=forms.filter(f=>!f[2]).map(f=>f[0]).sort((a,b)=>a-b);
    const cols=forms.filter(f=>f[2]).sort((u,v)=>u[0]-v[0] || u[2]-v[2])
      .map(f=>Array.from({length:n+1},(_,i)=>choose(f[2],i-f[0])));
    for(let a=0;a<(1<<A.length);a++){
      const omit=new Set(A.filter((_,i)=>a>>i&1));
      const rows=Array.from({length:n+1},(_,i)=>i).filter(i=>!omit.has(i));
      const pick=[];
      function rec(first){
        if(pick.length===rows.length){
          const d=det(rows.map(i=>pick.map(j=>cols[j][i])));
          assert(d>0n);
          if(d>largest)largest=d;
          total++;
          return;
        }
        for(let i=first;i<=cols.length-rows.length+pick.length;i++){
          pick.push(i); rec(i+1); pick.pop();
        }
      }
      rec(0);
    }
  }
  assert(total===BigInt(1<<r)*choose(3*(r+1),n+1));
  console.log('n='+n+' choices='+(1<<r)+' minors='+total+' max_abs_det='+largest);
}
const cap=Number(process.argv[2]||11);
assert(Number.isInteger(cap) && cap>=3 && cap<=15);
for(let n=3;n<=cap;n+=2)run(n);
