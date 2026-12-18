'use strict'
// Test the reflected factors for all eight phases over small finite
// fields, then verify the integer identities on a genuine prefix.
const assert=require('node:assert/strict')
const W=[8,11,16,13,16,11,8,13]
const a=i=>W[i%8]
const prime=p=>{
  for(let j=2;j*j<=p;j++)if(p%j===0)return false
  return true
}
const exceptions=[], bound=2000
let cases=0, hits=0, overlaps=0
for(let p=3;p<=bound;p+=2){
  if(p===11 || p===13 || !prime(p))continue
  const inverse=new Int32Array(p)
  inverse[1]=1
  for(let j=2;j<p;j++)inverse[j]=p-Math.floor(p/j)*inverse[p%j]%p
  const F=(i,x)=>x*(x+a(i+1))*inverse[a(i)%p]%p
  function period(i,x) {
    for(let j=i;j<i+8;j++)x=F(j,x)
    return x
  }
  const C=2439*inverse[286%p]%p
  const P=W.map((_,i)=>Int32Array.from({length:p},(_,x)=>period(i,x)))
  const H=(i,x)=>x===0?C*inverse[a(i)%p]%p:
    (P[i%8][x]+p-x)*inverse[x]%p*inverse[x]%p
  const critical=W.some((_,i)=>{
    const r=(p-a(i+1)%p)*inverse[2]%p
    return P[i][r]===r
  })
  const bad=critical||C===0
  if(bad)exceptions.push(p)
  for(let i=0;i<8;i++)for(let x=0;x<p;x++){
    const u=a(i), b=a(i+1), y=F(i,x), r=(2*p-(x+b)%p)%p
    const L=u*u*H(i,r)%p
    assert.equal((x+b)**2*L%p,u*u*(P[i][x]+x+b)%p)
    assert.equal(u*H(i+1,y)%p,H(i,x)*L%p)
    const first=P[i][x]!==x&&P[(i+1)%8][y]===y&&y!==0
    if(!bad)assert.equal(L===0,first)
    if(L===0&&!first)overlaps++
    if(L===0&&first)hits++
    cases++
  }
}
console.log({bound,cases,hits,exceptions,overlaps})

// Produce the real choices, without any modular shortcut, for 14 steps.
const z=64783979283151853364488527573539n
const w=i=>BigInt(a(i+3))
const d=[205n+286n*z], q=[]
for(let i=0;i<14;i++){
  const u=w(i), b=w(i+1)
  let v=(d[i]+u-1n)/u
  if(v%2n===0n)v++
  assert.equal(v*u-d[i],b)
  assert(d[i]*v%b!==0n)
  q.push(v)
  d.push(d[i]*v)
}
for(let i=0;i<14;i++)for(let j=i+1;j<=14;j++)
  assert.equal((d[j]+w(j)*q[i])%(q[i]*q[i]),0n)
for(let i=0;i<=6;i++){
  const delta=d[i+8]-d[i]
  assert.equal(delta%(d[i]*d[i]),0n)
  const L=(d[i+8]+w(i)*q[i])/(q[i]*q[i])
  if(i<6)assert.equal(w(i)*(d[i+9]-d[i+1]),delta*q[i]*q[i]*L)
}
assert.equal((d[8]-d[0])%(286n*d[0]*d[0]),0n)
console.log('Exact square divisibility and reflected factors verified.')
