'use strict'
// Thirteen-adic inverse branches for the two half-periods. Work in the
// coordinate (D+e)/13 where e is the letter immediately after the 13.
const assert = require('node:assert/strict')
const P = 13n
const letter = [16n,8n]
const roots = [[10n,11n],[6n,10n]]
const mod = (x,m) => (x%m+m)%m
function inv(a,m) {
  let b=m, x=1n, y=0n
  a=mod(a,m)
  while (b) {
    const t=a/b
    ;[a,b]=[b,a%b]
    ;[x,y]=[y,x-t*y]
  }
  assert.equal(a,1n)
  return mod(x,m)
}

// Evaluate H and its derivative as a pair of residues.
function forward(j,z,m) {
  const e=letter[j], f=letter[1-j]
  let x=mod(z*(13n*z-e),m), d=mod(26n*z-e,m)
  for (const [a,b] of [[e,11n],[11n,f],[f,13n]]) {
    const u=inv(a,m)
    d=d*(2n*x+b)*u%m
    x=x*(x+b)*u%m
  }
  return [(x+f)%m,d]
}
// Hensel lifting by Newton iteration, doubling the number of digits.
function branch(j,bit,t,m) {
  let z=roots[j][bit], q=P
  while (q<m) {
    q=q*q>m ? m : q*q
    const [h,d]=forward(j,z,q)
    z=mod(z-(h-P*t)*inv(d,q),q)
  }
  const [h,d]=forward(j,z,m)
  assert.equal(h,P*t%m)
  return [z,inv(d,m)]
}
// Bits of index read from least significant to most significant,
// with the lowest bit choosing the outermost inverse.
function word(j,n,index,t,m) {
  let y=t, d=1n
  for (let k=n-1; k>=0; k--) {
    const [z,v]=branch((j+k)%2,(index>>k)&1,y,m)
    y=z
    d=d*v%m
  }
  return [y,d]
}

for (let j=0; j<2; j++) {
  const actual=[]
  for (let z=0n; z<P; z++) {
    const [h,d]=forward(j,z,P)
    if (h===0n) {
      assert(d!==0n)
      actual.push(z)
    }
  }
  assert.deepEqual(actual,roots[j])
  const slopes=[]
  for (const left of [0,1]) for (const right of [2,3]) {
    const q=P**3n
    const r=[0n,1n,2n].map(t=>word(j,2,left,t,q)[1]*inv(word(j,2,right,t,q)[1],q)%q)
    const delta=mod(r[1]-r[0],q)
    assert(delta!==0n && delta%169n===0n)
    assert.equal(mod(r[1]+delta,q),r[2])
    slopes.push(Number(delta/169n))
  }
  console.log({j,slopes})
}

// Independent check of the survivor tree by iterating D directly.
// At each 13 division, drop a digit of precision. A final division
// condition checks the last letter, without requiring unit output.
function admissible(z,n) {
  const w=[13n,16n,11n,8n,13n,8n,11n,16n]
  let m=P**BigInt(n+1), d=(205n+286n*z)%m
  for (let i=0; i<4*n; i++) {
    const a=w[i%8], h=d+w[(i+1)%8]
    if (a===13n) {
      if (h%P!==0n) return false
      m/=P
      d=d*(h/P)%m
    } else d=d*h*inv(a,m)%m
  }
  return (d+w[(4*n+1)%8])%P===0n
}
let classes=[0n], modulus=1n, total=0
for (let n=1; n<=12; n++) {
  const q=P*modulus, next=[]
  for (const z of classes) for (let b=0n; b<P; b++) {
    const x=z+modulus*b
    if (admissible(x,n)) next.push(x)
  }
  classes=next
  modulus=q
  const predicted=new Set()
  const scale=inv(22n,q)
  for (let i=0; i<(1<<n); i++) {
    const x=word(0,n,i,0n,q)[0]
    predicted.add(mod((x-17n)*scale,q))
  }
  assert.equal(classes.length,1<<n)
  assert.deepEqual(new Set(classes),predicted)
  // Compare the two children of every prefix in the direct recurrence.
  // Every pair first separates at exactly one such split.
  const children=new Map()
  for (const z of classes) {
    const prefix=z%(q/P)
    if (!children.has(prefix)) children.set(prefix,[])
    children.get(prefix).push(z)
  }
  const digit=3n*7n**BigInt(Math.floor((n-1)/2))%P
  assert.equal(children.size,2**(n-1))
  for (const pair of children.values()) {
    assert.equal(pair.length,2)
    const gap=mod((pair[1]-pair[0])/(q/P),P)
    assert(gap===digit || gap===P-digit)
  }
  total+=classes.length
  if ([4,8,12].includes(n)) {
    // Descriptive only. This floating-point sum is not used in the proof.
    let u=0,v=0
    for (const z of classes) {
      const angle=2*Math.PI*Number(z)/Number(q)
      u+=Math.cos(angle)
      v+=Math.sin(angle)
    }
    console.log({n, size:classes.length, frequencyOne:Math.hypot(u,v)/classes.length})
  }
}
console.log({comparedResidues:total})

// Check the derivative identity for longer words at several distances.
function val(x) {
  assert.notEqual(x,0n)
  let v=0
  while (x%P===0n) { x/=P; ++v }
  return v
}
let tests=0
for (const j of [0,1]) for (const n of [3,6,8]) {
  const q=P**BigInt(n+5)
  for (let v=0; v<=3; v++) {
    const x=123456n, y=x+7n*P**BigInt(v)
    const rows=Array.from({length:1<<n},(_,i)=>[word(j,n,i,x,q)[1],word(j,n,i,y,q)[1]])
    for (let a=0; a<rows.length; a++) for (let b=0; b<a; b++) {
      const s=n-1-Math.floor(Math.log2(a^b))
      if (s>n-2) continue
      const [d,e]=rows[a], [f,g]=rows[b]
      assert.equal(val(mod(d*g-e*f,q)),v+s+2)
      tests++
    }
  }
}
console.log({separationTests:tests})

// Count ordered equal-derivative pairs directly, averaged over V.
// This also tests the non-multiple-of-three split in the Fourier proof.
let splits=0
for (let n=3; n<=19; n++) {
  const m=Math.floor(n/3), l=n-2*m, q=P**BigInt(m), large=P**BigInt(n)
  const scale=P**BigInt(l)
  let pairs=0
  for (let v=0; v<(1<<l); v++) {
    const x=word(m%2,l,v,0n,large)[0]
    const t=word((m+l)%2,m,v%(1<<m),0n,large)[0]
    const y=word(m%2,l,v,t,large)[0]
    assert.equal((y-x)%scale,0n)
    const freq=new Map()
    for (let u=0; u<(1<<m); u++) {
      const [a,d]=word(0,m,u,x,large)
      const b=word(0,m,u,y,large)[0]
      assert.equal(mod(b-a-q*d*(y-x),large),0n)
      const seen=freq.get(d%q)||0
      pairs+=2*seen+1
      freq.set(d%q,seen+1)
      splits++
    }
  }
  assert(pairs<=2*m*2**(l+m))
}
console.log({linearizations:splits})

// Count pairs of 32-bit words with equal Hamming weights modulo 13.
// Use cyclic convolution instead of the binomial filter in Lean.
let counts=[1n,...Array(12).fill(0n)]
for (let i=0; i<32; i++) counts=counts.map((x,j)=>x+counts[(j+12)%13])
const num=P*counts.reduce((s,c)=>s+c*c,0n)
assert(500n*P*num**6n < 499n*(2n**65n)**6n)
assert(P*6000n**9n*6n**576n < 7n**576n)
assert(2n**877n<P**237n)
console.log({momentNumerator:String(num), momentDenominator:String(2n**64n)})
